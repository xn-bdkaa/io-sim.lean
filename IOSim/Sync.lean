import Init.Data.Queue
import Std.Sync.CancellationToken
import IOSim.Classes

/-!
# `Std.Sync` data structures over `MonadConc`

These follow the algorithms in `Std` step by step, so that a simulation has the interleavings the
real ones have. What is left out is everything related to `Std.Async.Selector`.
-/

namespace Conc
variable {m : Type → Type} [MonadConc m]

/-! ## Semaphore -/

private structure SemaphoreState (m : Type → Type) [MonadConc m] where
  permits : Nat
  waiters : Std.Queue (Promise m Unit) := ∅

structure Semaphore (m : Type → Type) [MonadConc m] where
  private mk ::
  private state : Mutex m (SemaphoreState m)

namespace Semaphore
def new (permits : Nat) : m (Semaphore m) := return ⟨← Mutex.new { permits }⟩

/-- The promise is resolved once a permit has been acquired. -/
def acquire (s : Semaphore m) : m (Promise m Unit) := s.state.atomically do
  let st ← get
  let p : Promise m Unit ← (Promise.new : m _)
  if st.permits > 0 then
    set { st with permits := st.permits - 1 }
    (p.resolve () : m Unit)
  else
    set { st with waiters := st.waiters.enqueue p }
  return p

def tryAcquire (s : Semaphore m) : m Bool := s.state.atomically do
  let st ← get
  if st.permits > 0 then
    set { st with permits := st.permits - 1 }
    return true
  else
    return false

def release (s : Semaphore m) : m Unit := do
  let waiter? : Option (Promise m Unit) ← s.state.atomically do
    let st ← get
    match st.waiters.dequeue? with
    | some (w, waiters) => set { st with waiters }; return some w
    | none => set { st with permits := st.permits + 1 }; return none
  if let some w := waiter? then w.resolve ()

def availablePermits (s : Semaphore m) : m Nat := s.state.atomically do return (← get).permits
end Semaphore

/-! ## Cancellation token -/

private structure TokenState (m : Type → Type) [MonadConc m] where
  reason : Option Std.CancellationReason := none
  consumers : Array (Promise m Unit) := #[]

structure CancellationToken (m : Type → Type) [MonadConc m] where
  private mk ::
  private state : Mutex m (TokenState m)

namespace CancellationToken
def new : m (CancellationToken m) := return ⟨← Mutex.new {}⟩

/-- Only the first call has an effect. -/
def cancel (t : CancellationToken m) (reason : Std.CancellationReason := .cancel) : m Unit :=
  t.state.atomically do
    let st ← get
    if st.reason.isSome then return
    for p in st.consumers do (p.resolve () : m Unit)
    set ({ reason := some reason } : TokenState m)

def isCancelled (t : CancellationToken m) : m Bool :=
  t.state.atomically do return (← get).reason.isSome

def getCancellationReason (t : CancellationToken m) : m (Option Std.CancellationReason) :=
  t.state.atomically do return (← get).reason

/-- A task that finishes when the token is cancelled. -/
def wait (t : CancellationToken m) : m (Conc.Task m Unit) := t.state.atomically do
  let st ← get
  if st.reason.isSome then return Conc.Task.pure ()
  let p : Promise m Unit ← (Promise.new : m _)
  set { st with consumers := st.consumers.push p }
  return p.result!
end CancellationToken

/-! ## Channels -/

namespace ChannelImpl
open Std.CloseableChannel (Error)

private structure State (m : Type → Type) [MonadConc m] (α : Type) where
  values : Std.Queue α := ∅
  count : Nat := 0
  /-- Bounded: producers and consumers to be told (`true`) to try again. -/
  retrySend : Std.Queue (Promise m Bool) := ∅
  retryRecv : Std.Queue (Promise m Bool) := ∅
  /-- Unbounded and rendezvous: consumers to be handed a value. -/
  consumers : Std.Queue (Promise m (Option α)) := ∅
  /-- Rendezvous: producers with the value they offer. -/
  producers : Std.Queue (α × Promise m Bool) := ∅
  closed : Bool := false

/-- `Std.CloseableChannel` over any `MonadConc`. -/
structure Channel (m : Type → Type) [MonadConc m] (α : Type) where
  private mk ::
  private capacity : Option Nat
  private state : Mutex m (State m α)

def new (capacity : Option Nat) : m (Channel m α) := return ⟨capacity, ← Mutex.new {}⟩

/-- Assumes that the channel is open. -/
private def trySend' (capacity : Option Nat) (a : α) : AtomicT (State m α) m Bool := do
  let st ← get
  match capacity with
  | some (cap + 1) =>
    if st.count == cap + 1 then return false
    let st := { st with values := st.values.enqueue a, count := st.count + 1 }
    match st.retryRecv.dequeue? with
    | some (p, retryRecv) =>
      (p.resolve true : m Unit)
      set { st with retryRecv }
    | none => set st
    return true
  | _ => match st.consumers.dequeue? with
    | some (p, consumers) =>
      (p.resolve (some a) : m Unit)
      set { st with consumers }
      return true
    | none =>
      if capacity.isSome then return false
      set { st with values := st.values.enqueue a }
      return true

private def tryRecv' (capacity : Option Nat) : AtomicT (State m α) m (Option α) := do
  let st ← get
  if capacity == some 0 then
    match st.producers.dequeue? with
    | some ((a, p), producers) =>
      set { st with producers }
      (p.resolve true : m Unit)
      return some a
    | none => return none
  else match st.values.dequeue? with
    | some (a, values) =>
      let st := { st with values, count := st.count - 1 }
      match st.retrySend.dequeue? with
      | some (p, retrySend) =>
        (p.resolve true : m Unit)
        set { st with retrySend }
      | none => set st
      return some a
    | none => return none

def trySend (c : Channel m α) (a : α) : m Bool := c.state.atomically do
  if (← get).closed then return false else trySend' c.capacity a

partial def send (c : Channel m α) (a : α) : m (Conc.Task m (Except Error Unit)) :=
  c.state.atomically do
    let finished (r : Except Error Unit) : Conc.Task m (Except Error Unit) := Conc.Task.pure r
    if (← get).closed then return finished (.error .closed)
    if ← trySend' c.capacity a then return finished (.ok ())
    let p : Promise m Bool ← (Promise.new : m _)
    if c.capacity == some 0 then
      modify fun st => { st with producers := st.producers.enqueue (a, p) }
      return (fun ok => if ok then .ok () else .error .closed) <$> p.result!
    else
      modify fun st => { st with retrySend := st.retrySend.enqueue p }
      let t : Conc.Task m (Except IO.Error (Except Error Unit)) ←
        (bindTask p.result! fun ok => do
          if ok then return Except.ok <$> (← send c a) else return Conc.Task.pure (.ok (.error .closed)) : m _)
      return (fun | .ok r => r | .error _ => .error .closed) <$> t

partial def recv (c : Channel m α) : m (Conc.Task m (Option α)) :=
  c.state.atomically do
    if let some a ← tryRecv' c.capacity then return Conc.Task.pure (some a)
    if (← get).closed then return Conc.Task.pure none
    match c.capacity with
    | some (_ + 1) =>
      let p : Promise m Bool ← (Promise.new : m _)
      modify fun st => { st with retryRecv := st.retryRecv.enqueue p }
      let t : Conc.Task m (Except IO.Error (Option α)) ←
        (bindTask p.result! fun ok => do
          if ok then return Except.ok <$> (← recv c) else return Conc.Task.pure (.ok none) : m _)
      return (fun | .ok r => r | .error _ => none) <$> t
    | _ =>
      let p : Promise m (Option α) ← (Promise.new : m _)
      modify fun st => { st with consumers := st.consumers.enqueue p }
      return p.result!

def tryRecv (c : Channel m α) : m (Option α) := c.state.atomically (tryRecv' c.capacity)

def close (c : Channel m α) : m Unit := c.state.atomically do
  let st ← get
  if st.closed then throw (.userError (toString Error.alreadyClosed))
  for p in st.consumers.toArray do (p.resolve none : m Unit)
  for p in st.retryRecv.toArray do (p.resolve false : m Unit)
  for p in st.retrySend.toArray do (p.resolve false : m Unit)
  set { st with consumers := ∅, retryRecv := ∅, retrySend := ∅, closed := true }

def isClosed (c : Channel m α) : m Bool := c.state.atomically do return (← get).closed
end ChannelImpl
end Conc
