/-
Adapted from Std/Async/ContextAsync.lean and the files Barrier, Broadcast, CancellationContext,
CancellationToken, Channel, Notify, Semaphore and StreamMap in Std/Sync of Lean 4 (https://github.com/leanprover/lean4),
Copyright (c) 2025-2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Henrik Böving, Sofia Rodrigues

Changed to work over the classes of this library instead of `IO`, and rewritten in part.
-/

import Init.Data.Queue
import Std.Data.TreeMap
import Std.Data.TreeSet
import Std.Sync.CancellationToken
import Std.Sync.Broadcast
import IOSim.ChannelClasses

/-!
# `Std.Sync` data structures over `MonadConc`

These follow the algorithms in `Std` step by step, so that a simulation has the interleavings the
real ones have.
-/

namespace Conc
variable {m : Type → Type} [MonadConc m]

/-- Someone waiting for an `α`, alone or among other events. -/
private inductive Consumer (m : Type → Type) [MonadConc m] (α : Type) where
  | normal (promise : Promise m α)
  | select (waiter : Waiter m α)

/-- False if the consumer has got something else meanwhile. -/
private def Consumer.resolve (c : Consumer m α) (a : α) : m Bool :=
  match c with
  | .normal p => do p.resolve a; return true
  | .select w => w.race (n := m) (pure false) fun p => do p.resolve (.ok a); return true

private def Consumer.isWaiting : Consumer m α → m Bool
  | .normal _ => pure true
  | .select w => return !(← w.checkFinished)

private def filterQueue (q : Std.Queue α) (p : α → m Bool) : m (Std.Queue α) := do
  return (← q.toArray.filterM p).foldl (·.enqueue ·) ∅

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

/-! ## Barrier -/

/-- Blocks threads until a number of them have arrived. -/
structure Barrier (m : Type → Type) [MonadConc m] where
  private mk ::
  /-- How many have arrived, and how often the barrier has opened. -/
  private state : Mutex m (Nat × Nat)
  private cvar : Condvar m
  numThreads : Nat

namespace Barrier
def new (numThreads : Nat) : m (Barrier m) :=
  return { state := ← Mutex.new (0, 0), cvar := ← Condvar.new, numThreads }

/-- Blocks the thread. One of them gets `true`. -/
def wait (b : Barrier m) : m Bool := b.state.atomically do
  let (count, generation) ← get
  if count + 1 < b.numThreads then
    set (count + 1, generation)
    while (← get).2 == generation do (b.cvar.wait b.state.mutex : m Unit)
    return false
  else
    set (0, generation + 1)
    (b.cvar.notifyAll : m Unit)
    return true
end Barrier

/-! ## Notify -/

/-- Wakes those who wait at the moment. Nothing is remembered for later ones. -/
structure Notify (m : Type → Type) [MonadConc m] where
  private mk ::
  private consumers : Mutex m (Std.Queue (Consumer m Unit))

namespace Notify
def new : m (Notify m) := return ⟨← Mutex.new ∅⟩

def notify (n : Notify m) : m Unit := n.consumers.atomically do
  for c in (← modifyGet fun q => (q, ∅)).toArray do let _ ← (c.resolve () : m Bool)

/-- Wake one waiter. False if there is none. -/
def notifyOne (n : Notify m) : m Bool := n.consumers.atomically do
  while true do
    let some (c, rest) := (← get).dequeue? | break
    set rest
    if ← (c.resolve () : m Bool) then return true
  return false

def wait (n : Notify m) : m (Conc.Task m Unit) := n.consumers.atomically do
  let p : Promise m Unit ← (Promise.new : m _)
  modify (·.enqueue (.normal p))
  return p.result!

def selector (n : Notify m) : Selector m Unit where
  tryFn := return none
  registerFn w := n.consumers.atomically do modify (·.enqueue (.select w))
  unregisterFn := n.consumers.atomically do
    set (← (filterQueue (← get) Consumer.isWaiting : m _))
end Notify

/-! ## Cancellation -/

private structure TokenState (m : Type → Type) [MonadConc m] where
  reason : Option Std.CancellationReason := none
  consumers : Std.Queue (Consumer m Unit) := ∅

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
    for c in st.consumers.toArray do let _ ← (c.resolve () : m Bool)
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
  set { st with consumers := st.consumers.enqueue (.normal p) }
  return p.result!

def selector (t : CancellationToken m) : Selector m Unit where
  tryFn := return if ← t.isCancelled then some () else none
  registerFn w := t.state.atomically do
    if (← get).reason.isSome then
      let _ ← ((Consumer.select w).resolve () : m Bool)
    else modify fun st => { st with consumers := st.consumers.enqueue (.select w) }
  unregisterFn := t.state.atomically do
    let consumers ← (filterQueue (← get).consumers Consumer.isWaiting : m _)
    modify ({ · with consumers })
end CancellationToken

private structure ContextState (m : Type → Type) [MonadConc m] where
  tokens : Std.TreeMap Nat (CancellationToken m × Std.TreeSet Nat) := {}
  nextId : Nat := 1

/-- A tree of cancellation tokens: cancelling one cancels those below it. -/
structure CancellationContext (m : Type → Type) [MonadConc m] where
  private mk ::
  private state : Mutex m (ContextState m)
  token : CancellationToken m
  private id : Nat
  private parent? : Option Nat := none

namespace CancellationContext
def new : m (CancellationContext m) := do
  let token : CancellationToken m ← CancellationToken.new
  return { state := ← Mutex.new { tokens := .empty |>.insert 0 (token, ∅) }, token, id := 0 }

/-- A context below this one, or this one if it is already cancelled. -/
def fork (c : CancellationContext m) : m (CancellationContext m) := c.state.atomically do
  if ← (c.token.isCancelled : m Bool) then return c
  let token : CancellationToken m ← (CancellationToken.new : m _)
  let st ← get
  let id := st.nextId
  set { st with
    nextId := id + 1
    tokens := (st.tokens.insert id (token, ∅)).modify c.id fun (t, below) => (t, below.insert id) }
  return { state := c.state, token, id, parent? := some c.id }

/-- The tokens at and below `id`, those further down first. -/
private partial def subtree (st : ContextState m) (id : Nat) : List (Nat × CancellationToken m) :=
  match st.tokens[id]? with
  | none => []
  | some (token, below) => below.toList.flatMap (subtree st) ++ [(id, token)]

def cancel (c : CancellationContext m) (reason : Std.CancellationReason := .cancel) : m Unit := do
  if ← c.token.isCancelled then return
  c.state.atomically do
    let st ← get
    let cancelled := subtree st c.id
    for (_, token) in cancelled do (token.cancel reason : m Unit)
    let tokens := cancelled.foldl (fun ts (id, _) => ts.erase id) st.tokens
    set { st with tokens := match c.parent? with
      | some p => tokens.modify p fun (t, below) => (t, below.erase c.id)
      | none => tokens }

def isCancelled (c : CancellationContext m) : m Bool := c.token.isCancelled
def getCancellationReason (c : CancellationContext m) : m (Option Std.CancellationReason) :=
  c.token.getCancellationReason
def done (c : CancellationContext m) : m (Conc.Task m Unit) := c.token.wait
def doneSelector (c : CancellationContext m) : Selector m Unit := c.token.selector
/-- How many contexts at and below this one are not cancelled. -/
def countAliveTokens (c : CancellationContext m) : m Nat :=
  c.state.atomically do return (subtree (← get) c.id).length
end CancellationContext

/-! ## Broadcast -/

namespace Broadcast

private structure Slot (α : Type) where
  value : α
  /-- How many receivers have not seen it. -/
  remaining : Nat

private structure State (m : Type → Type) [MonadConc m] (α : Type) where
  capacity : Nat
  buffer : Array (Slot α) := #[]
  /-- How many messages have left the buffer. -/
  dropped : Nat := 0
  /-- The number of the message that each receiver gets next. -/
  receivers : Std.TreeMap Nat Nat := {}
  nextId : Nat := 0
  producers : Std.Queue (Promise m Bool) := ∅
  /-- Receivers to be told to try again (`true`), or that the channel is closed. -/
  waiters : Std.Queue (Promise m Bool × Option (Waiter m (Option α))) := ∅
  closed : Bool := false

end Broadcast

/-- A channel that gives each message to everyone who has subscribed. -/
structure Broadcast (m : Type → Type) [MonadConc m] (α : Type) where
  private mk ::
  private state : Mutex m (Broadcast.State m α)

structure Broadcast.Receiver (m : Type → Type) [MonadConc m] (α : Type) where
  private mk ::
  private state : Mutex m (Broadcast.State m α)
  private id : Nat

namespace Broadcast

/-- Sending blocks while `capacity` messages have not been received by all. -/
def new (capacity : Nat := 16) (_ : capacity > 0 := by decide) : m (Broadcast m α) :=
  return ⟨← Mutex.new { capacity }⟩

/-- Receives what is sent from now on. -/
def subscribe (b : Broadcast m α) : m (Receiver m α) := b.state.atomically do
  let st ← get
  set { st with
    nextId := st.nextId + 1
    receivers := st.receivers.insert st.nextId (st.dropped + st.buffer.size) }
  return ⟨b.state, st.nextId⟩

/-- Assumes that the channel is open. -/
private def trySend' (a : α) : AtomicT (State m α) m (Option Nat) := do
  let st ← get
  let n := st.receivers.size
  if n == 0 then return some 0
  if st.buffer.size ≥ st.capacity then return none
  set { st with buffer := st.buffer.push { value := a, remaining := n }, waiters := ∅ }
  for (p, _) in st.waiters.toArray do (p.resolve true : m Unit)
  return some n

/-- To how many receivers it was sent, or `none` if it was not. -/
def trySend (b : Broadcast m α) (a : α) : m (Option Nat) := b.state.atomically do
  if (← get).closed then return none else trySend' a

partial def send (b : Broadcast m α) (a : α) : m (Conc.Task m (Except Std.Broadcast.Error Nat)) :=
  b.state.atomically do
    let finished (r : Except Std.Broadcast.Error Nat) :
      Conc.Task m (Except Std.Broadcast.Error Nat) := Conc.Task.pure r
    if (← get).closed then return finished (.error .closed)
    if let some n ← trySend' a then return finished (.ok n)
    let p : Promise m Bool ← (Promise.new : m _)
    modify fun st => { st with producers := st.producers.enqueue p }
    let t : Conc.Task m (Except IO.Error (Except Std.Broadcast.Error Nat)) ←
      (bindTask p.result! fun ok => do
        if ok then return Except.ok <$> (← send b a)
        else return Conc.Task.pure (.ok (.error .closed)) : m _)
    return (fun | .ok r => r | .error _ => .error .closed) <$> t

/-- Throws if the channel is already closed. What is in the buffer can still be received. -/
def close (b : Broadcast m α) : m Unit := b.state.atomically do
  let st : State m α ← get
  if st.closed then throw (.userError (toString Std.Broadcast.Error.alreadyClosed))
  for (p, _) in st.waiters.toArray do (p.resolve false : m Unit)
  for p in st.producers.toArray do (p.resolve false : m Unit)
  set ({ st with waiters := ∅, producers := ∅, closed := true } : State m α)

def isClosed (b : Broadcast m α) : m Bool := b.state.atomically do return (← get).closed

namespace Receiver

private def tryRecv' (id : Nat) : AtomicT (State m α) m (Option α) := do
  let st ← get
  let some next := st.receivers[id]? | return none
  let index := next - st.dropped
  let some slot := st.buffer[index]? | return none
  let mut st := { st with
    receivers := st.receivers.insert id (next + 1)
    buffer := st.buffer.setIfInBounds index { slot with remaining := slot.remaining - 1 } }
  while st.buffer[0]?.any (·.remaining == 0) do
    st := { st with buffer := st.buffer.extract 1 st.buffer.size, dropped := st.dropped + 1 }
    if let some (p, producers) := st.producers.dequeue? then
      (p.resolve true : m Unit)
      st := { st with producers }
  set st
  return some slot.value

def tryRecv (r : Receiver m α) : m (Option α) := r.state.atomically (tryRecv' r.id)

/-- The task finishes with `none` once the channel is closed and drained, or after `unsubscribe`. -/
partial def recv (r : Receiver m α) : m (Conc.Task m (Option α)) := r.state.atomically do
  if let some a ← tryRecv' r.id then return Conc.Task.pure (some a)
  let st ← get
  if st.closed || !st.receivers.contains r.id then return Conc.Task.pure none
  let p : Promise m Bool ← (Promise.new : m _)
  set { st with waiters := st.waiters.enqueue (p, none) }
  let t : Conc.Task m (Except IO.Error (Option α)) ← (bindTask p.result! fun ok => do
    if ok then return Except.ok <$> (← recv r) else return Conc.Task.pure (.ok none) : m _)
  return (fun | .ok a => a | .error _ => none) <$> t

/-- Throws if this was done before. -/
def unsubscribe (r : Receiver m α) : m Unit := r.state.atomically do
  if !(← get).receivers.contains r.id then
    throw (.userError (toString Std.Broadcast.Error.notSubscribed))
  while (← tryRecv' r.id).isSome do pure ()
  modify fun st => { st with receivers := st.receivers.erase r.id }

private partial def register (r : Receiver m α) (w : Waiter m (Option α)) : m Unit :=
  r.state.atomically do
    let st ← get
    let ready := st.closed || st.receivers[r.id]?.any (· < st.dropped + st.buffer.size)
    if ready then
      w.race
        (lose := do
          -- Pass on to the next one what this one may have been woken for.
          if let some ((p, _), waiters) := st.waiters.dequeue? then
            set { st with waiters }
            (p.resolve true : m Unit))
        (win := fun promise => do
          let a ← tryRecv' r.id
          (promise.resolve (.ok a) : m Unit))
    else
      let p : Promise m Bool ← (Promise.new : m _)
      set { st with waiters := st.waiters.enqueue (p, some w) }
      (chainTask p.result! fun ok =>
        if ok then register r w
        else w.race (n := m) (pure ()) (·.resolve (.ok none)) : m Unit)

def recvSelector (r : Receiver m α) : Selector m (Option α) where
  tryFn := r.state.atomically do
    if let some a ← tryRecv' r.id then return some (some a)
    return if (← get).closed then some none else none
  registerFn := register r
  unregisterFn := do
    let gone ← r.state.atomically do
      let st ← get
      let (gone, waiters) ← (split st.waiters : m _)
      set { st with waiters }
      return gone
    for p in gone do p.resolve false
where
  split (q : Std.Queue (Promise m Bool × Option (Waiter m (Option α)))) := do
    let mut gone := []
    let mut kept := ∅
    for (p, w?) in q.toArray do
      if ← (match w? with | some w => w.checkFinished | none => pure false : m Bool) then
        gone := p :: gone
      else kept := kept.enqueue (p, w?)
    return (gone, kept)

end Receiver
end Broadcast

/-! ## Channels -/

namespace ChannelImpl
open Std.CloseableChannel (Error)

private structure State (m : Type → Type) [MonadConc m] (α : Type) where
  values : Std.Queue α := ∅
  count : Nat := 0
  /-- Bounded: producers and consumers to be told (`true`) to try again. -/
  retrySend : Std.Queue (Promise m Bool) := ∅
  retryRecv : Std.Queue (Promise m Bool × Option (Waiter m (Option α))) := ∅
  /-- Unbounded and rendezvous: consumers to be handed a value. -/
  consumers : Std.Queue (Consumer m (Option α)) := ∅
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
  match capacity with
  | some (cap + 1) =>
    let st ← get
    if st.count == cap + 1 then return false
    let st := { st with values := st.values.enqueue a, count := st.count + 1 }
    match st.retryRecv.dequeue? with
    | some ((p, _), retryRecv) =>
      (p.resolve true : m Unit)
      set { st with retryRecv }
    | none => set st
    return true
  | _ =>
    while true do
      let some (c, consumers) := (← get).consumers.dequeue? | break
      modify ({ · with consumers })
      if ← (c.resolve (some a) : m Bool) then return true
    if capacity.isSome then return false
    modify fun st => { st with values := st.values.enqueue a }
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
          if ok then return Except.ok <$> (← send c a)
          else return Conc.Task.pure (.ok (.error .closed)) : m _)
      return (fun | .ok r => r | .error _ => .error .closed) <$> t

partial def recv (c : Channel m α) : m (Conc.Task m (Option α)) :=
  c.state.atomically do
    if let some a ← tryRecv' c.capacity then return Conc.Task.pure (some a)
    if (← get).closed then return Conc.Task.pure none
    match c.capacity with
    | some (_ + 1) =>
      let p : Promise m Bool ← (Promise.new : m _)
      modify fun st => { st with retryRecv := st.retryRecv.enqueue (p, none) }
      let t : Conc.Task m (Except IO.Error (Option α)) ←
        (bindTask p.result! fun ok => do
          if ok then return Except.ok <$> (← recv c) else return Conc.Task.pure (.ok none) : m _)
      return (fun | .ok r => r | .error _ => none) <$> t
    | _ =>
      let p : Promise m (Option α) ← (Promise.new : m _)
      modify fun st => { st with consumers := st.consumers.enqueue (.normal p) }
      return p.result!

def tryRecv (c : Channel m α) : m (Option α) := c.state.atomically (tryRecv' c.capacity)

def close (c : Channel m α) : m Unit := c.state.atomically do
  let st ← get
  if st.closed then throw (.userError (toString Error.alreadyClosed))
  for c in st.consumers.toArray do let _ ← (c.resolve none : m Bool)
  for (p, _) in st.retryRecv.toArray do (p.resolve false : m Unit)
  for p in st.retrySend.toArray do (p.resolve false : m Unit)
  set { st with consumers := ∅, retryRecv := ∅, retrySend := ∅, closed := true }

def isClosed (c : Channel m α) : m Bool := c.state.atomically do return (← get).closed

private def isReady (capacity : Option Nat) (st : State m α) : Bool :=
  st.closed || if capacity == some 0 then !st.producers.isEmpty else !st.values.isEmpty

private partial def register (c : Channel m α) (w : Waiter m (Option α)) : m Unit :=
  c.state.atomically do
    let st ← get
    if isReady c.capacity st then
      w.race
        (lose := do
          -- Pass on to the next one what this one may have been woken for.
          if let some ((p, _), retryRecv) := st.retryRecv.dequeue? then
            set { st with retryRecv }
            (p.resolve true : m Unit))
        (win := fun promise => do
          let a ← tryRecv' c.capacity
          (promise.resolve (.ok a) : m Unit))
    else if c.capacity matches some (_ + 1) then
      let p : Promise m Bool ← (Promise.new : m _)
      set { st with retryRecv := st.retryRecv.enqueue (p, some w) }
      (chainTask p.result! fun ok =>
        if ok then register c w
        else w.race (n := m) (pure ()) (·.resolve (.ok none)) : m Unit)
    else set { st with consumers := st.consumers.enqueue (.select w) }

def recvSelector (c : Channel m α) : Selector m (Option α) where
  tryFn := c.state.atomically do
    if isReady c.capacity (← get) then return some (← tryRecv' c.capacity) else return none
  registerFn := register c
  unregisterFn := do
    let gone ← c.state.atomically do
      let st ← get
      let consumers ← (filterQueue st.consumers Consumer.isWaiting : m _)
      let (gone, retryRecv) ← (Broadcast.Receiver.recvSelector.split st.retryRecv : m _)
      set { st with consumers, retryRecv }
      return gone
    for p in gone do p.resolve false

end ChannelImpl

/-! ## Stream map -/

/-- Selectors with names, to be waited for together. -/
structure StreamMap (m : Type → Type) [MonadConc m] (α β : Type) where
  private mk ::
  private streams : Array (α × Selector m β)

namespace StreamMap
def empty : StreamMap m α β := ⟨#[]⟩
def unregister [BEq α] (s : StreamMap m α β) (name : α) : StreamMap m α β :=
  ⟨s.streams.filter (·.1 != name)⟩
def register [BEq α] (s : StreamMap m α β) (name : α) (stream : Selector m β) : StreamMap m α β :=
  ⟨(s.unregister name).streams.push (name, stream)⟩
def keys (s : StreamMap m α β) : Array α := s.streams.map (·.1)
def size (s : StreamMap m α β) : Nat := s.streams.size
private def selectables (s : StreamMap m α β) : Array (Selectable m (α × β)) :=
  s.streams.map fun (name, stream) => .case stream fun b => pure (name, b)
def selector (s : StreamMap m α β) : m (Selector m (α × β)) := Selectable.combine s.selectables
/-- The next event, and where it comes from. -/
def recv (s : StreamMap m α β) : m (α × β) := Selectable.one s.selectables
def tryRecv (s : StreamMap m α β) : m (Option (α × β)) := Selectable.tryOne s.selectables
end StreamMap

/-! ## Programs that can be cancelled -/

/-- A program with a `CancellationContext`. `ContextAsync` in `Std` is this over `Async`. -/
abbrev ContextT (m : Type → Type) [MonadConc m] (α : Type) : Type := ReaderT (CancellationContext m) m α

namespace ContextT

/-- Run in a new context, which is cancelled at the end. -/
protected def run (x : ContextT m α) : m α := do
  let ctx : CancellationContext m ← CancellationContext.new
  try ReaderT.run x ctx finally ctx.cancel

def getContext : ContextT m (CancellationContext m) := read
def isCancelled : ContextT m Bool := fun ctx => ctx.isCancelled
def getCancellationReason : ContextT m (Option Std.CancellationReason) :=
  fun ctx => ctx.getCancellationReason
def cancel (reason : Std.CancellationReason := .cancel) : ContextT m Unit := fun ctx => ctx.cancel reason
def awaitCancellation : ContextT m Unit := fun ctx => do wait (← ctx.done)
def doneSelector : ContextT m (Selector m Unit) := fun ctx => pure ctx.doneSelector

private def within (ctx : CancellationContext m) (x : ContextT m α) (onError : m Unit := pure ()) :
    m α := do
  let attempt : m α := try ReaderT.run x ctx catch e => do onError; throw e
  try attempt finally ctx.cancel

/-- Run both, each in its own context. If one fails, the other is cancelled. -/
def concurrently (x : ContextT m α) (y : ContextT m β) (prio := Task.Priority.default) :
    ContextT m (α × β) := fun ctx => do
  let both ← ctx.fork
  let (a, b) := (← both.fork, ← both.fork)
  let r ← Conc.concurrently (within a x both.cancel) (within b y both.cancel) prio
  both.cancel
  return r

def concurrentlyAll (xs : Array (ContextT m α)) (prio := Task.Priority.default) :
    ContextT m (Array α) := fun ctx => do
  let all ← ctx.fork
  let tasks ← xs.mapM fun x => do
    let own ← all.fork
    asTask (within own x all.cancel) prio
  try tasks.mapM waitOk finally all.cancel

/-- The outcome of whichever ends first. The others are cancelled. -/
def raceAll (xs : Array (ContextT m α)) (prio := Task.Priority.default) : ContextT m α := fun ctx => do
  let all ← ctx.fork
  let p : Promise m (Except IO.Error α) ← Promise.new
  for x in xs do
    let own ← all.fork
    chainTask (← asTask (ReaderT.run x own) prio) p.resolve
  let r ← wait p.result!
  all.cancel
  MonadExcept.ofExcept r

def race (x y : ContextT m α) (prio := Task.Priority.default) : ContextT m α := raceAll #[x, y] prio

/-- Run in the background, until this context is cancelled. -/
def background (x : ContextT m α) (prio := Task.Priority.default) : ContextT m Unit := fun ctx => do
  let own ← ctx.fork
  discard (asTask (within own x) prio)

/-- Run in the background, in a context that does not depend on this one. -/
def disown (x : ContextT m α) (prio := Task.Priority.default) : ContextT m Unit := fun _ => do
  discard (asTask (ReaderT.run x (← CancellationContext.new)) prio)

end ContextT
end Conc
