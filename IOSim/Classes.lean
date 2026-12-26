import Std.Sync.Channel

/-!
# Lean's concurrency primitives, abstracted over the monad

`MonadConc m` has the primitives of `IO` and `Std.Sync` under their usual names and semantics.
To make a program simulable, replace `IO` by `m`, `IO.Ref α` by `Ref m α`, and so on. With
`m := IO` the operations are Lean's own.

Pure tasks (`Task.spawn`, `Task.get`) are outside any monad, so they are not covered.
-/

class MonadConc (m : Type → Type) extends
    Monad m, MonadExceptOf IO.Error m, MonadFinally m where
  -- References
  Ref : Type → Type
  mkRef : α → m (Ref α)
  /-- A reference used only while holding a lock. Accesses to it are not scheduling points. -/
  mkGuardedRef : α → m (Ref α) := mkRef
  getRef : Ref α → m α
  setRef : Ref α → α → m Unit
  modifyGetRef : Ref α → (α → β × α) → m β
  -- Locks
  BaseMutex : Type
  newBaseMutex : m BaseMutex
  lock : BaseMutex → m Unit
  tryLock : BaseMutex → m Bool
  unlock : BaseMutex → m Unit
  Condvar : Type
  newCondvar : m Condvar
  waitCondvar : Condvar → BaseMutex → m Unit
  notifyOne : Condvar → m Unit
  notifyAll : Condvar → m Unit
  -- Tasks
  Task : Type → Type
  [functorTask : Functor Task]
  pureTask : α → Task α
  asTask : m α → (prio : _root_.Task.Priority) → m (Task (Except IO.Error α))
  mapTask : (α → m β) → Task α → (prio : _root_.Task.Priority) → m (Task (Except IO.Error β))
  bindTask : Task α → (α → m (Task (Except IO.Error β))) → (prio : _root_.Task.Priority) →
    m (Task (Except IO.Error β))
  wait : Task α → m α
  waitAny : (tasks : List (Task α)) → tasks.length > 0 → m α
  cancel : Task α → m Unit
  checkCanceled : m Bool
  hasFinished : Task α → m Bool
  -- Promises
  Promise : Type → Type
  newPromise : [Nonempty α] → m (Promise α)
  resolvePromise : Promise α → α → m Unit
  promiseResult? : Promise α → Task (Option α)
  promiseResult! : Promise α → Task α
  -- Time, randomness and output
  sleep : (ms : UInt32) → m Unit
  monoNanosNow : m Nat
  rand : (lo hi : Nat) → m Nat
  println : String → m Unit

namespace Conc

-- Operations that need no namespace of their own; they mirror `IO.*`.
export MonadConc (mkRef wait cancel checkCanceled hasFinished sleep monoNanosNow rand println)

abbrev Ref (m : Type → Type) [MonadConc m] (α : Type) : Type := MonadConc.Ref m α
abbrev BaseMutex (m : Type → Type) [MonadConc m] : Type := MonadConc.BaseMutex m
abbrev Condvar (m : Type → Type) [MonadConc m] : Type := MonadConc.Condvar m
abbrev Promise (m : Type → Type) [MonadConc m] (α : Type) : Type := MonadConc.Promise m α
/-- Protected so that `open Conc` leaves `Task` meaning Lean's. -/
protected abbrev Task (m : Type → Type) [MonadConc m] (α : Type) : Type := MonadConc.Task m α

variable {m : Type → Type} [MonadConc m]

instance : Functor (MonadConc.Task m) := MonadConc.functorTask
instance : Nonempty (m α) := ⟨throw (.userError "default")⟩

namespace Task
/-- An already finished task. -/
protected def pure (a : α) : Conc.Task m α := MonadConc.pureTask a
end Task

def asTask (act : m α) (prio := Task.Priority.default) :
    m (Conc.Task m (Except IO.Error α)) := MonadConc.asTask act prio

/-- Run `f` on the result of `t`, in a new task that uses no worker until `t` has finished. -/
def mapTask (f : α → m β) (t : Conc.Task m α) (prio := Task.Priority.default) :
    m (Conc.Task m (Except IO.Error β)) := MonadConc.mapTask f t prio

def bindTask (t : Conc.Task m α) (f : α → m (Conc.Task m (Except IO.Error β)))
    (prio := Task.Priority.default) : m (Conc.Task m (Except IO.Error β)) :=
  MonadConc.bindTask t f prio

/-- Wait for the first task to finish. As in `IO`, and unlike `wait`, a pool task blocked here
keeps its worker. -/
def waitAny (tasks : List (Conc.Task m α))
    (h : tasks.length > 0 := by exact Nat.zero_lt_succ _) : m α := MonadConc.waitAny tasks h

/-- `wait`, then rethrow the task's exception if it failed. -/
def waitOk (t : Conc.Task m (Except IO.Error α)) : m α := do
  match ← wait t with
  | .ok a => pure a
  | .error e => throw e

def monoMsNow : m Nat := return (← monoNanosNow) / 1000000

namespace Ref
def get (r : Ref m α) : m α := MonadConc.getRef r
def set (r : Ref m α) (a : α) : m Unit := MonadConc.setRef r a
def modifyGet (r : Ref m α) (f : α → β × α) : m β := MonadConc.modifyGetRef r f
def modify (r : Ref m α) (f : α → α) : m Unit := r.modifyGet fun a => ((), f a)
def swap (r : Ref m α) (a : α) : m α := r.modifyGet fun old => (old, a)
end Ref

namespace BaseMutex
def new : m (BaseMutex m) := MonadConc.newBaseMutex
def lock (x : BaseMutex m) : m Unit := MonadConc.lock x
def tryLock (x : BaseMutex m) : m Bool := MonadConc.tryLock x
def unlock (x : BaseMutex m) : m Unit := MonadConc.unlock x
end BaseMutex

namespace Condvar
def new : m (Condvar m) := MonadConc.newCondvar
def wait (c : Condvar m) (x : BaseMutex m) : m Unit := MonadConc.waitCondvar c x
def notifyOne (c : Condvar m) : m Unit := MonadConc.notifyOne c
def notifyAll (c : Condvar m) : m Unit := MonadConc.notifyAll c
end Condvar

namespace Promise
def new [Nonempty α] : m (Promise m α) := MonadConc.newPromise
/-- Only the first call has an effect. -/
def resolve (a : α) (p : Promise m α) : m Unit := MonadConc.resolvePromise p a
def result? (p : Promise m α) : Conc.Task m (Option α) := MonadConc.promiseResult? p
def result! (p : Promise m α) : Conc.Task m α := MonadConc.promiseResult! p
def isResolved (p : Promise m α) : m Bool := hasFinished p.result?
end Promise

/-! ## `Mutex` -/

/-- Code running under a `Mutex α`, with access to its state through `get` and `set`. -/
def AtomicT (α : Type) (m : Type → Type) [MonadConc m] (β : Type) : Type := ReaderT (Ref m α) m β

namespace AtomicT
instance : Monad (AtomicT α m) := inferInstanceAs (Monad (ReaderT (Ref m α) m))
instance : MonadExceptOf IO.Error (AtomicT α m) :=
  inferInstanceAs (MonadExceptOf IO.Error (ReaderT (Ref m α) m))
instance : MonadFinally (AtomicT α m) := inferInstanceAs (MonadFinally (ReaderT (Ref m α) m))
instance : MonadLift m (AtomicT α m) := ⟨fun x _ => x⟩
instance : Nonempty (AtomicT α m β) := ⟨throw (.userError "default")⟩
instance : MonadStateOf α (AtomicT α m) where
  get := fun r => r.get
  set a := fun r => r.set a
  modifyGet f := fun r => r.modifyGet f
end AtomicT

/-- A lock guarding a state of type `α`. -/
structure Mutex (m : Type → Type) [MonadConc m] (α : Type) where
  private mk ::
  private ref : Ref m α
  mutex : BaseMutex m

namespace Mutex
def new (a : α) : m (Mutex m α) :=
  return { ref := ← MonadConc.mkGuardedRef a, mutex := ← BaseMutex.new }

def atomically (x : Mutex m α) (k : AtomicT α m β) : m β := do
  x.mutex.lock
  try k x.ref finally x.mutex.unlock

def tryAtomically (x : Mutex m α) (k : AtomicT α m β) : m (Option β) := do
  if ← x.mutex.tryLock then
    try some <$> k x.ref finally x.mutex.unlock
  else
    return none

/-- Run `k` once `pred` holds, waiting on `cv` until it does. -/
def atomicallyOnce (x : Mutex m α) (cv : Condvar m) (pred : AtomicT α m Bool)
    (k : AtomicT α m β) : m β :=
  x.atomically do
    while !(← pred) do cv.wait x.mutex
    k
end Mutex
end Conc

/-! ## Channels

A class of its own because the `IO` instance is `Std.CloseableChannel` itself. -/

class MonadChannel (m : Type → Type) [MonadConc m] where
  CloseableChannel : Type → Type
  new : (capacity : Option Nat) → m (CloseableChannel α)
  trySend : CloseableChannel α → α → m Bool
  send : CloseableChannel α → α →
    m (MonadConc.Task m (Except Std.CloseableChannel.Error Unit))
  close : CloseableChannel α → m Unit
  isClosed : CloseableChannel α → m Bool
  tryRecv : CloseableChannel α → m (Option α)
  recv : CloseableChannel α → m (MonadConc.Task m (Option α))

namespace Conc

/-- A FIFO channel: unbounded, a rendezvous (capacity 0), or buffered. -/
abbrev CloseableChannel (m : Type → Type) [MonadConc m] [MonadChannel m] (α : Type) : Type :=
  MonadChannel.CloseableChannel m α

namespace CloseableChannel
variable {m : Type → Type} [MonadConc m] [MonadChannel m]

def new (capacity : Option Nat := none) : m (CloseableChannel m α) := MonadChannel.new capacity
def trySend (c : CloseableChannel m α) (a : α) : m Bool := MonadChannel.trySend c a
/-- The task finishes once the value has been handed over, or the channel is closed. -/
def send (c : CloseableChannel m α) (a : α) :
    m (Conc.Task m (Except Std.CloseableChannel.Error Unit)) := MonadChannel.send c a
/-- Throws if the channel is already closed. -/
def close (c : CloseableChannel m α) : m Unit := MonadChannel.close c
def isClosed (c : CloseableChannel m α) : m Bool := MonadChannel.isClosed c
def tryRecv (c : CloseableChannel m α) : m (Option α) := MonadChannel.tryRecv c
/-- The task finishes with `none` once the channel is closed and drained. -/
def recv (c : CloseableChannel m α) : m (Conc.Task m (Option α)) := MonadChannel.recv c

/-- The blocking view of a channel. -/
structure Sync (m : Type → Type) [MonadConc m] [MonadChannel m] (α : Type) where
  channel : CloseableChannel m α

def sync (c : CloseableChannel m α) : Sync m α := ⟨c⟩

/-- Throws if the channel is closed. -/
def Sync.send (c : Sync m α) (a : α) : m Unit := do
  if let .error e ← wait (← c.channel.send a) then throw (.userError (toString e))
def Sync.recv (c : Sync m α) : m (Option α) := do wait (← c.channel.recv)
end CloseableChannel
end Conc
