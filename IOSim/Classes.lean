/-
Adapted from Std/Async/Basic.lean, Init/System/IO.lean (`waitAny'`, `mapTasks`), and the files
Mutex, RecursiveMutex and SharedMutex in Std/Sync of Lean 4 (https://github.com/leanprover/lean4),
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Copyright (c) 2024-2025 Lean FRO, LLC. All rights reserved.
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Gabriel Ebner, Henrik Böving, Sofia Rodrigues, Mac Malone,
Luke Nelson, Jared Roesch, Leonardo de Moura, Sebastian Ullrich

Changed to work over the classes of this library instead of `IO`; the classes are new.
-/

import Init.System.Promise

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
  BaseSharedMutex : Type
  newBaseSharedMutex : m BaseSharedMutex
  writeLock : BaseSharedMutex → m Unit
  tryWriteLock : BaseSharedMutex → m Bool
  unlockWrite : BaseSharedMutex → m Unit
  readLock : BaseSharedMutex → m Unit
  tryReadLock : BaseSharedMutex → m Bool
  unlockRead : BaseSharedMutex → m Unit
  BaseRecursiveMutex : Type
  newBaseRecursiveMutex : m BaseRecursiveMutex
  lockRecursive : BaseRecursiveMutex → m Unit
  tryLockRecursive : BaseRecursiveMutex → m Bool
  unlockRecursive : BaseRecursiveMutex → m Unit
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
  getTaskState : Task α → m IO.TaskState
  -- Promises
  Promise : Type → Type
  newPromise : [Nonempty α] → m (Promise α)
  resolvePromise : Promise α → α → m Unit
  promiseResult? : Promise α → Task (Option α)
  promiseResult! : Promise α → Task α
  -- Time, randomness and output
  sleep : (ms : UInt32) → m Unit
  /-- A task that finishes after this time, and needs no thread for it. -/
  sleepTask : (ms : UInt32) → m (Task Unit)
  monoNanosNow : m Nat
  rand : (lo hi : Nat) → m Nat
  println : String → m Unit

namespace Conc

-- Operations that need no namespace of their own; they mirror `IO.*`.
export MonadConc (mkRef wait cancel checkCanceled hasFinished getTaskState sleep sleepTask monoNanosNow rand println)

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

/-- The first result, and the other tasks. -/
def waitAny' (tasks : List (Conc.Task m α))
    (h : tasks.length > 0 := by exact Nat.zero_lt_succ _) : m (α × List (Conc.Task m α)) := do
  let (i, a) ← waitAny (tasks.mapIdx fun i t => (fun a => (i, a)) <$> t) (by simpa using h)
  return (a, tasks.eraseIdx i)

/-- `mapTask`, ignoring the result. -/
def chainTask (t : Conc.Task m α) (f : α → m Unit) (prio := Task.Priority.default) : m Unit :=
  discard (mapTask f t prio)

/-- Run `f` on the results of all tasks. -/
def mapTasks (f : List α → m β) (tasks : List (Conc.Task m α)) (prio := Task.Priority.default) :
    m (Conc.Task m (Except IO.Error β)) := go tasks []
where
  go : List (Conc.Task m α) → List α → m (Conc.Task m (Except IO.Error β))
    | [], as => asTask (f as.reverse) prio
    | [t], as => mapTask (fun a => f (a :: as).reverse) t prio
    | t :: ts, as => bindTask t (fun a => go ts (a :: as)) prio

/-- The result of a task that may fail, or `none` if it takes longer than `ms`. The task goes on
regardless. -/
def waitTimeout (t : Conc.Task m (Except IO.Error α)) (ms : UInt32) : m (Option α) := do
  let timer ← sleepTask ms
  -- A finished task wins over a finished timer.
  match ← waitAny [some <$> t, (fun _ => none) <$> timer] with
  | some (.ok a) => return some a
  | some (.error e) => throw e
  | none => return none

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

/-- Compute something in a new task. This takes the place of `_root_.Task.spawn`, which a simulation cannot
see. Use `wait` instead of `Task.get`. -/
protected def Task.spawn (f : Unit → α) (prio := Task.Priority.default) : m (Conc.Task m α) := do
  let _ : Nonempty α := ⟨f ()⟩
  let p : Promise m α ← Promise.new
  discard (asTask (do p.resolve (f ())) prio)
  return p.result!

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

/-! ## Other locks -/

namespace BaseSharedMutex
def new : m (MonadConc.BaseSharedMutex m) := MonadConc.newBaseSharedMutex
end BaseSharedMutex

/-- A lock that allows several readers or one writer. -/
structure SharedMutex (m : Type → Type) [MonadConc m] (α : Type) where
  private mk ::
  private ref : Ref m α
  mutex : MonadConc.BaseSharedMutex m

namespace SharedMutex
def new (a : α) : m (SharedMutex m α) :=
  return { ref := ← MonadConc.mkGuardedRef a, mutex := ← BaseSharedMutex.new }

def atomically (x : SharedMutex m α) (k : AtomicT α m β) : m β := do
  MonadConc.writeLock x.mutex
  try k x.ref finally MonadConc.unlockWrite x.mutex

def tryAtomically (x : SharedMutex m α) (k : AtomicT α m β) : m (Option β) := do
  if ← MonadConc.tryWriteLock x.mutex then
    try some <$> k x.ref finally MonadConc.unlockWrite x.mutex
  else return none

def atomicallyRead (x : SharedMutex m α) (k : ReaderT α m β) : m β := do
  MonadConc.readLock x.mutex
  try k (← x.ref.get) finally MonadConc.unlockRead x.mutex

def tryAtomicallyRead (x : SharedMutex m α) (k : ReaderT α m β) : m (Option β) := do
  if ← MonadConc.tryReadLock x.mutex then
    try some <$> k (← x.ref.get) finally MonadConc.unlockRead x.mutex
  else return none
end SharedMutex

/-- A lock that a thread may take again while it holds it. -/
structure RecursiveMutex (m : Type → Type) [MonadConc m] (α : Type) where
  private mk ::
  private ref : Ref m α
  mutex : MonadConc.BaseRecursiveMutex m

namespace RecursiveMutex
def new (a : α) : m (RecursiveMutex m α) :=
  return { ref := ← MonadConc.mkGuardedRef a, mutex := ← MonadConc.newBaseRecursiveMutex }

def atomically (x : RecursiveMutex m α) (k : AtomicT α m β) : m β := do
  MonadConc.lockRecursive x.mutex
  try k x.ref finally MonadConc.unlockRecursive x.mutex

def tryAtomically (x : RecursiveMutex m α) (k : AtomicT α m β) : m (Option β) := do
  if ← MonadConc.tryLockRecursive x.mutex then
    try some <$> k x.ref finally MonadConc.unlockRecursive x.mutex
  else return none
end RecursiveMutex

/-! ## Combinators of `Std.Async`

They work in every monad here. In `IO` the caller blocks, in `Async` it does not. -/

/-- Run both at the same time. If one fails, the other goes on. -/
def concurrently (x : m α) (y : m β) (prio := Task.Priority.default) : m (α × β) := do
  let a ← asTask x prio
  let b ← asTask y prio
  return (← waitOk a, ← waitOk b)

def concurrentlyAll (xs : Array (m α)) (prio := Task.Priority.default) : m (Array α) := do
  (← xs.mapM (asTask · prio)).mapM waitOk

/-- The outcome of whichever ends first. The others go on. -/
def raceAll (xs : Array (m α)) (prio := Task.Priority.default) : m α := do
  let p : Promise m (Except IO.Error α) ← Promise.new
  for x in xs do chainTask (← asTask x prio) p.resolve
  MonadExcept.ofExcept (← wait p.result!)

def race (x y : m α) (prio := Task.Priority.default) : m α := raceAll #[x, y] prio

def background (x : m α) (prio := Task.Priority.default) : m Unit := discard (asTask x prio)

end Conc
