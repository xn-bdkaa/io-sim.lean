/-
Adapted from Std/Async/Basic.lean of Lean 4 (https://github.com/leanprover/lean4),
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Henrik Böving, Sofia Rodrigues, Mac Malone

Changed to work over the classes of this library instead of `IO`, and rewritten in part.
-/

import IOSim.Classes

/-!
# `Async`: concurrency without threads that wait

`Async m α` is `Std.Async α` over an arbitrary `m`. It is itself a `MonadConc`: a program over
`MonadConc` also runs in `Async m`. There `wait` and `sleep` do not block, but make the rest of the
program a task that depends on what is waited for, so a few workers can serve many waiting programs.

Locks and condition variables still block a thread, as in `Std`. Do not wait for a task while holding
a lock: the rest of the program may continue on another thread, which does not hold it.
-/

namespace Conc

/-- A value, or a task that will have it. -/
inductive MaybeTask (m : Type → Type) [MonadConc m] (α : Type) where
  | pure (a : α)
  | ofTask (t : MonadConc.Task m α)

/-- A program that can wait without blocking a thread. -/
structure Async (m : Type → Type) [MonadConc m] (α : Type) where
  /-- Does not throw. -/
  private mk ::
  private raw : m (MaybeTask m (Except IO.Error α))

namespace Async
variable {m : Type → Type} [MonadConc m]

private def attempt (x : m α) : m (Except IO.Error α) :=
  tryCatch (Except.ok <$> x) fun e => pure (.error e)

/-- Run something that may block. -/
protected def lift (x : m α) : Async m α := ⟨.pure <$> attempt x⟩

protected def ofExcept (r : Except IO.Error α) : Async m α := ⟨pure (.pure r)⟩

/-- Wait for a task and rethrow its exception. -/
def await (t : Conc.Task m (Except IO.Error α)) : Async m α := ⟨pure (.ofTask t)⟩

/-- Run up to the first wait. The task does the rest. -/
def start (x : Async m α) : m (Conc.Task m (Except IO.Error α)) := do
  match ← x.raw with
  | .pure a => return MonadConc.pureTask a
  | .ofTask t => return t

/-- Continue with the outcome. -/
private def andThen (x : Async m α) (f : Except IO.Error α → Async m β) : Async m β := ⟨do
  match ← x.raw with
  | .pure r => (f r).raw
  | .ofTask t => return .ofTask (← bindTask t fun r => (f r).start)⟩

instance : Monad (Async m) where
  pure a := .ofExcept (.ok a)
  map f x := x.andThen fun r => .ofExcept (r.map f)
  bind x f := x.andThen fun
    | .ok a => f a
    | .error e => .ofExcept (.error e)

instance : MonadLift m (Async m) := ⟨Async.lift⟩

instance : MonadExceptOf IO.Error (Async m) where
  throw e := .ofExcept (.error e)
  tryCatch x f := x.andThen fun
    | .ok a => .ofExcept (.ok a)
    | .error e => f e

instance : MonadFinally (Async m) where
  tryFinally' x f := x.andThen fun
    | .ok a => (f (some a)).andThen fun
      | .ok b => .ofExcept (.ok (a, b))
      | .error e => .ofExcept (.error e)
    | .error e => (f none).andThen fun
      | .ok _ => .ofExcept (.error e)
      | .error e => .ofExcept (.error e)

instance : Nonempty (Async m α) := ⟨throw (.userError "default")⟩

/-- Run in a new task. -/
protected def asTask (x : Async m α) (prio := Task.Priority.default) :
    m (Conc.Task m (Except IO.Error α)) := do
  bindTask (← asTask x.raw prio) fun
    | .ok (.pure r) => pure (MonadConc.pureTask r)
    | .ok (.ofTask t) => pure t
    | .error e => pure (MonadConc.pureTask (.error e))

/-- Run, blocking the thread until the end. -/
protected def block (x : Async m α) (prio := Task.Priority.default) : m α := do
  waitOk (← x.asTask prio)

private def waitTask (t : Conc.Task m α) : Async m α := ⟨pure (.ofTask (Except.ok <$> t))⟩

private def waitAnyTask (tasks : List (Conc.Task m α)) : Async m α := ⟨do
  for t in tasks do
    if ← hasFinished t then return .ofTask (Except.ok <$> t)
  let some first := tasks.head? | return .pure (.error (.userError "waitAny: no tasks"))
  let _ := first
  let p : Promise m (Except IO.Error α) ← Promise.new
  for t in tasks do chainTask t fun a => p.resolve (.ok a)
  return .ofTask p.result!⟩

instance : MonadConc (Async m) where
  Ref := MonadConc.Ref m
  mkRef a := .lift (MonadConc.mkRef a)
  mkGuardedRef a := .lift (MonadConc.mkGuardedRef a)
  getRef r := .lift (MonadConc.getRef r)
  setRef r a := .lift (MonadConc.setRef r a)
  modifyGetRef r f := .lift (MonadConc.modifyGetRef r f)
  BaseMutex := MonadConc.BaseMutex m
  newBaseMutex := .lift MonadConc.newBaseMutex
  lock x := .lift (MonadConc.lock x)
  tryLock x := .lift (MonadConc.tryLock x)
  unlock x := .lift (MonadConc.unlock x)
  Condvar := MonadConc.Condvar m
  newCondvar := .lift MonadConc.newCondvar
  waitCondvar c x := .lift (MonadConc.waitCondvar c x)
  notifyOne c := .lift (MonadConc.notifyOne c)
  notifyAll c := .lift (MonadConc.notifyAll c)
  BaseSharedMutex := MonadConc.BaseSharedMutex m
  newBaseSharedMutex := .lift MonadConc.newBaseSharedMutex
  writeLock x := .lift (MonadConc.writeLock x)
  tryWriteLock x := .lift (MonadConc.tryWriteLock x)
  unlockWrite x := .lift (MonadConc.unlockWrite x)
  readLock x := .lift (MonadConc.readLock x)
  tryReadLock x := .lift (MonadConc.tryReadLock x)
  unlockRead x := .lift (MonadConc.unlockRead x)
  BaseRecursiveMutex := MonadConc.BaseRecursiveMutex m
  newBaseRecursiveMutex := .lift MonadConc.newBaseRecursiveMutex
  lockRecursive x := .lift (MonadConc.lockRecursive x)
  tryLockRecursive x := .lift (MonadConc.tryLockRecursive x)
  unlockRecursive x := .lift (MonadConc.unlockRecursive x)
  Task := MonadConc.Task m
  functorTask := MonadConc.functorTask
  pureTask a := MonadConc.pureTask a
  asTask x prio := .lift (x.asTask prio)
  mapTask f t prio := .lift (bindTask t (fun a => (f a).start) prio)
  bindTask t f prio := .lift (bindTask t (fun a => ((f a).andThen fun
    | .ok t => await t
    | .error e => .ofExcept (.error e)).start) prio)
  wait t := waitTask t
  waitAny ts _ := waitAnyTask ts
  cancel t := .lift (MonadConc.cancel t)
  checkCanceled := .lift MonadConc.checkCanceled
  hasFinished t := .lift (MonadConc.hasFinished t)
  getTaskState t := .lift (MonadConc.getTaskState t)
  Promise := MonadConc.Promise m
  newPromise := .lift MonadConc.newPromise
  resolvePromise p a := .lift (MonadConc.resolvePromise p a)
  promiseResult? p := MonadConc.promiseResult? p
  promiseResult! p := MonadConc.promiseResult! p
  sleep ms := ⟨do return .ofTask (Except.ok <$> (← MonadConc.sleepTask ms))⟩
  sleepTask ms := .lift (MonadConc.sleepTask ms)
  monoNanosNow := .lift MonadConc.monoNanosNow
  rand lo hi := .lift (MonadConc.rand lo hi)
  println s := .lift (MonadConc.println s)

/-! ## Loops

The general instances nest one bind per iteration. Here the rest of a loop that has to wait is a
single promise, so a server can loop forever. -/

private partial def loopTask {σ α β : Type} (next : σ → Option (α × σ))
    (f : α → β → Async m (ForInStep β)) (p : Promise m (Except IO.Error β)) (s : σ)
    (r : Except IO.Error (ForInStep β)) : m Unit := do
  match r with
  | .error e => p.resolve (.error e)
  | .ok (.done b) => p.resolve (.ok b)
  | .ok (.yield b) => match next s with
    | none => p.resolve (.ok b)
    | some (a, s) => match ← (f a b).raw with
      | .pure r => loopTask next f p s r
      | .ofTask t => chainTask t (loopTask next f p s)

private partial def loop {σ α β : Type} (next : σ → Option (α × σ))
    (f : α → β → Async m (ForInStep β)) (s : σ) (b : β) : m (MaybeTask m (Except IO.Error β)) := do
  match next s with
  | none => return .pure (.ok b)
  | some (a, s) => match ← (f a b).raw with
    | .pure (.error e) => return .pure (.error e)
    | .pure (.ok (.done b)) => return .pure (.ok b)
    | .pure (.ok (.yield b)) => loop next f s b
    | .ofTask t =>
      let p : Promise m (Except IO.Error β) ← Promise.new
      chainTask t (loopTask next f p s)
      return .ofTask p.result!

instance : ForIn (Async m) Lean.Loop Unit where
  forIn _ init f := ⟨loop (fun _ => some ((), ())) f () init⟩
instance : ForIn (Async m) (List α) α where
  forIn xs init f := ⟨loop (fun | [] => none | a :: as => some (a, as)) f xs init⟩
instance : ForIn (Async m) (Array α) α where
  forIn xs init f := ⟨loop (fun i => xs[i]?.map (·, i + 1)) f 0 init⟩
instance : ForIn (Async m) Std.Legacy.Range Nat where
  forIn r init f := ⟨loop (fun i => if i < r.stop then some (i, i + r.step) else none) f r.start init⟩

end Async

/-! ## Programs with an environment -/

instance [MonadConc m] : MonadConc (ReaderT ρ m) where
  Ref := MonadConc.Ref m
  mkRef a := fun _ => MonadConc.mkRef a
  mkGuardedRef a := fun _ => MonadConc.mkGuardedRef a
  getRef r := fun _ => MonadConc.getRef r
  setRef r a := fun _ => MonadConc.setRef r a
  modifyGetRef r f := fun _ => MonadConc.modifyGetRef r f
  BaseMutex := MonadConc.BaseMutex m
  newBaseMutex := fun _ => MonadConc.newBaseMutex
  lock x := fun _ => MonadConc.lock x
  tryLock x := fun _ => MonadConc.tryLock x
  unlock x := fun _ => MonadConc.unlock x
  Condvar := MonadConc.Condvar m
  newCondvar := fun _ => MonadConc.newCondvar
  waitCondvar c x := fun _ => MonadConc.waitCondvar c x
  notifyOne c := fun _ => MonadConc.notifyOne c
  notifyAll c := fun _ => MonadConc.notifyAll c
  BaseSharedMutex := MonadConc.BaseSharedMutex m
  newBaseSharedMutex := fun _ => MonadConc.newBaseSharedMutex
  writeLock x := fun _ => MonadConc.writeLock x
  tryWriteLock x := fun _ => MonadConc.tryWriteLock x
  unlockWrite x := fun _ => MonadConc.unlockWrite x
  readLock x := fun _ => MonadConc.readLock x
  tryReadLock x := fun _ => MonadConc.tryReadLock x
  unlockRead x := fun _ => MonadConc.unlockRead x
  BaseRecursiveMutex := MonadConc.BaseRecursiveMutex m
  newBaseRecursiveMutex := fun _ => MonadConc.newBaseRecursiveMutex
  lockRecursive x := fun _ => MonadConc.lockRecursive x
  tryLockRecursive x := fun _ => MonadConc.tryLockRecursive x
  unlockRecursive x := fun _ => MonadConc.unlockRecursive x
  Task := MonadConc.Task m
  functorTask := MonadConc.functorTask
  pureTask a := MonadConc.pureTask a
  asTask x prio := fun env => MonadConc.asTask (x env) prio
  mapTask f t prio := fun env => MonadConc.mapTask (f · env) t prio
  bindTask t f prio := fun env => MonadConc.bindTask t (f · env) prio
  wait t := fun _ => MonadConc.wait t
  waitAny ts h := fun _ => MonadConc.waitAny ts h
  cancel t := fun _ => MonadConc.cancel t
  checkCanceled := fun _ => MonadConc.checkCanceled
  hasFinished t := fun _ => MonadConc.hasFinished t
  getTaskState t := fun _ => MonadConc.getTaskState t
  Promise := MonadConc.Promise m
  newPromise := fun _ => MonadConc.newPromise
  resolvePromise p a := fun _ => MonadConc.resolvePromise p a
  promiseResult? p := MonadConc.promiseResult? p
  promiseResult! p := MonadConc.promiseResult! p
  sleep ms := fun _ => MonadConc.sleep ms
  sleepTask ms := fun _ => MonadConc.sleepTask ms
  monoNanosNow := fun _ => MonadConc.monoNanosNow
  rand lo hi := fun _ => MonadConc.rand lo hi
  println s := fun _ => MonadConc.println s

end Conc
