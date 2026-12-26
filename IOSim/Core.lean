import IOSim.Classes
import IOSim.Process

/-!
# The `IOSim` monad

`IOSim σ α` is a program as a tree of effects, which the scheduler in `IOSim.Run` interprets as
a pure function. As with `ST`, `σ` stops references, tasks, ... from leaving their simulation.

`IOSim.Internal` is public only because the scheduler lives in another file. Using it directly
can forge references, which breaks memory safety; the rest of the API cannot.
-/

namespace IOSim
namespace Internal

inductive ActResult (α : Type) where
  /-- `written` cells may unblock other threads. If the action is not `visible`, meaning no other
  thread can tell when it ran, the thread continues without a scheduling decision. -/
  | done (heap : Heap) (a : α) (written : List Nat := []) (visible : Bool := true)
    (read : List Nat := [])
  /-- Try again once one of the cells is written. -/
  | block (on : List Nat) (lendsWorker : Bool := false)
  /-- The program did something Lean leaves undefined. -/
  | misuse (msg : String)

def ActResult.map (f : α → β) : ActResult α → ActResult β
  | .done h a w v r => .done h (f a) w v r
  | .block on l => .block on l
  | .misuse s => .misuse s

/-- What an atomic action is, for the trace. -/
structure Op where
  name : String
  cell : Option Nat := none
  /-- Whether the cell is only read. The result of the action tells about other cells. -/
  readOnly : Bool := false
  deriving Repr, BEq

instance : ToString Op where
  toString o := match o.cell with
    | some c => s!"{o.name} #{c}"
    | none => o.name

/-- The thread performing an action, and the cell that will hold its result. -/
structure Self where
  thread : Nat
  cell : Nat

inductive Prog where
  | finish (result : Any)
  | throw (e : IO.Error)
  | pushHandler (handler : IO.Error → Prog) (body : Unit → Prog)
  | popHandler (k : Unit → Prog)
  | atomic (op : Op) (act : Self → Heap → ActResult Prog)
  /-- Start a thread; `k` receives the cell for its result. -/
  | spawn (prio : Task.Priority) (child : Prog) (k : Nat → Prog)
  /-- Wait for a task without occupying a worker, then be queued for one again. -/
  | after (cell : Nat) (k : Any → Prog)
  | sleep (ms : Nat) (k : Unit → Prog)
  | now (k : Nat → Prog)
  | rand (lo hi : Nat) (k : Nat → Prog)
  /-- Print to the standard output or error. `k` is told whether what has been printed so far should be
  written to a pipe now. -/
  | print (error : Bool) (s : String) (k : Bool → Prog)
  /-- The state of the task with this cell. -/
  | taskState (cell : Nat) (k : IO.TaskState → Prog)
  /-- End the process. -/
  | exit (code : UInt8)
  /-- An action on the simulated network, disk, or system. -/
  | world (name : String) (act : World → Prog × World)
  /-- Start the main thread of a process that `act` has created. -/
  | startProcess (act : World → Except IO.Error Nat × World) (main : Prog)
      (k : Except IO.Error Nat → Prog)
  /-- The same with a program from the configuration, if there is one with this name. -/
  | startProgram (name : String) (args : List String)
      (act : World → (Nat × Option Nat × Option Nat × Option Nat) × World)
      (k : Option (Nat × Option Nat × Option Nat × Option Nat) → Prog)
  /-- Perform `act`, then end every thread of the processes it returns. -/
  | stopProcesses (name : String) (act : World → List Nat × World) (k : Prog)

instance : Inhabited Prog := ⟨.throw (.userError "default")⟩

end Internal
open Internal

structure Ref (σ α : Type) where
  private mk ::
  private id : Nat

structure BaseMutex (σ : Type) where
  private mk ::
  private id : Nat

structure Condvar (σ : Type) where
  private mk ::
  private id : Nat

structure BaseSharedMutex (σ : Type) where
  private mk ::
  private id : Nat

structure BaseRecursiveMutex (σ : Type) where
  private mk ::
  private id : Nat

structure Promise (σ α : Type) where
  private mk ::
  private id : Nat

/-- A finished task, or a cell with a view of what it will contain. -/
inductive Task (σ α : Type) where
  | private pure (a : α)
  | private cell (id : Nat) (view : Any → Option α)

instance : Functor (Task σ) where
  map f
    | .pure a => .pure (f a)
    | .cell id view => .cell id fun x => (view x).map f

end IOSim

open IOSim.Internal in
/-- A simulated program. -/
structure IOSim (σ α : Type) : Type where
  private mk ::
  private run : (α → Prog) → Prog

namespace IOSim
open Internal

/-- The program as run by the main thread. -/
def Internal.mainProg (x : ∀ σ, IOSim σ α) : Prog := (x Unit).run fun a => .finish (.mk a)

instance : Monad (IOSim σ) where
  pure a := ⟨fun k => k a⟩
  bind x f := ⟨fun k => x.run fun a => (f a).run k⟩

instance : LawfulMonad (IOSim σ) := LawfulMonad.mk' _
  (id_map := fun _ => rfl) (pure_bind := fun _ _ => rfl) (bind_assoc := fun _ _ _ => rfl)

private def capture (x : IOSim σ α) (k : Except IO.Error α → Prog) : Prog :=
  .pushHandler (fun e => k (.error e)) fun _ => x.run fun a => .popHandler fun _ => k (.ok a)

instance : MonadExceptOf IO.Error (IOSim σ) where
  throw e := ⟨fun _ => .throw e⟩
  tryCatch x f := ⟨fun k => capture x fun
    | .ok a => k a
    | .error e => (f e).run k⟩

instance : Inhabited (IOSim σ α) := ⟨throw (.userError "default")⟩

instance : MonadFinally (IOSim σ) where
  tryFinally' x f := do
    let a ← tryCatch x fun e => do let _ ← f none; throw e
    return (a, ← f (some a))

private def atomic (name : String) (cell : Option Nat) (act : Self → Heap → ActResult α)
    (readOnly := false) : IOSim σ α :=
  ⟨fun k => .atomic { name, cell, readOnly } fun self h => (act self h).map k⟩

/-- Allocation is invisible: no other thread knows the cell yet. -/
private def alloc (name : String) (c : Cell) (wrap : Nat → α) : IOSim σ α :=
  atomic name none fun _ h => .done (h.push c) (wrap h.size) (visible := false)

private def invalid : ActResult α := .misuse "internal error: ill-typed cell"

/-! ## References -/

private def modifyGetRef (name : String) (r : Ref σ α) (f : α → β × Option α)
    (readOnly := false) : IOSim σ β :=
  atomic (readOnly := readOnly) name r.id fun _ h => match h[r.id]? with
    | some (.ref v quiet) => match v.get α with
      | some a => match f a with
        | (b, some a) => .done (h.setIfInBounds r.id (.ref (.mk a) quiet)) b (visible := !quiet)
        | (b, none) => .done h b (visible := !quiet)
      | none => invalid
    | _ => invalid

/-! ## Locks -/

private def lockOp (try_ : Bool) (x : BaseMutex σ) : IOSim σ Bool :=
  atomic (if try_ then "tryLock" else "lock") x.id fun self h => match h[x.id]? with
    | some (.mutex none) =>
      .done (h.setIfInBounds x.id (.mutex self.thread)) true [x.id]
    | some (.mutex (some owner)) =>
      if owner == self.thread then .misuse s!"locking mutex #{x.id}, already held by this thread"
      else if try_ then .done h false
      else .block [x.id]
    | _ => invalid

private def writeLockOp (try_ : Bool) (x : BaseSharedMutex σ) : IOSim σ Bool :=
  atomic (if try_ then "tryWrite" else "write lock") x.id fun self h => match h[x.id]? with
    | some (.shared none []) => .done (h.setIfInBounds x.id (.shared self.thread [])) true [x.id]
    | some (.shared writer readers) =>
      if writer == some self.thread || readers.contains self.thread then
        .misuse s!"locking shared mutex #{x.id}, already held by this thread"
      else if try_ then .done h false
      else .block [x.id]
    | _ => invalid

private def readLockOp (try_ : Bool) (x : BaseSharedMutex σ) : IOSim σ Bool :=
  atomic (if try_ then "tryRead" else "read lock") x.id fun self h => match h[x.id]? with
    | some (.shared writer readers) =>
      if writer == some self.thread || readers.contains self.thread then
        .misuse s!"locking shared mutex #{x.id}, already held by this thread"
      else if writer.isNone then
        .done (h.setIfInBounds x.id (.shared none (self.thread :: readers))) true
      else if try_ then .done h false
      else .block [x.id]
    | _ => invalid

private def unlockShared (write : Bool) (x : BaseSharedMutex σ) : IOSim σ Unit :=
  atomic (if write then "unlockWrite" else "unlockRead") x.id fun self h => match h[x.id]? with
    | some (.shared writer readers) =>
      if write && writer == some self.thread then
        .done (h.setIfInBounds x.id (.shared none [])) () [x.id]
      else if !write && readers.contains self.thread then
        .done (h.setIfInBounds x.id (.shared none (readers.erase self.thread))) () [x.id]
      else .misuse s!"unlocking shared mutex #{x.id}, not held by this thread"
    | _ => invalid

private def lockRecursiveOp (try_ : Bool) (x : BaseRecursiveMutex σ) : IOSim σ Bool :=
  atomic (if try_ then "tryLock recursive" else "lock recursive") x.id fun self h =>
    match h[x.id]? with
    | some (.recursive none) =>
      .done (h.setIfInBounds x.id (.recursive (some (self.thread, 1)))) true [x.id]
    | some (.recursive (some (owner, n))) =>
      if owner == self.thread then
        .done (h.setIfInBounds x.id (.recursive (some (owner, n + 1)))) true (visible := false)
      else if try_ then .done h false
      else .block [x.id]
    | _ => invalid

private def unlockRecursive (x : BaseRecursiveMutex σ) : IOSim σ Unit :=
  atomic "unlock recursive" x.id fun self h => match h[x.id]? with
    | some (.recursive (some (owner, n))) =>
      if owner != self.thread then .misuse s!"unlocking recursive mutex #{x.id}, not held by this thread"
      else if n == 1 then .done (h.setIfInBounds x.id (.recursive none)) () [x.id]
      else .done (h.setIfInBounds x.id (.recursive (some (owner, n - 1)))) () (visible := false)
    | some (.recursive none) =>
      .misuse s!"unlocking recursive mutex #{x.id}, not held by this thread"
    | _ => invalid

private def release (x : BaseMutex σ) (what : String) (self : Self) (h : Heap)
    (k : Heap → ActResult α) : ActResult α :=
  match h[x.id]? with
  | some (.mutex owner) =>
    if owner == some self.thread then k (h.setIfInBounds x.id (.mutex none))
    else .misuse s!"{what} mutex #{x.id}, not held by this thread"
  | _ => invalid

private def waitCondvar (c : Condvar σ) (x : BaseMutex σ) : IOSim σ Unit := do
  -- Not `visible`: the next step always blocks, so scheduling happens there.
  atomic "wait on condvar" c.id fun self h => release x "waiting with" self h fun h =>
    match h[c.id]? with
    | some (.condvar ws) =>
      .done (h.setIfInBounds c.id (.condvar (ws ++ [self.thread]))) () [x.id] (visible := false)
    | _ => invalid
  atomic (readOnly := true) "woken by condvar" c.id fun self h => match h[c.id]? with
    | some (.condvar ws) =>
      if ws.contains self.thread then .block [c.id] else .done h () (visible := false)
    | _ => invalid
  let _ ← lockOp false x

private def notify (name : String) (c : Condvar σ) (keep : List Nat → List Nat) : IOSim σ Unit :=
  atomic name c.id fun _ h => match h[c.id]? with
    | some (.condvar ws) => .done (h.setIfInBounds c.id (.condvar (keep ws))) () [c.id]
    | _ => invalid

/-! ## Tasks -/

private def Task.after (t : Task σ α) (k : α → Prog) : Prog :=
  match t with
  | .pure a => k a
  | .cell id view => .after id fun x => match view x with
    | some a => k a
    | none => .throw (.userError "internal error: ill-typed task")

private def spawn (prio : Task.Priority) (child : Prog) : IOSim σ (Task σ α) :=
  ⟨fun k => .spawn prio child fun c => k (.cell c (·.get α))⟩

/-- The value of a task, if it has finished. -/
private def Task.peek (t : Task σ α) (h : Heap) : Option α :=
  match t with
  | .pure a => some a
  | .cell id view => match h[id]? with
    | some (.task (some v) _) => view v
    | _ => none

private def Task.id? : Task σ α → Option Nat
  | .pure _ => none
  | .cell id _ => some id

private def newPromise : IOSim σ (Promise σ α) := alloc "new promise" (.task none false) .mk

/-! ## For the network, disks and hosts -/

def Internal.worldOp (name : String) (act : StateM World α) : IOSim σ α :=
  ⟨fun k => .world name fun w => let (a, w) := act w; (k a, w)⟩

/-- The task whose result the network will put in this cell. -/
def Internal.netTask (cell : Nat) (wrap : α → β) : Task σ (Except IO.Error β) :=
  .cell cell fun x => (x.get (Except IO.Error α)).map (·.map wrap)

def Internal.startProcess (act : StateM World (Except IO.Error Nat)) (x : IOSim σ Unit) :
    IOSim σ (Except IO.Error Nat) :=
  ⟨.startProcess act (x.run fun a => .finish (.mk a))⟩

def Internal.startProgram (name : String) (args : List String)
    (act : StateM World (Nat × Option Nat × Option Nat × Option Nat)) :
    IOSim σ (Option (Nat × Option Nat × Option Nat × Option Nat)) :=
  ⟨.startProgram name args act⟩

/-- Block the thread, without lending its worker, until the cell is resolved. -/
def Internal.awaitCell (cell : Nat) : IOSim σ Unit :=
  atomic (readOnly := true) "wait for" cell fun _ h => match h[cell]? with
    | some (.task (some _) _) => .done h ()
    | _ => .block [cell]

/-- Write to a pipe, waiting for room. -/
partial def Internal.writePipe (i : Nat) (data : ByteArray) : IOSim σ Unit := do
  if data.isEmpty then return
  match ← worldOp s!"write to pipe {i}" (Procs.writePipe i data) with
  | .error e => throw e
  | .ok (_, none) => return
  | .ok (rest, some cell) => awaitCell cell; writePipe i rest

/-- Read from a pipe until `amount`, given what has been read and what there is, says that it is
enough, or the end. -/
partial def Internal.readPipe (i : Nat) (amount : ByteArray → ByteArray → Nat × Bool)
    (read : ByteArray := .empty) : IOSim σ ByteArray := do
  match ← worldOp s!"read from pipe {i}" (Procs.readPipe i (amount read · |>.1)) with
  | .eof => return read
  | .wait cell => awaitCell cell; readPipe i amount read
  | .data b => if (amount read b).2 then return read ++ b else readPipe i amount (read ++ b)

def Internal.flushStdio (error : Bool) : IOSim σ Unit := do
  if let some (i, data) ← worldOp "flush" (Procs.takeStdio error) then writePipe i data

/-- Print to the standard output or error. -/
def Internal.printTo (error : Bool) (s : String) : IOSim σ Unit := do
  if ← (⟨.print error s⟩ : IOSim σ Bool) then flushStdio error

def Internal.exit (code : UInt8) : IOSim σ α := ⟨fun _ => .exit code⟩

def Internal.stopProcesses (name : String) (act : StateM World (List Nat)) : IOSim σ Unit :=
  ⟨fun k => .stopProcesses name act (k ())⟩

/-! ## Instance -/

instance : MonadConc (IOSim σ) where
  Ref := Ref σ
  mkRef a := alloc "mkRef" (.ref (.mk a) false) .mk
  mkGuardedRef a := alloc "mkRef" (.ref (.mk a) true) .mk
  getRef r := modifyGetRef (readOnly := true) "get" r fun a => (a, none)
  setRef r a := modifyGetRef "set" r fun _ => ((), some a)
  modifyGetRef r f := modifyGetRef "modify" r fun a => let (b, a) := f a; (b, some a)
  BaseMutex := BaseMutex σ
  newBaseMutex := alloc "new mutex" (.mutex none) .mk
  lock x := discard (lockOp false x)
  tryLock := lockOp true
  unlock x := atomic "unlock" x.id fun self h => release x "unlocking" self h fun h =>
    .done h () [x.id]
  Condvar := Condvar σ
  newCondvar := alloc "new condvar" (.condvar []) .mk
  waitCondvar := waitCondvar
  notifyOne c := notify "notifyOne" c (·.drop 1)
  notifyAll c := notify "notifyAll" c fun _ => []
  BaseSharedMutex := BaseSharedMutex σ
  newBaseSharedMutex := alloc "new shared mutex" (.shared none []) .mk
  writeLock x := discard (writeLockOp false x)
  tryWriteLock := writeLockOp true
  unlockWrite := unlockShared true
  readLock x := discard (readLockOp false x)
  tryReadLock := readLockOp true
  unlockRead := unlockShared false
  BaseRecursiveMutex := BaseRecursiveMutex σ
  newBaseRecursiveMutex := alloc "new recursive mutex" (.recursive none) .mk
  lockRecursive x := discard (lockRecursiveOp false x)
  tryLockRecursive := lockRecursiveOp true
  unlockRecursive := unlockRecursive
  Task := Task σ
  pureTask := .pure
  asTask act prio := spawn prio (capture act fun r => .finish (.mk r))
  mapTask f t prio := spawn prio (t.after fun a => capture (f a) fun r => .finish (.mk r))
  bindTask {_ β} t f prio := spawn prio <| t.after fun a => capture (f a) fun
    | .error e => .finish (.mk (Except.error e : Except IO.Error β))
    | .ok inner => inner.after fun r => .finish (.mk r)
  wait t := atomic (readOnly := true) "wait for task" t.id? fun _ h => match t.peek h with
    | some a => .done h a
    | none => .block t.id?.toList (lendsWorker := true)
  waitAny ts _ := atomic "waitAny" none fun _ h => match ts.findSome? (·.peek h) with
    | some a => .done h a (read := ts.filterMap (·.id?))
    | none => .block (ts.filterMap (·.id?))
  cancel t := atomic "cancel task" t.id? fun _ h => match t.id?.bind fun i => h[i]?.map (i, ·) with
    -- Like the runtime, do nothing if the task has finished.
    | some (i, .task none _) => .done (h.setIfInBounds i (.task none true)) ()
    | _ => .done h ()
  checkCanceled := atomic "checkCanceled" none fun self h => match h[self.cell]? with
    | some (.task _ canceled) => .done h canceled (read := [self.cell])
    | _ => invalid
  hasFinished t := atomic (readOnly := true) "hasFinished" t.id? fun _ h => .done h (t.peek h).isSome
  getTaskState t := match t.id? with
    | none => pure .finished
    | some c => ⟨.taskState c⟩
  Promise := Promise σ
  newPromise := newPromise
  resolvePromise p a := atomic "resolve promise" p.id fun _ h => match h[p.id]? with
    | some (.task none canceled) =>
      .done (h.setIfInBounds p.id (.task (some (.mk a)) canceled)) () [p.id]
    | _ => .done h ()
  promiseResult? {α} p := .cell p.id fun x => some (x.get α)
  promiseResult! {α} p := .cell p.id (·.get α)
  sleep ms := ⟨.sleep ms.toNat⟩
  sleepTask ms := do
    let t : Task σ (Except IO.Error Unit) :=
      netTask (← worldOp s!"timer {ms}ms" (Net.precise (Net.startTimer ms.toNat))) id
    return (fun _ => ()) <$> t
  monoNanosNow := ⟨.now⟩
  rand lo hi := ⟨.rand lo hi⟩
  println s := printTo false (s.push '\n')

/-- A program that simulated processes can start, see `Config.programs`. -/
structure Program where
  private mk ::
  private run : List String → Prog

def Internal.Program.prog (p : Program) (args : List String) : Prog := p.run args

namespace Program

/-- A program with this `main` function, which gets the arguments and returns the exit code. -/
def ofMain (main : ∀ σ, List String → IOSim σ UInt32) : Program := ⟨fun args =>
  let prog : IOSim Unit Unit := do
    let code ← try main Unit args
      catch e => do printTo true s!"uncaught exception: {e}\n"; pure 1
    worldOp s!"return {code}" do Procs.modifyProc (← get).process ({ · with code })
  prog.run fun a => .finish (.mk a)⟩

/-- A program that does nothing but to give this output. -/
def ofOutput (f : List String → IO.Process.Output) : Program := ofMain fun _ args => do
  let out := f args
  printTo false out.stdout
  printTo true out.stderr
  return out.exitCode

end Program
end IOSim
