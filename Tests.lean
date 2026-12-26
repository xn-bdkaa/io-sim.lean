import IOSim
import NetTests
import HostTests
import RaftTests
import AsyncTests
import ProcessTests

/-! The simulations are checked at build time by `#guard`; `lake test` runs the programs in `IO`
(some of the results expected there need at least two workers). -/

open Conc IOSim

section Programs
variable (m : Type → Type) [MonadConc m]

/-- Two tasks increment a counter, reading and writing it separately. -/
def racyCounter : m Nat := do
  let r : Ref m Nat ← mkRef 0
  let incr : m Unit := do r.set ((← r.get) + 1)
  let a ← asTask incr
  let b ← asTask incr
  waitOk a; waitOk b
  r.get

def modifyCounter : m Nat := do
  let r : Ref m Nat ← mkRef 0
  let a ← asTask (r.modify (· + 1))
  let b ← asTask (r.modify (· + 1))
  waitOk a; waitOk b
  r.get

def mutexCounter : m Nat := do
  let x : Mutex m Nat ← Mutex.new 0
  let incr : m Unit := x.atomically do set ((← get) + 1)
  let a ← asTask incr
  let b ← asTask incr
  waitOk a; waitOk b
  x.atomically get

/-- A flag is set before the data it announces: right by default, wrong under some schedule. -/
def earlyFlag : m Unit := do
  let ready : Promise m Unit ← Promise.new
  let data : Ref m Nat ← mkRef 0
  let _ ← asTask do ready.resolve (); data.set 42
  let _ ← wait ready.result?
  if (← data.get) != 42 then throw (.userError "read before initialised")

/-- Two tasks take two locks, in the same order or not. -/
def lockOrder (sameOrder : Bool) : m Unit := do
  let a : BaseMutex m ← BaseMutex.new
  let b : BaseMutex m ← BaseMutex.new
  let both (x y : BaseMutex m) : m Unit := do x.lock; y.lock; y.unlock; x.unlock
  let s ← asTask (both a b)
  let t ← asTask (if sameOrder then both a b else both b a)
  waitOk s; waitOk t

/-- With `recheck := false`, the test of the flag and the wait are not one atomic step. -/
def signal (recheck : Bool) : m Unit := do
  let x : Mutex m Bool ← Mutex.new false
  let cv : Condvar m ← Condvar.new
  let t ← asTask do x.atomically (set true); cv.notifyAll
  if recheck then
    x.atomicallyOnce cv get (pure ())
  else
    unless ← x.atomically get do x.atomically do cv.wait x.mutex
  waitOk t

/-- A pool task blocks until a later one runs. -/
def needsTwoWorkers (viaTask : Bool) : m Unit := do
  let x : Mutex m Bool ← Mutex.new false
  let cv : Condvar m ← Condvar.new
  let p : Promise m Unit ← Promise.new
  let a ← asTask do
    if viaTask then discard (wait p.result?) else x.atomicallyOnce cv get (pure ())
  let b ← asTask do x.atomically (set true); cv.notifyAll; p.resolve ()
  waitOk a; waitOk b

/-- A worker that polls for cancellation. Returns how often it worked. -/
def cancelled : m Nat := do
  let t ← asTask do
    let mut n := 0
    while !(← checkCanceled) do
      sleep 40
      n := n + 1
    return n
  sleep 100
  cancel t
  waitOk t

/-- Cancellation passes to a task depending on the cancelled one. -/
def cancelledDependent : m Bool := do
  let t ← asTask (sleep 50)
  let u ← mapTask (fun _ => checkCanceled) t
  cancel t
  waitOk u

def tasks : m (Nat × Nat × Option String) := do
  let a ← asTask (do sleep 20; pure 1 : m Nat)
  let b ← mapTask (fun r => do return (← MonadExcept.ofExcept r) + 1) a
  let c ← bindTask b fun r => do asTask (do sleep 20; return (← MonadExcept.ofExcept r) + 1)
  let bad ← asTask (throw (.userError "bad") : m Nat)
  let slow ← asTask (do sleep 60; pure 10 : m Nat)
  let fast ← asTask (do sleep 10; pure 20 : m Nat)
  let first ← MonadExcept.ofExcept (← waitAny [slow, fast])
  return (← waitOk c, first, match ← wait bad with | .error e => some (toString e) | .ok _ => none)

/-- At most two of five tasks are inside at once. Returns the peak. -/
def semaphore : m Nat := do
  let s : Semaphore m ← Semaphore.new 2
  let inside : Mutex m (Nat × Nat) ← Mutex.new (0, 0)
  let ts ← (List.range 5).mapM fun _ => asTask do
    let _ ← wait (← s.acquire).result?
    inside.atomically (modify fun (n, peak) => (n + 1, max peak (n + 1)))
    sleep 10
    inside.atomically (modify fun (n, peak) => (n - 1, peak))
    s.release
  ts.forM waitOk
  return (← inside.atomically get).2

def token : m (List Bool) := do
  let t : CancellationToken m ← CancellationToken.new
  let before ← t.isCancelled
  let w ← asTask do let _ ← wait (← t.wait)
  t.cancel
  waitOk w
  return [before, ← t.isCancelled]

variable [MonadChannel m]

/-- Send `0, ..., n - 1`, close, and collect everything on the other side. -/
def pipe (capacity : Option Nat) (n : Nat) : m (List Nat) := do
  let c : CloseableChannel m Nat ← CloseableChannel.new capacity
  let producer ← asTask do
    for i in [0:n] do c.sync.send i
    c.close
  let mut out := []
  let mut go := true
  while go do
    match ← c.sync.recv with
    | some i => out := i :: out
    | none => go := false
  waitOk producer
  return out.reverse

/-- Closing a channel fails the pending send, drains the buffer, and rejects later sends. -/
def closing : m (Bool × Option Nat × Option Nat × Bool × Bool) := do
  let c : CloseableChannel m Nat ← CloseableChannel.new (some 1)
  let ok (r : Except Std.CloseableChannel.Error Unit) : Bool := r matches .ok _
  let _ ← c.send 1
  let blocked ← c.send 2
  c.close
  return (ok (← wait blocked), ← c.sync.recv, ← c.sync.recv, ← c.trySend 3,
    ← try c.close; pure true catch _ => pure false)

end Programs

/-! ## One schedule -/

def yields [BEq α] (a : α) (r : SimResult α) : Bool := r.value? == some a
def ends (s : String) [ToString α] (r : SimResult α) : Bool := toString r.outcome == s
instance : ToString Unit := ⟨fun _ => "()"⟩

#guard yields (3, 20, some "bad") (runSim fun _ => tasks _)
#guard yields 3 (runSim fun _ => cancelled _)
#guard yields true (runSim fun _ => cancelledDependent _)
#guard yields 2 (runSim fun _ => semaphore _)
#guard yields [false, true] (runSim fun _ => token _)
#guard [none, some 0, some 1, some 3].all fun cap =>
  yields (List.range 10) (runSim fun _ => pipe _ cap 10)
#guard yields (false, some 1, none, false, false) (runSim fun _ => closing _)

-- A day passes at once.
#guard (runSim fun σ => (sleep 86400000 : IOSim σ Unit)).time == 86400 * 10^9
-- `rand` depends on the seed only.
#guard let roll seed := (runSim (config := { seed }) fun σ => (rand 0 1000000 : IOSim σ Nat)).value?
  roll 1 == roll 1 && roll 1 != roll 2

#guard ends "error: boom" (runSim fun σ => (throw (.userError "boom") : IOSim σ Unit))
#guard ends "out of steps" (runSim (config := { maxSteps := 1000 }) fun σ =>
  (do repeat discard checkCanceled : IOSim σ Unit))
-- Never resolving a promise is reported, not hung on.
#guard ends "deadlock, stuck: main" (runSim fun σ => (do
  let p : Promise (IOSim σ) Unit ← Promise.new
  discard (wait p.result?) : IOSim σ Unit))

-- What Lean leaves undefined is reported as well.
#guard ends "misuse by main: locking mutex #1, already held by this thread" <| runSim fun σ => (do
  let x : BaseMutex (IOSim σ) ← BaseMutex.new
  x.lock; x.lock : IOSim σ Unit)
#guard ends "misuse by main: unlocking mutex #1, not held by this thread" <| runSim fun σ => (do
  let x : BaseMutex (IOSim σ) ← BaseMutex.new
  x.unlock : IOSim σ Unit)
#guard ends "misuse by main: waiting with mutex #1, not held by this thread" <| runSim fun σ => (do
  let x : BaseMutex (IOSim σ) ← BaseMutex.new
  let c : Condvar (IOSim σ) ← Condvar.new
  c.wait x : IOSim σ Unit)

/-! ## The runtime

`IO.wait` lends its worker, a condition variable does not. With `LEAN_NUM_THREADS=1` the compiled
programs behave the same. -/

#guard yields () (runSim (config := { workers := some 1 }) fun _ => needsTwoWorkers _ true)
#guard ends "deadlock, stuck: main, task 1, task 2"
  (runSim (config := { workers := some 1 }) fun _ => needsTwoWorkers _ false)
#guard yields () (runSim (config := { workers := some 2 }) fun _ => needsTwoWorkers _ false)

-- Other results that depend on the number of workers, again as in reality.
#guard yields (3, 10, some "bad") (runSim (config := { workers := some 1 }) fun _ => tasks _)
#guard yields 1 (runSim (config := { workers := some 1 }) fun _ => semaphore _)

/-- The main thread returns while a task is asleep. -/
def abandon (m : Type → Type) [MonadConc m] : m Unit := do
  let _ ← asTask do sleep 700; println "task finished"

#guard let r := runSim fun _ => abandon _
  yields () r && r.stdout == [] && r.unfinished == [1]
#guard let r := runSim (config := { awaitTasks := true }) fun _ => abandon _
  yields () r && r.stdout == ["task finished"] && r.unfinished == [] && r.time == 700 * 10^6

-- One worker runs waiting tasks by priority, then by age.
#guard (runSim (config := { workers := some 1, awaitTasks := true }) fun σ => (do
    for (name, prio) in [("a", 0), ("b", 0), ("c", 5), ("d", Task.Priority.dedicated)] do
      let _ ← asTask (prio := prio) do
        if name == "a" then sleep 10
        println name : IOSim σ Unit)).stdout == ["d", "a", "c", "b"]

/-! ## Many schedules -/

#guard explore (fun _ => modifyCounter _) (yields 2) |>.isPassed
#guard explore (fun _ => mutexCounter _) (yields 2) |>.isPassed
#guard (explore (fun _ => racyCounter _) (yields 2)).counterexample?.any (yields 1)
#guard (fuzz (fun _ => racyCounter _) (yields 2)).counterexample?.any (yields 1)

#guard explore (fun _ => lockOrder _ true) (yields ()) |>.isPassed
#guard (explore (fun _ => lockOrder _ false) (yields ())).counterexample?.any
  (ends "deadlock, stuck: main, task 1, task 2")

#guard explore (fun _ => signal _ true) (yields ()) |>.isPassed
#guard (explore (fun _ => signal _ false) (yields ())).counterexample?.any
  (ends "deadlock, stuck: main")

#guard [none, some 0, some 1].all fun cap =>
  explore (fun _ => pipe _ cap 2) (yields [0, 1]) (maxDeviations := 2) |>.isPassed
#guard [none, some 0, some 1, some 2].all fun cap =>
  fuzz (fun _ => pipe _ cap 5) (yields (List.range 5)) (runs := 200) |>.isPassed
#guard fuzz (fun _ => semaphore _) (·.value?.any (· ≤ 2)) (runs := 200) |>.isPassed

-- The default schedule misses this bug. The counterexample can be replayed.
#guard yields () (runSim fun _ => earlyFlag _)
#guard match (explore (fun _ => earlyFlag _) (yields ())).counterexample? with
  | some r =>
    let again := runSim (fun _ => earlyFlag _) (schedule := r.schedule)
    r.schedule.length == 1 && ends "error: read before initialised" again && again.trace == r.trace
  | none => false

/-- Two tasks of two steps each; returns the order in which the steps happened. -/
def interleave (m : Type → Type) [MonadConc m] : m (List Nat) := do
  let log : Ref m (List Nat) ← mkRef []
  let step (n : Nat) : m Unit := log.modify (· ++ [n])
  let a ← asTask do step 1; step 2
  let b ← asTask do step 3; step 4
  waitOk a; waitOk b
  log.get

def interleavings : List (List Nat) :=
  [[1,2,3,4], [1,3,2,4], [1,3,4,2], [3,1,2,4], [3,1,4,2], [3,4,1,2]]

-- Exhaustive exploration reaches every interleaving, and nothing else.
#guard interleavings.all fun order =>
  !(explore (fun _ => interleave _) (!yields order ·) (maxDeviations := 100)).isPassed
#guard match explore (fun _ => interleave _) (·.value?.any interleavings.contains)
    (maxDeviations := 100) with
  | .passed _ .exhaustive => true
  | _ => false

/-! ## The same programs in `IO` -/

def expect [BEq α] [ToString α] (name : String) (x : IO α) (want : α) : IO Bool := do
  let got ← x
  IO.println s!"{if got == want then "ok  " else "FAIL"} {name}: {got}"
  return got == want

def main (args : List String) : IO UInt32 := do
  if args.head? == some "child" then return ← ProcessTests.child IO (args.drop 1)
  if let ["writeThenRead", n] := args then
    IO.println (← ProcessTests.writeThenRead IO (← IO.appPath).toString n.toNat!)
    return 0
  if args == ["condvar"] then needsTwoWorkers IO false; return 0
  if args == ["wait"] then needsTwoWorkers IO true; return 0
  let results := [
    ← expect "modifyCounter" (modifyCounter IO) 2,
    ← expect "mutexCounter" (mutexCounter IO) 2,
    ← expect "lockOrder" (lockOrder IO true) (),
    ← expect "signal" (signal IO true) (),
    ← expect "cancelled" (cancelled IO) 3,
    ← expect "cancelledDependent" (cancelledDependent IO) true,
    ← expect "tasks" (tasks IO) (3, 20, some "bad"),
    ← expect "semaphore" (semaphore IO) 2,
    ← expect "token" (token IO) [false, true],
    ← expect "pipe none" (pipe IO none 10) (List.range 10),
    ← expect "pipe 0" (pipe IO (some 0) 10) (List.range 10),
    ← expect "pipe 3" (pipe IO (some 3) 10) (List.range 10),
    ← expect "closing" (closing IO) (false, some 1, none, false, false)]
  let net ← NetTests.main
  let files ← HostTests.main
  let raft ← RaftTests.main
  let async ← AsyncTests.main
  let processes ← ProcessTests.main
  -- `udpSum` and Raft leave servers behind, which would keep the process alive.
  IO.Process.exit (if net && files && raft && async && processes && results.all id then 0 else 1)
