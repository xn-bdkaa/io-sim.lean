import IOSim.Core

/-!
# The scheduler

`State.step` performs one effect or one scheduling decision and is a pure, total function. States
are immutable values, so `IOSim.Explore` can branch from any of them.

By default the thread at the front of the run queue runs next (round robin). A `Schedule` lists
the decisions that deviate from this, which makes every execution replayable. Time advances only
when no thread can run.

Like Lean's runtime, tasks run on a pool of workers unless their priority is `dedicated`. A task
blocked in `wait` lends its worker to others; one that sleeps, or is blocked on a mutex, a condition
variable or `waitAny`, does not.
-/

namespace IOSim
open Internal

/-- At decision `n` (counting points with several runnable threads), run the thread at queue
position `i`, for each `(n, i)`. -/
abbrev Schedule := List (Nat × Nat)

structure Config where
  /-- Size of the worker pool of each process, `LEAN_NUM_THREADS` in reality; `none` is unlimited. -/
  workers : Option Nat := none
  /-- Seed for `rand` and for the network. -/
  seed : Nat := 0
  network : Network := {}
  /-- What `getAddrInfo` knows. -/
  dns : List (String × Array Std.Net.IPAddr) := [("localhost", #[.v4 (.ofParts 127 0 0 1)])]
  /-- The lines of the standard input. -/
  stdin : List String := []
  /-- The environment variables. -/
  env : List (String × String) := []
  machine : Machine := {}
  /-- The programs that can be run as child processes, by the name of the command. -/
  programs : List (String × Program) := []
  /-- The wall clock at the start, in milliseconds since 1970. -/
  startTime : Nat := 1767225600000
  /-- A Lean process does not exit before all its tasks have finished. If `true`, simulate this:
  keep running after the main thread has returned. This is about the main process; others always wait
  for their tasks. -/
  awaitTasks : Bool := false
  maxSteps : Nat := 1000000

inductive EventKind where
  | op (op : Op)
  | blocked (op : Op)
  /-- Something was printed to the console. -/
  | print (error : Bool) (text : String)
  | spawn (thread : Nat)
  | sleep (ms : Nat)
  | wake
  | throw (e : String)
  | finish
  /-- Something happened on the network. -/
  | network (msg : String)
  deriving Repr, BEq

structure Event where
  /-- Simulated time in nanoseconds. -/
  time : Nat
  /-- Thread 0 is the main thread; `none` is the network. -/
  thread : Option Nat
  kind : EventKind
  deriving Repr, BEq

private def threadName (t : Nat) : String := if t == 0 then "main" else s!"task {t}"
private def showTime (ns : Nat) : String := s!"[{ns / 1000000}ms]"

instance : ToString EventKind where
  toString
    | .op o => toString o
    | .blocked o => s!"blocked: {o}"
    | .print error text =>
      let e := if error then "e" else ""
      if text.endsWith "\n" then s!"{e}println {(text.dropEnd 1).toString.quote}"
      else s!"{e}print {text.quote}"
    | .spawn t => s!"start {threadName t}"
    | .sleep ms => s!"sleep {ms}ms"
    | .wake => "wake"
    | .throw e => s!"throw {e}"
    | .finish => "finish"
    | .network msg => msg

instance : ToString Event where
  toString e := s!"{showTime e.time} {e.thread.elim "network" threadName}: {e.kind}"

inductive Outcome (α : Type) where
  | ok (a : α)
  /-- The main thread ended with an exception. -/
  | error (e : IO.Error)
  /-- `Process.exit` was called, not on a `Host`. -/
  | exited (code : UInt8)
  /-- No thread can ever run again; lists those that have not finished. -/
  | deadlock (threads : List Nat)
  /-- The program did something that is undefined behaviour in reality. -/
  | misuse (thread : Nat) (msg : String)
  /-- `Config.maxSteps` was reached. -/
  | outOfSteps

instance [ToString α] : ToString (Outcome α) where
  toString
    | .ok a => s!"ok {a}"
    | .error e => s!"error: {e}"
    | .exited code => s!"exited with code {code}"
    | .deadlock ts => s!"deadlock, stuck: {", ".intercalate (ts.map threadName)}"
    | .misuse t msg => s!"misuse by {threadName t}: {msg}"
    | .outOfSteps => "out of steps"

structure SimResult (α : Type) where
  outcome : Outcome α
  trace : List Event
  /-- Simulated time at the end, in nanoseconds. -/
  time : Nat
  /-- Pass this to `runSim` to reproduce the execution. -/
  schedule : Schedule
  /-- Threads that had not finished when the simulation ended. -/
  unfinished : List Nat
  /-- The seed it ran with, `Config.seed`. -/
  seed : Nat

instance : Inhabited (SimResult α) := ⟨⟨.outOfSteps, [], 0, [], [], 0⟩⟩

def SimResult.value? (r : SimResult α) : Option α :=
  match r.outcome with
  | .ok a => some a
  | _ => none

private def SimResult.lines (r : SimResult α) (error : Bool) : List String :=
  let text := String.join <| r.trace.filterMap fun e => match e.kind with
    | .print e text => if e == error then some text else none
    | _ => none
  match (text.splitOn "\n").reverse with
  | "" :: lines => lines.reverse
  | lines => lines.reverse

/-- The lines printed to the console, by all processes. -/
def SimResult.stdout (r : SimResult α) : List String := r.lines false

/-- The lines printed to the console as standard error. -/
def SimResult.stderr (r : SimResult α) : List String := r.lines true

def SimResult.pretty [ToString α] (r : SimResult α) : String :=
  "\n".intercalate (r.trace.map toString ++ [s!"{showTime r.time} => {r.outcome}"])

namespace Internal

inductive Status where
  | runnable
  | blocked (on : List Nat) (lendsWorker : Bool)
  | sleeping
  /-- Waiting for a task without having a worker. -/
  | after (cell : Nat)
  /-- Waiting for a worker. -/
  | queued
  | finished
  deriving BEq

structure Thread where
  code : Prog
  /-- Where the result goes. -/
  cell : Nat
  prio : Task.Priority
  process : Nat := 0
  handlers : List (IO.Error → Prog) := []
  status : Status := .runnable

/-- Invariant: a thread is `runnable` iff it is `current` or in `runq`, and never both. -/
structure State where
  config : Config
  heap : Heap := #[.task none false]
  threads : Array Thread
  current : Option Nat := none
  runq : List Nat := [0]
  /-- Threads waiting for a worker, oldest first. -/
  pool : List Nat := []
  time : Nat := 0
  /-- Wake-up times and threads, sorted by time. -/
  timers : List (Nat × Nat) := []
  gen : StdGen
  net : Net
  disks : Array Disk := #[{}]
  procs : Array Proc
  pipes : Array Pipe := #[]
  env : Environment
  /-- Threads that are blocked, or wait for a task, longest first. -/
  waiting : Array Nat := #[]
  mainResult : Option Any := none
  /-- Latest first, as is `deviations`. -/
  trace : List Event := []
  /-- What has been used, if someone wants to know. -/
  accesses : Option (List Access) := none
  decisions : Nat := 0
  deviations : Schedule := []

inductive Step where
  | more (s : State)
  | halt (o : Outcome Any) (s : State)
  /-- Several threads are runnable: continue with `State.pick`. -/
  | choose (s : State)

namespace State

def init (x : ∀ σ, IOSim σ α) (config : Config) : State :=
  let (gen, netGen) := RandomGen.split (mkStdGen config.seed)
  { config, gen, net := { config := config.network, gen := netGen }
    env := {
      startTime := config.startTime, stdin := config.stdin, dns := config.dns, machine := config.machine }
    procs := #[{ env := config.env }]
    threads := #[{ code := mainProg x, cell := 0, prio := .dedicated }] }

def log (s : State) (thread : Nat) (kind : EventKind) : State :=
  { s with trace := { time := s.time, thread := some thread, kind } :: s.trace }

def modify (s : State) (t : Nat) (f : Thread → Thread) : State :=
  { s with threads := s.threads.modify t f }

def touch (s : State) (resource : Resource) (write : Bool) : State := match s.accesses with
  | none => s
  | some l => { s with accesses := some ({ resource, write } :: l) }

def touchCells (s : State) (cells : List Nat) (write : Bool) : State :=
  cells.foldl (fun s c => s.touch (.cell c) write) s

def goto (s : State) (t : Nat) (code : Prog) : State := s.modify t ({ · with code })

def unfinished (s : State) : List Nat :=
  (List.range s.threads.size).filter fun t => s.threads[t]?.any (·.status != .finished)

def result (α : Type) (s : State) (o : Outcome Any) : SimResult α where
  outcome := match o with
    | .ok a => match a.get α with
      | some a => .ok a
      | none => .outOfSteps
    | .error e => .error e
    | .exited code => .exited code
    | .deadlock ts => .deadlock ts
    | .misuse t msg => .misuse t msg
    | .outOfSteps => .outOfSteps
  trace := s.trace.reverse
  time := s.time
  schedule := s.deviations.reverse
  unfinished := s.unfinished
  seed := s.config.seed

/-- Make a thread that is not runnable so, bypassing the pool. -/
def wake (s : State) (t : Nat) : State :=
  { s.modify t ({ · with status := .runnable }) with runq := s.runq ++ [t] }

/-- Start a thread, or queue it for a worker if it needs one. -/
def start (s : State) (t : Nat) : State :=
  if s.config.workers.isSome && s.threads[t]?.any (·.prio ≤ Task.Priority.max) then
    { s.modify t ({ · with status := .queued }) with pool := s.pool ++ [t] }.touch .workers true
  else s.wake t

/-- The value and cancellation flag of a finished task. -/
def finishedTask? (s : State) (cell : Nat) : Option (Any × Bool) :=
  match s.heap[cell]? with
  | some (.task (some v) canceled) => some (v, canceled)
  | _ => none

/-- Let a thread wait. -/
def suspend (s : State) (t : Nat) (status : Status) : State :=
  -- Its worker may take another thread.
  let s := if s.config.workers.isSome then s.touch .workers true else s
  { s.modify t ({ · with status }) with waiting := s.waiting.push t }

/-- Wake the threads that these cells may unblock. -/
def notify (s : State) (written : List Nat) : State :=
  if written.isEmpty then s else
  let concerned t := match s.threads[t]?.map Thread.status with
    | some (.blocked on _) => on.any written.contains
    | some (.after cell) => written.contains cell
    | _ => false
  let (now, waiting) := s.waiting.partition concerned
  now.foldl (init := { s with waiting }) fun s t =>
    match s.threads[t]? with
    | none => s
    | some th => match th.status with
      | .blocked on _ => if on.any written.contains then (s.wake t).log t .wake else s
      | .after cell =>
        if !written.contains cell then s else
        match th.code, s.finishedTask? cell with
        | .after _ k, some (v, canceled) =>
          -- The runtime passes cancellation on to dependent tasks.
          let heap := if !canceled then s.heap else s.heap.modify th.cell fun
            | .task v _ => .task v true
            | c => c
          let s := if canceled then s.touch (.cell th.cell) true else s
          ({ s with heap }.goto t (k v)).start t
        | _, _ => s
      | _ => s

/-- A free worker takes the oldest thread among those of the highest priority. Every process
has its own workers. -/
def assignWorker? (s : State) : Option State := do
  let workers ← s.config.workers
  guard !s.pool.isEmpty
  let busy process := s.threads.foldl (init := 0) fun n th =>
    let holdsWorker := th.prio ≤ Task.Priority.max && match th.status with
      | .runnable | .sleeping | .blocked _ false => true
      | _ => false
    if holdsWorker && th.process == process then n + 1 else n
  let ready := s.pool.filter fun t => s.threads[t]?.any fun th => busy th.process < workers
  let first ← ready.head?
  let prio (t : Nat) : Nat := (s.threads[t]?.map (·.prio)).getD 0
  let t := ready.foldl (fun best t => if prio t > prio best then t else best) first
  return { s with pool := s.pool.erase t }.wake t

/-- Perform an action on the network or a disk, and wake the threads that waited for it. -/
def onWorld (s : State) (process : Nat) (act : StateM World α) : α × State :=
  let host := (s.procs[process]?.map (·.host)).getD 0
  let (a, w) := act { now := s.time, host, process, procs := s.procs, pipes := s.pipes, net := s.net, disks := s.disks, env := s.env, heap := s.heap }
  let events := w.log.map fun msg => { time := s.time, thread := none, kind := .network msg : Event }
  let s := (if w.precise then s else s.touch .world true).touchCells w.written true
  let s := { s with accesses := s.accesses.map (w.accesses ++ ·) }
  (a, { s with net := w.net, disks := w.disks, procs := w.procs, pipes := w.pipes, env := w.env, heap := w.heap, trace := events ++ s.trace }.notify w.written)

/-- End all threads of these processes. -/
def killThreads (s : State) (processes : List Nat) : State :=
  if processes.isEmpty then s else
  let alive t := s.threads[t]?.any (!processes.contains ·.process)
  { s with
    threads := s.threads.map fun th => if !processes.contains th.process then th else
      { th with status := .finished, handlers := [], code := default }
    current := s.current.filter alive
    runq := s.runq.filter alive
    pool := s.pool.filter alive
    waiting := s.waiting.filter alive
    timers := s.timers.filter (alive ·.2) }

def finish (s : State) (t : Nat) (th : Thread) (r : Any) : Step :=
  let s := (s.log t .finish).modify t ({ · with status := .finished, handlers := [] })
  let s := { s with current := none, mainResult := if t == 0 then some r else s.mainResult }
  let s := { s with heap := s.heap.modify th.cell fun
    | .task _ canceled => .task (some r) canceled
    | c => c }
  let s := if s.config.workers.isSome then s.touch .workers true else s
  let s := (s.touch (.cell th.cell) true).notify [th.cell]
  let isOver (s : State) := !s.threads.any fun x => x.process == th.process && x.status != .finished
  if th.process == 0 then match s.mainResult with
    | some r => if !s.config.awaitTasks || isOver s then .halt (.ok r) s else .more s
    | none => .more s
  else
    let s := if s.procs[th.process]?.any (·.main == t) then
      { s with procs := s.procs.modify th.process ({ · with mainDone := true }) } else s
    match s.procs[th.process]? with
    | some p =>
      if p.mainDone && isOver s then
        .more (s.onWorld th.process (Procs.finish th.process p.code (flush := true))).2
      else .more s
    | none => .more s

/-- Start the main thread of a process, unless something has ended it already. -/
def startMain (s : State) (process : Nat) (main : Prog) : State :=
  let (t, cell) := (s.threads.size, s.heap.size)
  let new : Thread := { code := main, cell, prio := .dedicated, process, status := .queued }
  { s with
    heap := s.heap.push (.task none false), threads := s.threads.push new
    procs := s.procs.modify process ({ · with main := t }) }.start t

/-- Perform one effect of the current thread. -/
def exec (s : State) (t : Nat) (th : Thread) : Step :=
  match th.code with
  | .finish r => s.finish t th r
  | .throw e =>
    let s := s.log t (.throw (toString e))
    match th.handlers with
    | h :: handlers => .more <| s.modify t ({ · with code := h e, handlers })
    | [] => .halt (.error e) s
  | .pushHandler h body =>
    .more <| s.modify t ({ · with code := body (), handlers := h :: th.handlers })
  | .popHandler k => .more <| s.modify t ({ · with code := k (), handlers := th.handlers.tail })
  | .atomic op act => match act { thread := t, cell := th.cell } s.heap with
    | .done heap next written visible read =>
      let s := (s.touchCells op.cell.toList (!op.readOnly)).touchCells written true
      let s := s.touchCells read false
      let s := (({ s with heap }.goto t next).log t (.op op)).notify written
      .more (if visible then { s with current := none, runq := s.runq ++ [t] } else s)
    | .block on lendsWorker =>
      let s := (s.touchCells op.cell.toList false).touchCells on false
      .more { (s.log t (.blocked op)).suspend t (.blocked on lendsWorker) with current := none }
    | .misuse msg => .halt (.misuse t msg) (s.log t (.op op))
  | .spawn prio child k =>
    let (c, cell) := (s.threads.size, s.heap.size)
    let s := (s.goto t (k cell)).log t (.spawn c)
    let new : Thread := { code := child, cell, prio, process := th.process, status := .queued }
    let s := { s with
      heap := s.heap.push (.task none false), threads := s.threads.push new
      -- The parent stays in front, but at this point the child may run first.
      current := none, runq := t :: s.runq }
    match child with
    | .after dep k =>
      let s := s.touch (.cell dep) false
      match s.finishedTask? dep with
      | some (v, _) => .more ((s.goto c (k v)).start c)
      | none => .more (s.suspend c (.after dep))
    | _ => .more (s.start c)
  | .after dep k =>
    let s := s.touch (.cell dep) false
    match s.finishedTask? dep with
    | some (v, _) => .more (s.goto t (k v))
    | none => .more { s.suspend t (.after dep) with current := none }
  | .sleep ms k =>
    let time := s.time + ms * 1000000
    let (before, after) := s.timers.span (·.1 ≤ time)
    let s := (s.log t (.sleep ms)).modify t ({ · with code := k (), status := .sleeping })
    .more { s with current := none, timers := before ++ (time, t) :: after }
  | .now k => .more (s.goto t (k s.time))
  | .rand lo hi k =>
    let (n, gen) := randNat s.gen lo hi
    .more (({ s with gen }.goto t (k n)).touch .random true)
  | .world name act =>
    let (next, s) := (s.log t (.op { name })).onWorld th.process act
    .more { s.goto t next with current := none, runq := s.runq ++ [t] }
  | .startProcess act main k =>
    let (r, s) := (s.touch .everything true).onWorld th.process act
    let s := s.goto t (k r)
    match r with
    | .error _ => .more s
    | .ok p =>
      let s := s.log t (.spawn s.threads.size)
      .more ({ s with current := none, runq := t :: s.runq }.startMain p main)
  | .startProgram name args act k => match s.config.programs.lookup name with
    | none => .more (s.goto t (k none))
    | some program =>
      let (r, s) := (s.touch .everything true).onWorld th.process act
      let s := (s.goto t (k (some r))).log t (.op { name := s!"run {name} {args}" })
      let s := s.log t (.spawn s.threads.size)
      .more ({ s with current := none, runq := t :: s.runq }.startMain r.1 (Program.prog program args))
  | .stopProcesses name act k =>
    let s := ((s.goto t k).log t (.op { name })).touch .everything true
    let (ended, s) := s.onWorld th.process act
    -- The thread may itself be in one of them, and end here.
    let s := s.killThreads ended
    .more { s with runq := s.runq ++ s.current.toList, current := none }
  | .print error text k =>
    let s := s.touch .console true
    let p := s.procs[th.process]?.getD {}
    match if error then p.stderr else p.stdout with
    | .console => .more ((s.goto t (k false)).log t (.print error text))
    | .null => .more (s.goto t (k false))
    | .pipe _ =>
      let data := text.toUTF8
      let procs := s.procs.modify th.process fun p =>
        if error then { p with errBuffer := p.errBuffer ++ data }
        else { p with outBuffer := p.outBuffer ++ data }
      .more (({ s with procs }.touch .world true).goto t (k (error || p.outBuffer.size + data.size ≥ 4096)))
  | .taskState cell k =>
    let state : IO.TaskState := if (s.finishedTask? cell).isSome then .finished else
      match (s.threads.find? (·.cell == cell)).map Thread.status with
      | some (.after _) | some .queued => .waiting
      -- A promise counts as running.
      | _ => .running
    let s := ((s.goto t (k state)).log t (.op { name := "getTaskState", cell })).touch .everything true
    .more { s with current := none, runq := s.runq ++ [t] }
  | .exit code =>
    let s := (s.log t (.op { name := s!"exit with code {code}" })).touch .everything true
    if th.process == 0 then .halt (.exited code) s else
    let s := (s.onWorld th.process (Procs.finish th.process code.toUInt32 (flush := true))).2
    .more (s.killThreads [th.process])

/-- Run the thread at queue position `i`. -/
def pick (s : State) (i : Nat) : State :=
  { s with
    current := s.runq[i]?
    runq := s.runq.eraseIdx i
    decisions := s.decisions + 1
    deviations := if i == 0 then s.deviations else (s.decisions, i) :: s.deviations }

/-- What happens before a thread is chosen, if anything: a worker takes a thread, or everything due at
this very instant. Only if no thread can run, time advances. -/
def settle? (s : State) : Option Step :=
  if let some s := s.assignWorker? then some (.more s) else
  let isDue (time : Nat) := s.runq.isEmpty || time ≤ s.time
  let sleeper? := s.timers.head?.filter (isDue ·.1)
  let event? := s.net.events.head?.filter (isDue ·.1)
  match sleeper?, event? with
  | some (time, t), none => some (.more (wakeSleeper time t))
  | none, some (time, e) => some (.more (netEvent time e))
  | some (time, t), some (time', e) =>
    some (.more (if time ≤ time' then wakeSleeper time t else netEvent time' e))
  | none, none => if s.runq.isEmpty then some (.halt (.deadlock s.unfinished) s) else none
where
  wakeSleeper (time t : Nat) : State :=
    { s with time, timers := s.timers.tail }.wake t |>.log t .wake
  netEvent (time : Nat) (e : NetEvent) : State :=
    ({ s with time, net := { s.net with events := s.net.events.tail } }.onWorld 0 (Net.precise (Net.handle e))).2

def step (s : State) : Step :=
  match s.current with
  | some t => match s.threads[t]? with
    | some th => s.exec t th
    | none => .more { s with current := none }
  | none => match s.settle? with
    | some step => step
    | none => match s.runq with
      | [t] => .more { s with current := some t, runq := [] }
      | _ => .choose s

end State

/-- Run to the end, resolving scheduling decisions with `choose`. -/
def runWith (choose : χ → State → Nat × χ) (α : Type) : Nat → χ → State → SimResult α
  | 0, _, s => s.result α .outOfSteps
  | n + 1, c, s => match s.step with
    | .more s => runWith choose α n c s
    | .halt o s => s.result α o
    | .choose s =>
      let (i, c) := choose c s
      runWith choose α n c (s.pick i)

end Internal

/-- Run a simulation. This is a pure, total function: the same arguments give the same result. -/
def runSim (main : ∀ σ, IOSim σ α) (config : Config := {}) (schedule : Schedule := []) :
    SimResult α :=
  runWith (χ := Schedule) (α := α) (fun
    | [], _ => (0, [])
    | (n, i) :: rest, s =>
      if n == s.decisions then (if i < s.runq.length then i else 0, rest) else (0, (n, i) :: rest))
    config.maxSteps schedule (.init main config)

end IOSim
