import IOSim

/-!
`explore` leaves out schedules, so it has to be shown that nothing gets lost. Here it finds the same
outcomes of random programs as trying every schedule. `lake exe exploretest [programs] [seed]` does
this for more and larger programs.
-/

open Conc IOSim

namespace ExploreTests

/-- What a task can do. The numbers choose among a few shared things of each kind. -/
inductive Action where
  | get (r : Nat) | set (r n : Nat) | modify (r : Nat)
  | locked (x r : Nat) | tryLock (x r : Nat) | twoLocks (x : Nat)
  | read (r : Nat) | write (r : Nat)
  | resolve (p n : Nat) | await (p : Nat) | awaitAny | isResolved (p : Nat)
  | send (c n : Nat) | recv (c : Nat) | tryRecv (c : Nat) | select | close (c : Nat)
  | waitCondvar | signal (all : Bool)
  | acquire | release
  | cancel (t : Nat) | checkCanceled
  | print (n : Nat) | sleep (ms : Nat) | timer (ms : Nat) | random
  | child (r : Nat) | chain (r : Nat)
  | append (f n : Nat) | readFile (f : Nat) | rename
  | udpSend (s n : Nat) | udpRecv (s : Nat)
  | awaitTask (t : Nat) | taskDone (t : Nat) | state (t : Nat)
  | throw
  deriving Repr

def pick (n : Nat) : StateM StdGen Nat := modifyGet (randNat · 0 (n - 1))

def kinds : Nat := 38

def randomAction (kind : Nat) : StateM StdGen Action := do
  -- Mostly the same one, so that tasks get in each other's way.
  let i := (← pick 4) / 3
  let n := (← pick 9) + 1
  match kind with
  | 0 => return .get i | 1 => return .set i n | 2 => return .modify i
  | 3 => return .locked i (← pick 2) | 4 => return .tryLock i (← pick 2) | 5 => return .twoLocks i
  | 6 => return .read i | 7 => return .write i
  | 8 => return .resolve i n | 9 => return .await i | 10 => return .awaitAny | 11 => return .isResolved i
  | 12 => return .send i n | 13 => return .recv i | 14 => return .tryRecv i | 15 => return .select
  | 16 => return .close i
  | 17 => return .waitCondvar | 18 => return .signal (i == 0)
  | 19 => return .acquire | 20 => return .release
  | 21 => return .cancel i | 22 => return .checkCanceled
  | 23 => return .print n | 24 => return .sleep i | 25 => return .timer i | 26 => return .random
  | 27 => return .child i | 28 => return .chain i
  | 29 => return .append i n | 30 => return .readFile i | 31 => return .rename
  | 32 => return .udpSend i n | 33 => return .udpRecv i
  | 34 => return .awaitTask i | 35 => return .taskDone i | 36 => return .state i
  | _ => return .throw

/-- What tasks share. -/
structure Shared (σ : Type) where
  ref : Bool → Ref (IOSim σ) Nat
  mutex : Bool → Mutex (IOSim σ) Nat
  rw : SharedMutex (IOSim σ) Nat
  promise : Bool → Promise (IOSim σ) Nat
  channel : Bool → CloseableChannel (IOSim σ) Nat
  cv : Condvar (IOSim σ)
  semaphore : Semaphore (IOSim σ)
  socket : Bool → UDP.Socket (IOSim σ)
  chained : Ref (IOSim σ) (List Nat)
  tasks : Ref (IOSim σ) (List (Conc.Task (IOSim σ) (Except IO.Error Unit)))

def Shared.new : IOSim σ (Shared σ) := do
  let two {α : Type} (x : Bool → IOSim σ α) : IOSim σ (Bool → α) := do
    let a ← x false
    let b ← x true
    return fun i => if i then b else a
  return {
    ref := ← two fun _ => mkRef 0
    mutex := ← two fun _ => Mutex.new 0
    rw := ← SharedMutex.new 0
    promise := ← two fun _ => Promise.new
    channel := ← two fun i => CloseableChannel.new (if i then some 1 else none)
    cv := ← Condvar.new
    semaphore := ← Semaphore.new 1
    socket := ← two fun i => do
      let s : UDP.Socket (IOSim σ) ← UDP.Socket.mk
      s.bind (.v4 ⟨.ofParts 127 0 0 (if i then 2 else 1), 5000⟩)
      return s
    chained := ← mkRef []
    tasks := ← mkRef [] }

def file (i : Nat) : System.FilePath := s!"f{i}"

/-- Do something; `note` is for what is found out. -/
def act (e : Shared σ) (note : String → IOSim σ Unit) : Action → IOSim σ Unit
  | .get r => do note (toString (← (e.ref (r == 1)).get))
  | .set r n => (e.ref (r == 1)).set n
  | .modify r => (e.ref (r == 1)).modify (· * 2 + 1)
  | .locked x r => (e.mutex (x == 1)).atomically do
    let n ← ((e.ref (r == 1)).get : IOSim σ Nat)
    ((e.ref (r == 1)).set (n + 1) : IOSim σ Unit)
    modify (· * 2 + n)
  | .tryLock x r => do
    let done ← (e.mutex (x == 1)).tryAtomically do
      ((e.ref (r == 1)).modify (· + 1) : IOSim σ Unit)
    note (toString done.isSome)
  | .twoLocks x => do
    (e.mutex (x == 1)).mutex.lock
    (e.mutex (x != 1)).mutex.lock
    (e.mutex (x != 1)).mutex.unlock
    (e.mutex (x == 1)).mutex.unlock
  | .read r => do
    let n ← e.rw.atomicallyRead do
      let a ← ((e.ref (r == 1)).get : IOSim σ Nat)
      return a + (← read)
    note (toString n)
  | .write r => e.rw.atomically do
    ((e.ref (r == 1)).modify (· + 1) : IOSim σ Unit)
    modify (· + 10)
  | .resolve p n => (e.promise (p == 1)).resolve n
  | .await p => do note (toString (← wait (e.promise (p == 1)).result!))
  | .awaitAny => do note (toString (← waitAny [(e.promise false).result!, (e.promise true).result!]))
  | .isResolved p => do note (toString (← (e.promise (p == 1)).isResolved))
  | .send c n => do
    let r ← wait (← (e.channel (c == 1)).send n)
    note (toString r.toBool)
  | .recv c => do note (toString (← wait (← (e.channel (c == 1)).recv)))
  | .tryRecv c => do note (toString (← (e.channel (c == 1)).tryRecv))
  | .select => do
    note (toString (← Selectable.one #[.case (e.channel false).recvSelector pure,
      .case (e.channel true).recvSelector pure]))
  | .close c => (e.channel (c == 1)).close
  | .waitCondvar => (e.mutex false).atomically do (e.cv.wait (e.mutex false).mutex : IOSim σ Unit)
  | .signal all => if all then e.cv.notifyAll else e.cv.notifyOne
  | .acquire => do discard (wait (← e.semaphore.acquire).result!)
  | .release => e.semaphore.release
  | .cancel t => do if let some t := (← e.tasks.get)[t]? then cancel t
  | .checkCanceled => do note (toString (← checkCanceled))
  | .print n => println (toString n)
  | .sleep ms => sleep ms.toUInt32
  | .timer ms => do wait (← sleepTask ms.toUInt32); note "timer"
  | .random => do note (toString (← rand 0 100))
  | .child r => do discard (asTask ((e.ref (r == 1)).modify (· + 100)))
  | .chain r => do
    let t ← asTask (e.ref (r == 1)).get
    discard (mapTask (fun r => e.chained.modify (r.toOption.getD 0 :: ·)) t)
  | .append f n => FS.withFile (file f) .append fun h => h.putStr (toString n)
  | .readFile f => do
    if ← FS.pathExists (file f) then note (← FS.readFile (file f)) else note "none"
  | .rename => do if ← FS.pathExists "f0" then FS.rename "f0" "f1"
  | .udpSend s n => do
    (e.socket (s == 1)).send (.mk (.replicate n 0)) (← (e.socket (s != 1)).getSockName)
  | .udpRecv s => do
    let r ← waitTimeout (← (e.socket (s == 1)).recvTask 100) 5
    note (toString (r.map (·.1.size)))
  | .awaitTask t => do
    if let some t := (← e.tasks.get)[t]? then note (toString (← wait t).toBool)
  | .taskDone t => do if let some t := (← e.tasks.get)[t]? then note (toString (← hasFinished t))
  | .state t => do if let some t := (← e.tasks.get)[t]? then note (toString (← getTaskState t))
  | .throw => throw (.userError "thrown")

/-- Run a program: one list of actions for each task. Everything a task finds out goes to a list of
its own. In the end, when nothing moves any more, return all there is to see. -/
def run (program : List (List Action)) (σ : Type) : IOSim σ String := do
  let e : Shared σ ← Shared.new
  let logs ← program.mapM fun actions => do
    -- Only this task uses it, so there is no need to schedule that.
    let log : Ref (IOSim σ) (List String) ← MonadConc.mkGuardedRef []
    let note (s : String) : IOSim σ Unit := log.modify (s :: ·)
    let t ← asTask do
      sleep 1
      try
        actions.forM (act e note)
        note "end"
      catch e => note (toString e)
    e.tasks.modify (· ++ [t])
    return log
  sleep 1000
  let logs ← logs.mapM (·.get)
  let files ← [file 0, file 1].mapM fun f => do
    if ← FS.pathExists f then FS.readFile f else return "-"
  return s!"{logs} {← e.chained.get} {← (e.ref false).get} {← (e.ref true).get} {files}"

/-- What there is to see of a run, without the numbers of threads. -/
def observe (r : SimResult String) : String :=
  let outcome := match r.outcome with
    | .deadlock _ => "deadlock"
    | .misuse _ msg => "misuse " ++ ((msg.splitOn "#").headD "")
    | o => toString o
  s!"{outcome} {r.stdout}"

open Internal in
/-- Check really every schedule, starting when the tasks do, after a millisecond. -/
partial def everySchedule (main : ∀ σ, IOSim σ α) (prop : SimResult α → Bool) (config : Config)
    (limit : Nat) : ExploreResult α := go [.init main config] 0
where
  go (todo : List State) (count : Nat) : ExploreResult α :=
    match todo with
    | [] => .passed count .exhaustive
    | s :: todo => match s.step with
      | .more s => go (s :: todo) count
      | .halt o s =>
        let r := s.result α o
        if !prop r then .failed (count + 1) r
        else if count ≥ limit then .passed count .incomplete
        else go todo (count + 1)
      | .choose s =>
        if s.time == 0 then go (s.pick 0 :: todo) count
        else go ((List.range s.runq.length).map s.pick ++ todo) count

/-- All outcomes that a search finds, by asking again and again for one that is not known yet. `none` if
the search does not cover everything. -/
partial def outcomes (search : (SimResult String → Bool) → ExploreResult String) :
    Option (List String × Nat) := go []
where
  go (known : List String) : Option (List String × Nat) :=
    match search fun r => known.contains (observe r) with
    | .passed n .exhaustive => some (known.toArray.qsort (· < ·) |>.toList, n)
    | .passed .. => none
    | .failed _ r => go (observe r :: known)

inductive Verdict where
  /-- The number of outcomes, and of schedules with and without reduction. -/
  | same (outcomes reduced all : Nat)
  | tooLarge
  | different (missing extra : List String)

def compare (program : List (List Action)) (config : Config) (limit : Nat) : Verdict :=
  let main := fun σ => run program σ
  -- Do not begin what cannot be finished.
  match everySchedule main (fun _ => true) config limit with
  | .passed _ .exhaustive =>
    match outcomes (everySchedule main · config limit), outcomes (explore main · config limit) with
    | some (all, n), some (reduced, k) =>
      if all == reduced then .same all.length k n
      else .different (all.filter (!reduced.contains ·)) (reduced.filter (!all.contains ·))
    | _, _ => .different ["the reduced search did not finish"] []
  | _ => .tooLarge

/-- The actions of a program are of a few kinds, so that they have to do with each other: either some that
are close in the list above, and sometimes any others, or three of any kind. -/
def randomProgram (tasks actions seed : Nat) : List (List Action) :=
  let all : StateM StdGen (List (List Action)) := do
    let base ← pick kinds
    let any := #[← pick kinds, ← pick kinds, ← pick kinds]
    let mixed := (← pick 2) == 0
    (List.replicate tasks (List.replicate actions ())).mapM fun l => l.mapM fun _ => do
      let kind ← if mixed then return (← randomAction any[(← pick 3)]!)
        else if (← pick 4) == 0 then pick kinds else pure ((base + (← pick 4)) % kinds)
      randomAction kind
  (all.run (mkStdGen seed)).1

/-- Compare for random programs. Returns how many could be compared, and those that differ. -/
def compareRandom (tasks actions first count limit : Nat) (config : Config := {}) :
    Nat × List (Nat × String) :=
  (List.range' first count).foldl (init := (0, [])) fun (n, bad) seed =>
    match compare (randomProgram tasks actions seed) config limit with
    | .same .. => (n + 1, bad)
    | .tooLarge => (n, bad)
    | .different missing extra =>
      (n + 1, (seed, s!"{repr (randomProgram tasks actions seed)}\n  missing {missing}\n  extra {extra}") :: bad)

/-! ## A few programs at build time -/

def agrees (tasks actions first count : Nat) (config : Config := {}) : Bool :=
  let (compared, bad) := compareRandom tasks actions first count 5000 config
  3 * compared ≥ count && bad.isEmpty

#guard agrees 2 2 0 30
#guard agrees 2 3 3000 10
#guard agrees 3 1 200 15
/-- Whether `explore` finds this outcome. -/
def finds (outcome : String) (program : List (List Action)) : Bool :=
  !(explore (fun σ => run program σ) (observe · != outcome)).isPassed

-- These were once missed. First, a thread that may be woken by one of two others.
#guard finds "ok [[end, 9], [end], [end]] [] 0 0 [-, -] []" [[.awaitAny], [.resolve 0 8], [.resolve 1 9]]
-- An attempt to take a lock that fails does not order what comes before it.
#guard finds "ok [[end, 4], [end]] [] 6 1 [-, -] []"
  [[.locked 0 1, .set 0 7, .get 0], [.set 0 4, .locked 0 0, .locked 0 0]]
-- To change the order of two steps, a third thread has to begin.
#guard finds "ok [[end], [end], [end, 0]] [] 8 0 [-, -] []" [[.set 0 7], [.locked 0 0], [.read 0]]
-- And this is impossible.
#guard !finds "ok [[end], [end], [end, 9]] [] 8 0 [-, -] []" [[.set 0 7], [.locked 0 0], [.read 0]]

/-! ## Programs that can now be checked completely -/

/-- `n` tasks take the same lock. -/
def contend (n : Nat) (m : Type → Type) [MonadConc m] : m Nat := do
  let x : Mutex m Nat ← Mutex.new 0
  let _ ← concurrentlyAll (.replicate n (x.atomically (modify (· + 1)) : m Unit))
  x.atomically get

/-- `n` tasks that have nothing to do with each other. -/
def independent (n : Nat) (m : Type → Type) [MonadConc m] : m Nat := do
  let sums ← concurrentlyAll <| .replicate n do
    let r : Ref m Nat ← mkRef 0
    for i in [0:5] do r.modify (· + i)
    r.get
  return sums.sum

/-- The number of schedules, if all of them give this result. -/
def schedules [BEq α] (a : α) (main : ∀ σ, IOSim σ α) : Option Nat :=
  match explore main (·.value? == some a) (maxSchedules := 100000) with
  | .passed n .exhaustive => some n
  | _ => none

-- As many schedules as there are orders to take the lock.
#guard (List.range' 1 5).map (fun n => schedules n fun _ => contend n _) == [1, 2, 6, 24, 120].map some
-- Independent tasks need only one, no matter how many there are.
#guard schedules 200 (fun _ => independent 20 _) == some 1

/-- Dining philosophers. `polite`: the last one takes the forks in the other order. -/
def philosophers (n : Nat) (polite : Bool) (m : Type → Type) [MonadConc m] : m Nat := do
  let forks ← (List.range n).mapM fun _ => (BaseMutex.new : m (BaseMutex m))
  let tasks ← (List.range n).mapM fun i => asTask do
    let (a, b) := if polite && i + 1 == n then ((i + 1) % n, i) else (i, (i + 1) % n)
    if let (some a, some b) := (forks[a]?, forks[b]?) then
      a.lock; b.lock; b.unlock; a.unlock
  tasks.forM waitOk
  return n

#guard (schedules 4 fun _ => philosophers 4 true _).isSome
-- The counterexample is as simple as the bug: everyone takes the left fork.
#guard (explore (fun _ => philosophers 4 false _) (·.value? == some 4)).counterexample?.any fun r =>
  r.outcome matches .deadlock _

end ExploreTests
