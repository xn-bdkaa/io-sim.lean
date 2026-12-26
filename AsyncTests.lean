import IOSim
import NetTests

/-!
`Async`, selectors and the rest of `Std.Sync`. The programs run in four monads: `IO`, `Async IO`,
`IOSim σ` and `Async (IOSim σ)`, and have to give the same results in all of them.
-/

open Conc IOSim Std.Net
open Conc.TCP.Socket (Server Client)

namespace AsyncTests

section Programs
variable (m : Type → Type) [MonadConc m] [MonadChannel m] [MonadNet m]

/-- One line for each thing tried, with its result or error. -/
def tour : m (List String) := do
  let out : Ref m (List String) ← mkRef []
  let rec show_ {α} [ToString α] (name : String) (x : m α) : m Unit := do
    let r ← try toString <$> x catch e => pure s!"error: {e}"
    out.modify (s!"{name}: {r}" :: ·)
  let after (ms : UInt32) (n : Nat) : m Nat := do sleep ms; return n
  let bad (ms : UInt32) : m Nat := do sleep ms; throw (.userError "bad")

  show_ "concurrently" (concurrently (after 40 1) (after 20 2))
  show_ "  failing" (concurrently (after 20 1) (bad 5))
  show_ "concurrentlyAll" (concurrentlyAll #[after 60 1, after 5 2, after 30 3])
  show_ "race" (race (after 100 1) (after 10 2))
  show_ "raceAll, failing first" (raceAll #[after 100 1, bad 10, after 60 3])
  show_ "waitAny'" (do
    let (a, rest) ← waitAny' [← asTask (after 80 1), ← asTask (after 10 2)]
    return (← MonadExcept.ofExcept a, rest.length))
  show_ "mapTasks" (do
    let ts ← [30, 20, 10].mapM fun n => do
      return (fun _ => n.toNat) <$> (← (sleepTask n : m (Conc.Task m Unit)))
    waitOk (← mapTasks pure ts))
  show_ "finally" (do
    let r : Ref m (List Nat) ← mkRef []
    try discard (bad 5) catch _ => r.modify (1 :: ·)
    try
      try discard (bad 5) finally r.modify (2 :: ·)
    catch _ => r.modify (3 :: ·)
    r.get)
  show_ "loop" (do
    let mut sum := 0
    for i in [0:20] do
      if i == 15 then break
      if i % 2 == 0 then sleep 1
      sum := sum + i
    return sum)

  -- Selectors
  let c : CloseableChannel m Nat ← CloseableChannel.new
  let d : CloseableChannel m Nat ← CloseableChannel.new (some 1)
  let pick : m (Option Nat) := Selectable.one #[
    .case c.recvSelector fun n => pure (n.map (· + 100)),
    .case d.recvSelector fun n => pure (n.map (· + 200)),
    .case (.sleep 60) fun _ => pure (some 0)]
  show_ "select, nothing" pick
  discard (c.send 1)
  show_ "select, ready" pick
  background (do sleep 20; d.sync.send 2)
  show_ "select, later" pick
  background (do sleep 20; c.close)
  show_ "select, closed" pick
  show_ "tryOne" (Selectable.tryOne #[.case d.recvSelector pure])
  show_ "select, failing" (Selectable.one #[.case (.sleep 5) fun _ => bad 5])
  show_ "select, none" (Selectable.one (#[] : Array (Selectable m Nat)))
  let streams := StreamMap.empty.register "clock" (.sleep 10 : Selector m Unit)
    |>.register "slow" (.sleep 100)
  show_ "stream map" ((·.1) <$> streams.recv)

  -- Data structures
  let ch : Channel m Nat ← Channel.new (some 2)
  background do for i in [0:5] do ch.sync.send i
  show_ "channel" (do
    let mut l := []
    for _ in [0:5] do l := (← ch.sync.recv) :: l
    return l.reverse)
  let b : Broadcast m Nat ← Broadcast.new 2
  show_ "broadcast, nobody" (do return (← wait (← b.send 0)).toOption)
  let r1 ← b.subscribe
  let r2 ← b.subscribe
  show_ "broadcast" (do return (← wait (← b.send 1)).toOption)
  discard (b.send 2)
  let blocked ← b.send 3
  show_ "  full" (hasFinished blocked)
  show_ "  first receiver" (do return (← wait (← r1.recv), ← wait (← r1.recv), ← r1.tryRecv))
  show_ "  still full" (b.trySend 9)
  show_ "  second receiver" (do return (← wait (← r2.recv), ← wait (← r2.recv)))
  show_ "  has room again" (do discard (wait blocked); wait (← r1.recv))
  show_ "  selector" (Selectable.one #[.case r2.recvSelector pure])
  r2.unsubscribe
  show_ "  unsubscribed" (do wait (← r2.recv))
  show_ "  twice" (do r2.unsubscribe; return ())
  b.close
  show_ "  closed" (do return (← wait (← r1.recv), ← b.isClosed))
  let n : Notify m ← Notify.new
  n.notify
  show_ "notify" (do
    let w1 ← n.wait; let w2 ← n.wait
    let one ← n.notifyOne
    let first := (← hasFinished w1, ← hasFinished w2)
    n.notify
    wait w2
    return (one, first, ← n.notifyOne))
  background (do sleep 20; n.notify)
  show_ "  selector" (Selectable.one #[.case n.selector fun _ => pure 1, .case (.sleep 200) fun _ => pure 2])
  let sh : SharedMutex m Nat ← SharedMutex.new 5
  show_ "shared mutex" (do
    let written ← sh.tryAtomically (set 7)
    return (written.isSome, ← sh.tryAtomicallyRead read))
  sh.atomically (modify (· + 1))
  show_ "  read" (sh.atomicallyRead read)
  let rec_ : RecursiveMutex m Nat ← RecursiveMutex.new 1
  show_ "recursive mutex" (rec_.atomically do
    modify (· + 1)
    (rec_.atomically (modify (· * 10)) : m Unit)
    get)

  -- Cancellation
  show_ "context" (ContextT.run do
    let ctx ← ContextT.getContext
    let child ← ctx.fork
    let grandchild ← child.fork
    let alive ← ctx.countAliveTokens
    child.cancel .deadline
    return (alive, ← ctx.countAliveTokens, ← ctx.isCancelled, toString (← grandchild.getCancellationReason)))
  show_ "context, race" (do
    let cancelled : Ref m Bool ← mkRef false
    let r ← ContextT.run <| ContextT.race (do sleep 10; return 1) (do
      ContextT.awaitCancellation
      cancelled.set true
      return 2)
    sleep 30
    return (r, ← cancelled.get))
  show_ "context, failing" (ContextT.run do
    let _ ← ContextT.concurrently
      (do sleep 10; throw (.userError "first") : ContextT m Unit)
      (do ContextT.awaitCancellation; throw (.userError "second") : ContextT m Unit)
    return ())

  -- Timers
  let timed (x : m Unit) : m String := do
    let start ← monoMsNow
    let r ← try x; pure "ok" catch e => pure (toString e)
    return s!"{r} after {((← monoMsNow) - start + 25) / 50 * 50}"
  let t : Sleep m ← Sleep.new 100
  show_ "sleep" (timed t.wait)
  show_ "  again" (timed t.wait)
  show_ "  reset after the end" (do t.reset; timed t.wait)
  let t : Sleep m ← Sleep.new 100
  let w ← t.waitTask
  sleep 50; t.reset
  show_ "  reset" (timed (waitOk w))
  let t : Sleep m ← Sleep.new 100
  let w ← t.waitTask
  t.stop
  show_ "  stop" (timed (waitOk w))
  show_ "  wait after stop" (timed t.wait)
  let t : Sleep m ← Sleep.new 100
  t.stop
  show_ "  stop before the start" (timed t.wait)
  let t : Sleep m ← Sleep.new 100
  show_ "  select" (timed (Selectable.one #[.case t.selector pure, .case (.sleep 400) pure]))
  let i : Interval m ← Interval.new 100
  show_ "interval" (timed i.tick)
  show_ "  tick" (timed i.tick)
  sleep 150
  show_ "  late tick" (timed i.tick)
  let w ← i.tickTask
  sleep 50; i.reset
  show_ "  reset" (timed (waitOk w))
  i.stop
  show_ "  stop" (timed i.tick)
  let ctx : CancellationContext m ← CancellationContext.new
  let dog : Watchdog m ← Watchdog.new ctx
  dog.arm 100; sleep 50
  show_ "watchdog, in time" dog.disarm
  dog.arm 100; sleep 50; dog.arm 100; sleep 70
  show_ "  armed again" (do return (← dog.hasFired, ← dog.disarm))
  dog.armAfter (← sleepTask 100) 100; sleep 150
  show_ "  armed after a task" dog.disarm
  dog.arm 50
  show_ "  too late" (timed (do wait (← ctx.done)))
  show_ "  reason" (do return (← dog.disarm, toString (← ctx.getCancellationReason)))

  -- Tasks
  show_ "spawn" (do wait (← Conc.Task.spawn fun _ => 6 * 7))

  -- Sockets
  let s : Server m ← TCP.Socket.Server.mk
  s.bind (host 1); s.listen 4
  let addr ← s.getSockName
  let accept : m (Option (Client m)) := Selectable.one #[
    .case s.acceptSelector fun c => pure (some c), .case (.sleep 50) fun _ => pure none]
  show_ "accept, nobody" ((·.isSome) <$> accept)
  let client : Client m ← TCP.Socket.Client.mk
  background (do sleep 10; client.connect addr)
  let some peer ← accept | throw (.userError "nobody connected")
  let receive : m String := Selectable.one #[
    .case (peer.recvSelector 100) fun
      | some b => pure (String.fromUTF8! b)
      | none => pure "eof",
    .case (.sleep 50) fun _ => pure "timeout"]
  show_ "receive, nothing" receive
  client.send "hello".toUTF8; sleep 20
  show_ "receive, ready" receive
  background (do sleep 10; client.send "later".toUTF8; sleep 20; client.close)
  show_ "receive, later" receive
  show_ "receive, closed" receive
  let u : UDP.Socket m ← UDP.Socket.mk
  u.bind (host 1)
  let v : UDP.Socket m ← UDP.Socket.mk
  let receive : m Nat := Selectable.one #[
    .case (u.recvSelector 100) fun (b, _) => pure b.size, .case (.sleep 50) fun _ => pure 0]
  show_ "udp, nothing" receive
  background (do sleep 10; v.send "abc".toUTF8 (← u.getSockName))
  show_ "udp, later" receive
  show_ "look up an address" (do return (← DNS.getAddrInfo "127.0.0.1" "80")[0]?.map toString)
  show_ "look up a name" (do
    let i ← DNS.getNameInfo (.v4 ⟨.ofParts 127 0 0 1, 80⟩)
    return s!"{i.host} {i.service}")
  show_ "look up an unknown name" (do
    let i ← DNS.getNameInfo (.v4 ⟨.ofParts 10 99 99 99, 54321⟩)
    return s!"{i.host} {i.service}")
  show_ "look up nothing" (do discard (DNS.getAddrInfo "no.such.host.invalid" "80"); return ())
  return (← out.get).reverse

/-- The states of tasks, which are other ones in `Async`. -/
def states : m (List IO.TaskState) := do
  let a ← asTask (sleep 100 : m Unit)
  let b ← mapTask (fun _ => pure ()) a
  let p : Promise m Unit ← Promise.new
  sleep 50
  let before := [← getTaskState a, ← getTaskState b, ← getTaskState p.result?]
  p.resolve ()
  sleep 100
  return before ++ [← getTaskState a, ← getTaskState b, ← getTaskState p.result?]

end Programs

def yields [BEq α] (a : α) (r : SimResult α) : Bool := r.value? == some a

/-- A program over `Async`, seen from outside. -/
def inAsync (x : ∀ σ, Async (IOSim σ) α) : ∀ σ, IOSim σ α := fun σ => (x σ).block

#guard (runSim fun _ => tour _).value?.isSome
#guard (runSim fun _ => tour _).value? == (runSim (inAsync fun _ => tour _)).value?
#guard (runSim (config := { workers := some 1 }) (inAsync fun _ => tour _)).value?.isSome
-- The schedule does not matter either.
#guard let expected := (runSim fun _ => tour _).value?
  fuzz (inAsync fun _ => tour _) (·.value? == expected) (runs := 30) |>.isPassed

#guard yields [.running, .waiting, .running, .finished, .finished, .finished] (runSim fun _ => states _)

-- Programs written earlier, without `Async` in mind.
#guard yields true (runSim (inAsync fun _ => tcpEcho _ false))
#guard fuzz (inAsync fun _ => tcpEcho _ false) (yields true) NetTests.hostile (runs := 50)
  |>.isPassed
#guard yields 10 (runSim (inAsync fun _ => udpSum _ true true 5))

/-! ## What `Async` is for -/

/-- A hundred programs wait at the same time. -/
def manyWaiting (m : Type → Type) [MonadConc m] : m Nat := do
  let t ← monoMsNow
  let _ ← concurrentlyAll (.replicate 100 (sleep 10 : m Unit))
  return (← monoMsNow) - t

-- With two workers, threads that sleep get in each other's way.
#guard yields 500 (runSim (config := { workers := some 2 }) fun _ => manyWaiting _)
#guard yields 10 (runSim (config := { workers := some 2 }) (inAsync fun _ => manyWaiting _))

/-! ## Under many schedules -/

/-- Three consumers select on two channels. Returns everything received, sorted. -/
def selectAll (capacity : Option Nat) (m : Type → Type) [MonadConc m] [MonadChannel m] :
    m (List Nat) := do
  let a : CloseableChannel m Nat ← CloseableChannel.new capacity
  let b : CloseableChannel m Nat ← CloseableChannel.new capacity
  let got : Ref m (List Nat) ← mkRef []
  let consumer : m Unit := do
    for _ in [0:2] do
      Selectable.one #[.case a.recvSelector fun n => got.modify (n.getD 99 :: ·),
        .case b.recvSelector fun n => got.modify (n.getD 99 :: ·)]
  let producers ← [(a, 0), (b, 3)].mapM fun (c, from_) => asTask do
    for i in [0:3] do c.sync.send (from_ + i)
  let _ ← concurrentlyAll #[consumer, consumer, consumer]
  producers.forM waitOk
  return (← got.get).toArray.qsort (· < ·) |>.toList

-- No value is lost or received twice.
#guard [none, some 0, some 1].all fun cap =>
  fuzz (fun _ => selectAll cap _) (yields (List.range 6)) (runs := 200) |>.isPassed
#guard [none, some 0, some 1].all fun cap =>
  fuzz (inAsync fun _ => selectAll cap _) (yields (List.range 6)) (runs := 100) |>.isPassed

/-- Four threads meet three times. Returns how many of them were told to be the one, and whether
someone was ahead. -/
def barrier (m : Type → Type) [MonadConc m] : m (Nat × Bool) := do
  let b : Barrier m ← Barrier.new 4
  let rounds : Ref m (Nat × Nat × Bool) ← mkRef (0, 0, false)
  let _ ← concurrentlyAll (prio := .dedicated) <| .replicate 4 do
    for i in [0:3] do
      rounds.modify fun (arrived, chosen, wrong) => (arrived + 1, chosen, wrong || arrived / 4 != i)
      if ← b.wait then rounds.modify fun (arrived, chosen, wrong) => (arrived, chosen + 1, wrong)
  return (← rounds.get).2

#guard fuzz (fun _ => barrier _) (yields (3, false)) (runs := 200) |>.isPassed

/-- Readers see both halves of a write, and can be inside together. -/
def readersWriter (m : Type → Type) [MonadConc m] : m (Bool × Nat) := do
  let x : SharedMutex m (Nat × Nat) ← SharedMutex.new (0, 0)
  let inside : Ref m (Nat × Nat) ← mkRef (0, 0)
  let reader : m Bool := x.atomicallyRead do
    let (a, b) ← read
    inside.modify fun (n, peak) => (n + 1, max peak (n + 1))
    inside.modify fun (n, peak) => (n - 1, peak)
    return a == b
  let writer : m Bool := x.atomically do
    modify fun (a, b) => (a + 1, b)
    modify fun (a, b) => (a, b + 1)
    return true
  let ok ← concurrentlyAll #[reader, writer, reader, writer, reader]
  return (ok.all id, (← inside.get).2)

#guard fuzz (fun _ => readersWriter _) (·.value?.any (·.1)) (runs := 200) |>.isPassed
#guard !(fuzz (fun _ => readersWriter _) (·.value?.any (·.2 < 2)) (runs := 200)).isPassed

-- Waiting for a task while holding a lock is wrong in `Async`: another thread may go on.
#guard let r := runSim (config := { workers := some 2 }) <| inAsync fun σ => do
    let x : Mutex (Async (IOSim σ)) Nat ← Mutex.new 0
    x.atomically do (sleep 10 : Async (IOSim σ) Unit)
  r.outcome matches .misuse ..

/-! ## The system -/

#guard yields ("localhost", 5, some "x", 4, "user") <| runSim fun σ => (do
  sleep 5000
  let up ← call .getUpTime
  call (.setEnvVar "A" "x")
  let cpus ← call .getCPUInfo
  return (← call .getHostName, up.val.toNat, ← getEnv "A", cpus.size, (← call .getCurrentUser).username) :
    IOSim σ (String × Nat × Option String × Nat × String))
-- Paths are relative to the working directory.
#guard yields ["1", "2", "3"] <| runSim fun σ => (do
  FS.createDirAll "a/b"
  FS.writeFile "a/x" "1"
  call (.setCwd "a/b")
  FS.writeFile "x" "2"
  FS.writeFile "/work/a/b/../y" "3"
  return [← FS.readFile "../x", ← FS.readFile "/work/a/b/x", ← FS.readFile "./.././y"] :
    IOSim σ (List String))

#guard let config := {
    stdin := ["Ada"], env := [("GREETING", "Hello")]
    programs := [("ls", .ofOutput fun _ => { exitCode := 0, stdout := "ls ran", stderr := "" })] }
  let r := runSim (config := config) fun σ => (do
    let name := (← readLine).trimAscii.toString
    println s!"{(← getEnv "GREETING").getD "?"}, {name}"
    println (← Process.run { cmd := "ls" })
    eprintln s!"{(← getRandomBytes 4).size} {(← readLine).isEmpty}"
    Process.exit 3 : IOSim σ Unit)
  r.stdout == ["Hello, Ada", "ls ran"] && r.stderr == ["4 true"] && r.outcome matches .exited 3

/-! ## `IO` -/

def compare (name : String) (got expected : List String) : IO Bool := do
  for (r, s) in got.zip expected do
    if r != s then IO.println s!"  {name}:       {r}\n  in simulation: {s}"
  let same := ((got.zip expected).filter fun (r, s) => r == s).length
  let ok := same == got.length && got.length == expected.length
  IO.println s!"{if ok then "ok  " else "FAIL"} {name}: {same} of {expected.length} agree"
  return ok

def main : IO Bool := do
  let some sim := (runSim fun _ => tour _).value?
    | IO.println "FAIL tour: did not finish in the simulator"; return false
  let a ← compare "tour in IO" (← tour IO) sim
  let b ← compare "tour in Async IO" (← (tour (Async IO)).block) sim
  let echo ← (tcpEcho (Async IO) false).block
  IO.println s!"{if echo then "ok  " else "FAIL"} tcpEcho in Async IO"
  let states ← states IO
  let c := states == [.running, .waiting, .running, .finished, .finished, .finished]
  IO.println s!"{if c then "ok  " else "FAIL"} states of tasks: {states}"
  return a && b && c && echo

end AsyncTests
