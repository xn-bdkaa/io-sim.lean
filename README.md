# io-sim for Lean 4

Deterministic simulation of concurrent Lean programs, inspired by Haskell's
[io-sim](https://github.com/input-output-hk/io-sim) but built around Lean's own primitives:
`IO.asTask`, `IO.Ref`, `IO.Promise`, `Std.Mutex`, `Std.Condvar`, `Std.CloseableChannel`.

Write a program over `[MonadConc m]`. With `m := IO` it runs on those very primitives. With
`m := IOSim σ` it is a pure value that can be run under any schedule, in simulated time.

```lean
import IOSim
open Conc IOSim

def counter (m : Type → Type) [MonadConc m] : m Nat := do
  let r : Ref m Nat ← mkRef 0
  let incr : m Unit := do r.set ((← r.get) + 1)   -- bug: not atomic
  let a ← asTask incr
  let b ← asTask incr
  waitOk a; waitOk b
  r.get

#eval counter IO                                         -- for real; the bug rarely shows
#eval IO.println (runSim fun _ => counter _).pretty      -- one schedule, with its trace
#eval IO.println (explore (fun _ => counter _) (·.value? == some 2)).pretty  -- many schedules
```

Simulations are pure, so they can be tests that run at build time: `#guard explore ... |>.isPassed`.

## What it finds

- races, lost wakeups, and deadlocks, each with a schedule that reproduces it (`runSim (schedule := ...)`);
- undefined behaviour: relocking a mutex, unlocking or waiting with one that is not held;
- **starvation of the worker pool**: set `workers := some n` to simulate `LEAN_NUM_THREADS=n`. As in
  the real runtime, a task blocked in `IO.wait` lends its worker to others, but one that sleeps or is
  blocked on a mutex, a condition variable or `waitAny` keeps it;
- tasks left running when `main` returns (`SimResult.unfinished`, `awaitTasks`).

## Finding schedules

- `explore` checks **all** schedules, using dynamic partial-order reduction: of schedules that differ only
  in the order of steps that have nothing to do with each other, it tries one. Four tasks that take the same
  lock have 24, twenty tasks that share nothing have a single one. `Coverage.exhaustive` in the result
  says that nothing is left, up to `Config.maxSteps` steps in each. It gives up after `maxSchedules`.
- `fuzz` checks random schedules, for programs that are too large for that. Each run also has its own seed
  for `rand` and the network, which `explore` does not vary.
- `exploreNear` checks the schedules with few deviations from round robin.

Counterexamples of the first two are simplified, and can be replayed with their `seed` and `schedule`. A
property should depend on the outcome and on what is printed, not on the order of other events in the trace,
nor on the numbers of threads.

What `explore` leaves out depends on every operation of the simulator saying correctly what it uses. This
is tested by comparing all outcomes of random programs with those of trying every schedule, at build
time for a few, and for as many as you like with `lake exe exploretest [programs] [seed]`.

## Async

`Async m` is the `Std.Async.Async` of this library, and it is itself a `MonadConc`: a program over
`[MonadConc m]` runs in `Async IO` as it is. There, waiting for tasks, timers and sockets does not block a
thread. A hundred programs that sleep for 10 ms take 500 ms on two workers in `IO`, and 10 ms in `Async IO`;
the simulator predicts both.

```lean
import IOSim
open Conc IOSim

def firstOf (m : Type → Type) [MonadConc m] [MonadChannel m] : m String := do
  let c : CloseableChannel m Nat ← CloseableChannel.new
  background do sleep 20; c.sync.send 7
  Selectable.one #[
    .case c.recvSelector fun n => pure s!"received {n}",
    .case (.sleep 50) fun _ => pure "timeout"]

#eval firstOf IO
#eval (firstOf (Async IO)).block
#eval toString (runSim fun _ => firstOf _).outcome
#eval toString (runSim fun _ => (firstOf (Async _)).block).outcome
```

`concurrently`, `race`, `Selectable.one` and so on work in every monad. `ContextT m` adds a
`CancellationContext`; `ContextT (Async m)` is what `Std` calls `ContextAsync`. As in `Std`, do not wait
while holding a lock in `Async`: the rest may run on another thread. A simulation reports that.

## Network

`[MonadNet m]` has the TCP and UDP sockets of `Std.Async`. Functions that return `Async α` there wait
here (`c.recv? 100`), or return a task (`c.recvTask 100`), which `waitTimeout` can wait for.

```lean
import IOSim
open Conc IOSim Std.Net

def ping (m : Type → Type) [MonadConc m] [MonadNet m] : m Unit := do
  let server : UDP.Socket m ← UDP.Socket.mk
  let client : UDP.Socket m ← UDP.Socket.mk
  server.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  client.bind (.v4 ⟨.ofParts 127 0 0 2, 0⟩)
  client.send "ping".toUTF8 (← server.getSockName)
  if (← waitTimeout (← server.recvTask 100) 1000).isNone then throw (.userError "lost")

instance : ToString Unit := ⟨fun _ => "()"⟩
#eval ping IO
#eval IO.println (fuzz (fun _ => ping _) (·.value?.isSome) { network := .hostile }).pretty
```

Simulated hosts are IP addresses; bind sockets, clients too, to different ones to have several
(on Linux, all of 127.0.0.0/8 works in `IO` as well).

- `Config.network` sets delay, loss, duplication, buffer sizes, and whether `recv?` returns arbitrary
  parts of the data. The default is a good network with 1 ms delay; `Network.hostile` is a bad one.
- Inside a simulation, `Network.cut`, `Network.heal` and `Network.setLink` change links as it runs.
- TCP stays reliable: loss and cuts cause delay by retransmission, then a timeout. Errors, half-closed
  connections, resets and backpressure follow Linux: `lake test` runs a list of corner cases on real
  sockets and in the simulator, and compares them.

## Files

`[MonadFS m]` has files, directories, links, locks and `Handle` from `IO.FS`, in the namespace
`Conc.FS`, plus `syncPath`. **Lean has no `fsync`**: `Handle.flush` passes data
to the operating system, which protects it from the end of the process but not from a power failure. In
`IO`, `syncPath` therefore runs the `sync` program of coreutils, on a file or a directory.

In a simulation, a power failure keeps an arbitrary first part of the unsynced writes to each file and of
the unsynced changes to names. To replace a file safely: write a new one, sync it, rename it, sync the
directory. A program that starts has to sync what it finds before relying on it, since its predecessor
may have been killed before it could.

## Hosts

For tests, a simulation can run processes on machines that crash:

```lean
import IOSim
open Conc IOSim Std.Net

def crashTest (σ : Type) : IOSim σ (Option String) := do
  let h : Host σ ← Host.new (.v4 (.ofParts 10 0 0 1))   -- has its own disk and address
  h.start do                                            -- a process, with its own worker pool
    FS.writeFile "new" "data"
    FS.rename "new" "file"                              -- bug: not synced
  sleep 10
  h.powerOff                                            -- or `h.kill`, like `kill -9`
  let found : Promise (IOSim σ) (Option String) ← Promise.new
  h.start do
    found.resolve (← if ← FS.pathExists "file" then some <$> FS.readFile "file" else pure none)
  wait found.result!

#eval IO.println (fuzz crashTest (·.value?.any (· != some ""))).pretty   -- finds an empty file
```

`h.signal .sigterm` sends a signal, `h.setClock` changes the wall clock, `h.setDiskFull` makes writes fail.
Children of a killed process go on, but not after `powerOff`. `kill` closes the sockets of the process as the operating system would; after `powerOff` peers notice
only by timeouts, or by a reset once the machine is back. A process should share no references with its
earlier self, because those survive a crash.

## Example: Raft

[`Examples/Raft.lean`](Examples/Raft.lean) has leader election and log replication over UDP, with its state
on disk. `lake test` runs a cluster in `IO`. [`RaftTests.lean`](RaftTests.lean) runs it in simulations that
kill nodes, cut power and links, and lose messages, and checks that no term has two leaders, that nodes
agree on the log, and that each command takes effect once.

It also checks that classic mistakes are noticed. Some need rare coincidences, which is what
`lake exe raftfuzz [runs] [batch]` is for: forgetting one's vote after a restart shows in about one of 10000
runs, at some milliseconds each. The seed it prints then reproduces the failure in a single run.

## The rest of the system

`[MonadSystem m]` has the standard input and error, environment variables, the wall clock, random bytes,
signals and `Process.exit`, and with `call` what else `Std.Async.System` and `Std.IO.Process` offer: working
directory, user, processors, memory and so on. In a simulation, `Config` says what is typed in, which
variables exist, and what the `Machine` is like. Processes start in the directory `/work`.

`[MonadProcess m]` has child processes with pipes: `Process.spawn`, `output` and `run`. A simulated child is
itself a program over these classes, which in `IO` would be the `main` of an executable:

```lean
import IOSim
open Conc IOSim

/-- Prints its input in capitals. -/
def upper (m : Type → Type) [MonadConc m] [MonadSystem m] : m UInt32 := do
  while true do
    let line ← readLine
    if line.isEmpty then break
    print line.toUpper
  return 0

def ask (m : Type → Type) [MonadConc m] [MonadFS m] [MonadProcess m] : m String := do
  let child ← Process.spawn { cmd := "upper", stdin := .piped, stdout := .piped }
  child.stdin.putStr "hello\n"
  child.stdin.flush
  child.stdout.getLine

#eval toString (runSim (config := { programs := [("upper", .ofMain fun _ _ => upper _)] })
  fun _ => ask _).outcome   -- deadlock: `upper` has to call `flushStdout`
```

A process has its own threads, workers, sockets and streams. Output to a pipe is held back until it is
flushed, pipes hold 65536 bytes, and exit codes are those of Linux. To let a child see the end of its
input, use `child.closeStdin`, which returns the child without it; there is no `takeStdin`.

## Porting a program

| `IO` | `MonadConc m` |
| --- | --- |
| `IO.Ref α`, `IO.mkRef`, `r.get/set/modify/modifyGet/swap` | `Ref m α`, `mkRef`, the same |
| `IO.asTask`, `mapTask`, `bindTask`, `wait`, `waitAny`, `hasFinished` | the same without `IO.`; also `waitOk` |
| `Task α` | `Conc.Task m α` |
| `IO.cancel`, `IO.checkCanceled` | the same without `IO.` |
| `IO.Promise α` | `Promise m α` |
| `Std.BaseMutex`, `Condvar`, `Mutex α`, `AtomicT α n` | `BaseMutex m`, `Condvar m`, `Mutex m α`, `AtomicT α m` |
| `Std.SharedMutex α`, `RecursiveMutex α` | `SharedMutex m α`, `RecursiveMutex m α` |
| `Std.CloseableChannel α`, `Channel α`, `ch.sync` | `CloseableChannel m α`, `Channel m α`, the same |
| `Std.Semaphore`, `Barrier`, `Notify`, `Broadcast α` | `Semaphore m`, `Barrier m`, `Notify m`, `Broadcast m α` |
| `Std.CancellationToken`, `CancellationContext` | `CancellationToken m`, `CancellationContext m` |
| `Std.Async.Async α`, `ContextAsync α` | `Async m α`, `ContextT (Async m) α` |
| `Std.Async.Selector α`, `Selectable.one` | `Selector m α`, the same |
| `Std.Async.Sleep`, `Interval`, `Watchdog` | `Sleep m`, `Interval m`, `Watchdog m`; create them with `new` |
| `Std.Async.TCP`, `UDP`, `DNS`, `Signal.Waiter` | `TCP.Socket`, `UDP.Socket`, `DNS`, `Signal.Waiter m` |
| `Std.Async.System.getHostName`, `Std.IO.Process.setCwd`, ... | `call .getHostName`, `call (.setCwd path)`, ... |
| `IO.FS.*`, `IO.getEnv`, `IO.print`, `(← IO.getStdin).getLine` | `FS.*`, `getEnv`, `print`, `readLine` |
| `IO.Process.spawn`, `output`, `run`, `exit` | `Process.spawn`, the same |
| `IO.sleep`, `monoMsNow`, `monoNanosNow`, `rand`, `println` | the same without `IO.` |

Code written directly in `IO` has to be generalised first; it cannot be simulated as it is.

## Limits

- Pure tasks (`Task.spawn`, `Task.get`, `Task.map`) run outside any monad, so no simulation can see them. Use
  `Conc.Task.spawn`, which returns the task in `m`, and `wait`; a `Conc.Task` can be mapped with `<$>`.
- Not covered: `(sync := true)`, and errors other than `IO.Error` in `Async`.
- In `IO`, the primitives and `CloseableChannel` are those of Lean. `Async`, selectors, and the other
  structures of `Std.Sync` are ports of the algorithms in `Std`.
- Dropping the last reference to a task or promise has no effect in a simulation. In reality it
  cancels the task, or makes the promise's `result?` be `none`.
- Condition variables never wake spuriously, and `notifyOne` wakes the thread that waited longest.
- A simulated machine always has the same free memory, and processes use no resources.
- A process that writes to a pipe whose reader has merely been
  dropped blocks once it is full; in reality it gets an error.
- Computation takes no simulated time, and one that diverges between two effects hangs the simulation.
- Network: links are symmetric and have unlimited bandwidth, there is no multicast or keep-alive,
  and unknown addresses refuse connections rather than being unreachable.
- Files: there are no symbolic links, permissions, or errors other than a full disk. `syncPath` takes 1 to
  10 ms; other file operations take no time. Handles are not flushed or unlocked when
  dropped, unlike in reality.
- `explore` treats all files of a host as one thing, and likewise everything about processes and pipes, so
  programs that use them have more schedules than necessary.

## Layout

- The interface: `Classes`, `Select`, `ChannelClasses`, `NetClasses`, `FSClasses`, `SystemClasses`,
  `ProcessClasses`.
- On top of it: `Async`, `Lifted` (the other classes for `Async`), `Sync` (`Std.Sync`), `Timer`.
- `RealIO` and `StdBridge`: the `IO` instances.
- The simulator: `Core` and `Instances` (the monad), `Network`, `Disk` and `Process` (the models), `Run` (the
  scheduler), `Explore`.

`lake build` checks the simulation tests, `lake test` runs the same programs in `IO`.
Tested with Lean 4.37.0-rc2 and a 4.38 development version, on Linux.

## License

[MIT](LICENSE), except for the files that say otherwise at the top. Those are adapted from Lean's
`Init` and `Std`, Copyright Lean FRO, LLC and Microsoft Corporation, and under the
[Apache License 2.0](LICENSES/Apache-2.0.txt).
