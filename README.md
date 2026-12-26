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

`explore` tries all schedules with few deviations from round robin. `fuzz` tries random ones, each with
its own seed for `rand` and the network; replay a counterexample with its `seed` and `schedule`.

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

## Porting a program

| `IO` | `MonadConc m` |
| --- | --- |
| `IO.Ref α`, `IO.mkRef`, `r.get/set/modify/modifyGet/swap` | `Ref m α`, `mkRef`, the same |
| `IO.asTask`, `mapTask`, `bindTask`, `wait`, `waitAny`, `hasFinished` | the same without `IO.`; also `waitOk` |
| `Task α` | `Conc.Task m α` |
| `IO.cancel`, `IO.checkCanceled` | the same without `IO.` |
| `IO.Promise α` | `Promise m α` |
| `Std.BaseMutex`, `Condvar`, `Mutex α`, `AtomicT α n` | `BaseMutex m`, `Condvar m`, `Mutex m α`, `AtomicT α m` |
| `Std.CloseableChannel α`, `ch.sync` | `CloseableChannel m α`, `ch.sync` |
| `Std.Semaphore`, `Std.CancellationToken` | `Semaphore m`, `CancellationToken m` |
| `IO.sleep`, `monoMsNow`, `monoNanosNow`, `rand`, `println` | the same without `IO.` |

Code written directly in `IO` has to be generalised first; it cannot be simulated as it is.

## Limits

- Not covered: pure tasks (`Task.spawn`, `Task.get`), `(sync := true)`, `getTaskState`, `Std.Async`
  (selectors, signals, DNS, and its monads; sockets have their own interface), `Std.Channel`, `Broadcast`, `Barrier`, `Notify`, `SharedMutex`,
  `RecursiveMutex`, files and processes.
- Dropping the last reference to a task or promise has no effect in a simulation. In reality it
  cancels the task, or makes the promise's `result?` be `none`.
- Condition variables never wake spuriously, and `notifyOne` wakes the thread that waited longest.
- Computation takes no simulated time, and one that diverges between two effects hangs the simulation.
- Network: links are symmetric and have unlimited bandwidth, there is no multicast, keep-alive or crash
  of a host, and unknown addresses refuse connections rather than being unreachable. `explore` varies
  the order of threads, not what the network does; use `fuzz` for that.
- `explore` does not recognise equivalent schedules, unlike Haskell's `IOSimPOR`.

## Layout

`Classes` and `NetClasses` (the interface), `RealIO` (its `IO` instance), `Core` and `Instances` (its `IOSim` instance),
`Sync` (algorithms of `Std.Sync` over the interface), `Network` (the model of
TCP and UDP), `Run` (the scheduler), `Explore`.
`lake build` checks the simulation tests, `lake test` runs the same programs in `IO`.
