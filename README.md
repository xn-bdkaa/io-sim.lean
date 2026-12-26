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

`explore` tries all schedules with few deviations from round robin; `fuzz` tries random ones.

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
  (selectors, sockets, signals), `Std.Channel`, `Broadcast`, `Barrier`, `Notify`, `SharedMutex`,
  `RecursiveMutex`, files and processes.
- Dropping the last reference to a task or promise has no effect in a simulation. In reality it
  cancels the task, or makes the promise's `result?` be `none`.
- Condition variables never wake spuriously, and `notifyOne` wakes the thread that waited longest.
- Computation takes no simulated time, and one that diverges between two effects hangs the simulation.
- `explore` does not recognise equivalent schedules, unlike Haskell's `IOSimPOR`.

## Layout

`Classes` (the interface), `RealIO` (its `IO` instance), `Core` and `Instances` (its `IOSim` instance),
`Sync` (algorithms of `Std.Sync` over the interface), `Run` (the scheduler), `Explore`.
`lake build` checks the simulation tests, `lake test` runs the same programs in `IO`.
