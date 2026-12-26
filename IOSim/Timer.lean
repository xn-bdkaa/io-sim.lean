/-
Adapted from Std/Async/Timer.lean and Std/Async/Watchdog.lean of Lean 4 (https://github.com/leanprover/lean4),
Copyright (c) 2024-2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Henrik Böving, Sofia Rodrigues

Changed to work over the classes of this library instead of `IO`. The timers, which are part of libuv
there, are new.
-/

import IOSim.Sync

/-! # Timers that can be changed while they run -/

namespace Conc
variable {m : Type → Type} [MonadConc m]

private inductive TimerPhase where
  | initial
  | running
  | finished
  deriving BEq

private structure TimerState (m : Type → Type) [MonadConc m] where
  phase : TimerPhase := .initial
  /-- Of what `wait` or `tick` has returned last. -/
  promise : Option (Promise m (Except IO.Error Unit)) := none
  /-- Timers cannot be stopped, but the end of those started for an earlier round is ignored. -/
  round : Nat := 0
  /-- When an interval has started, by `monoMsNow`. -/
  start : Nat := 0
  /-- The number of the tick that was promised last. -/
  tick : Nat := 0

private def stopped : IO.Error := .userError "the promise linked to the Async was dropped"

/-- After `ms`, if it is still the same round, finish it. -/
private def startTimer (state : Mutex m (TimerState m)) (round ms : Nat) (after : TimerPhase) : m Unit := do
  chainTask (← sleepTask ms.toUInt32) fun _ => do
    let promise ← state.atomically do
      let st ← get
      if st.phase != .running || st.round != round then return none
      set { st with phase := after }
      return st.promise
    if let some p := promise then p.resolve (.ok ())

/-- Waits once, and can be started anew while it does. -/
structure Sleep (m : Type → Type) [MonadConc m] where
  private mk ::
  private ms : Nat
  private state : Mutex m (TimerState m)

namespace Sleep

/-- Does not start the timer yet. -/
def new (ms : Nat) : m (Sleep m) := return ⟨ms, ← Mutex.new {}⟩

/-- Start the timer if it has not been started. The task finishes with it, and fails if it is stopped
before. -/
def waitTask (s : Sleep m) : m (Conc.Task m (Except IO.Error Unit)) := s.state.atomically do
  let st ← get
  if let some p := st.promise then return p.result!
  let p : Promise m (Except IO.Error Unit) ← (Promise.new : m _)
  set { st with phase := .running, promise := some p, round := st.round + 1 }
  (startTimer s.state (st.round + 1) s.ms .finished : m Unit)
  return p.result!

def wait (s : Sleep m) : m Unit := do waitOk (← s.waitTask)

/-- Count from now, if the timer is running. -/
def reset (s : Sleep m) : m Unit := s.state.atomically do
  let st ← get
  if st.phase == .running then
    set { st with round := st.round + 1 }
    (startTimer s.state (st.round + 1) s.ms .finished : m Unit)

private def end_ (s : Sleep m) (after : TimerPhase) : m Unit := do
  let promise ← s.state.atomically do
    let st ← get
    if st.phase != .running then return none
    set { st with phase := after, promise := if after == TimerPhase.initial then none else st.promise }
    return st.promise
  if let some p := promise then p.resolve (.error stopped)

/-- Whoever waits for the timer fails, if it is running. -/
def stop (s : Sleep m) : m Unit := s.end_ .finished

/-- Every select starts the timer anew, unless it has finished. -/
def selector (s : Sleep m) : Selector m Unit where
  tryFn := do
    if ← hasFinished (← s.waitTask) then return some ()
    s.end_ .initial
    return none
  registerFn w := do
    chainTask (← s.waitTask) fun
      | .ok _ => w.race (pure ()) (·.resolve (.ok ()))
      | .error _ => pure ()
  unregisterFn := s.end_ .initial

end Sleep

/-- Ticks at multiples of a duration since the first one. -/
structure Interval (m : Type → Type) [MonadConc m] where
  private mk ::
  private ms : Nat
  private state : Mutex m (TimerState m)

namespace Interval

/-- Does not start the clock yet. -/
def new (ms : Nat) (_ : 0 < ms := by decide) : m (Interval m) := return ⟨ms, ← Mutex.new {}⟩

/-- The first tick comes at once and starts the clock, and each later one at the next multiple of the
duration. Ticks that nobody waited for are left out. While one has not come yet, this is the same one
again. The task fails if the interval is stopped. -/
def tickTask (i : Interval m) : m (Conc.Task m (Except IO.Error Unit)) := do
  let now ← monoMsNow
  i.state.atomically do
    let st ← get
    let p : Promise m (Except IO.Error Unit) ← (Promise.new : m _)
    match st.phase, st.promise with
    | .initial, _ =>
      set { st with phase := .running, start := now }
      return Conc.Task.pure (.ok ())
    | .finished, _ => return Conc.Task.pure (.error stopped)
    | .running, some p =>
      if !(← (p.isResolved : m Bool)) then return p.result!
    | .running, none => pure ()
    -- The last tick may have come a little early, and must not come again then.
    let tick := max ((now - st.start) / i.ms) st.tick + 1
    set { st with promise := some p, round := st.round + 1, tick }
    (startTimer i.state (st.round + 1) (st.start + tick * i.ms - now) .running : m Unit)
    return p.result!

def tick (i : Interval m) : m Unit := do waitOk (← i.tickTask)

/-- Count from now, if the clock has started. -/
def reset (i : Interval m) : m Unit := do
  let now ← monoMsNow
  i.state.atomically do
    let st ← get
    if st.phase == .running then
      let pending ← match st.promise with
        | some p => pure !(← (p.isResolved : m Bool))
        | none => pure false
      set { st with start := now, round := st.round + 1, tick := if pending then 1 else 0 }
      if pending then (startTimer i.state (st.round + 1) i.ms .running : m Unit)

/-- Whoever waits for a tick fails, and so does every later `tick`. -/
def stop (i : Interval m) : m Unit := do
  let promise ← i.state.atomically do
    let st ← get
    if st.phase != .running then return none
    set { st with phase := .finished }
    return st.promise
  if let some p := promise then p.resolve (.error stopped)

end Interval

/-! ## Watchdog -/

namespace Watchdog

private structure State where
  /-- Whether a timed wait is in progress. -/
  waiting : Bool := false
  /-- When it expires, by `monoMsNow`. -/
  deadline : Nat := 0
  /-- Whether a wait has outlived its deadline. This is final. -/
  fired : Bool := false
  /-- The deadline that the timer is set for, if it is set. -/
  scheduled : Option Nat := none
  /-- Counts the calls that arm or end a wait. -/
  epoch : Nat := 0

private inductive Step where
  | stop | fire | park
  | sleep (ms : Nat)

private def State.next (now : Nat) (s : State) : Step × State :=
  if s.fired then (.stop, s)
  else if s.waiting then
    if now ≥ s.deadline then
      (.fire, { s with fired := true, waiting := false, scheduled := none })
    else (.sleep (s.deadline - now), { s with scheduled := some s.deadline })
  else (.park, { s with scheduled := none })

end Watchdog

/-- Enforces deadlines on a sequence of waits, each of which starts with `arm` and ends with `disarm`. If
one takes too long, the context is cancelled with `.deadline`, and the watchdog stops. Cancel the context
when the watchdog is no longer needed. -/
structure Watchdog (m : Type → Type) [MonadConc m] where
  private mk ::
  private ctx : CancellationContext m
  private state : Ref m Watchdog.State
  /-- Resolved to make the watchdog look at the state again. -/
  private wake : Ref m (Promise m Unit)

namespace Watchdog

private partial def round (w : Watchdog m) : m Unit := do
  -- Whoever changes the state after this has read it finds this promise.
  let wake : Promise m Unit ← Promise.new
  w.wake.set wake
  if ← w.ctx.isCancelled then return
  let now ← monoMsNow
  match ← w.state.modifyGet (·.next now) with
  | .stop => return
  | .fire => w.ctx.cancel .deadline
  | .park => chainTask wake.result! fun _ => w.round
  | .sleep ms =>
    chainTask (← sleepTask ms.toUInt32) fun _ => wake.resolve ()
    chainTask wake.result! fun _ => w.round

def new (ctx : CancellationContext m) : m (Watchdog m) := do
  let w : Watchdog m := { ctx, state := ← mkRef {}, wake := ← mkRef (← Promise.new) }
  chainTask (← ctx.done) fun _ => do (← w.wake.get).resolve ()
  w.round
  return w

private def armIf (w : Watchdog m) (epoch : Option Nat) (deadline : Nat) : m Unit := do
  let wake ← w.state.modifyGet fun s =>
    if s.fired || epoch.any (· != s.epoch) then (false, s)
    -- If the timer is set for an earlier time, the watchdog will see the new deadline then.
    else (s.scheduled.all (deadline < ·), { s with waiting := true, deadline, epoch := s.epoch + 1 })
  if wake then (← w.wake.get).resolve ()

/-- Start a wait that has to end by this time of `monoMsNow`, or change its deadline. -/
def armUntil (w : Watchdog m) (deadline : Nat) : m Unit := w.armIf none deadline

/-- Start a wait that has to end within this time, or change its deadline. -/
def arm (w : Watchdog m) (ms : Nat) : m Unit := do w.armUntil ((← monoMsNow) + ms)

/-- Start a wait that has to end within this time after the task has finished. -/
def armAfter (w : Watchdog m) (task : Conc.Task m α) (ms : Nat) : m Unit := do
  let epoch ← w.state.modifyGet fun s =>
    if s.fired then (s.epoch, s)
    else (s.epoch + 1, { s with waiting := false, epoch := s.epoch + 1 })
  chainTask task fun _ => do w.armIf (some epoch) ((← monoMsNow) + ms)

private def settle (w : Watchdog m) : m Bool := do
  w.ctx.cancel .deadline
  return (← w.ctx.getCancellationReason) == some .deadline

/-- End the wait. Returns whether it took too long, unless the context was cancelled for another reason
before. -/
def disarm (w : Watchdog m) : m Bool := do
  let now ← monoMsNow
  let late ← w.state.modifyGet fun s =>
    if s.fired then (true, s)
    else if s.waiting && now ≥ s.deadline then
      (true, { s with fired := true, waiting := false, scheduled := none })
    else (false, { s with waiting := false, epoch := s.epoch + 1 })
  if late then w.settle else return false

/-- Whether some wait took too long, as for `disarm`. -/
def hasFired (w : Watchdog m) : m Bool := do
  if (← w.state.get).fired then w.settle else return false

end Watchdog
end Conc
