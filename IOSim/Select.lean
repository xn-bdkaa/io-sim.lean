/-
Adapted from Std/Async/Select.lean and Std/Async/Timer.lean of Lean 4 (https://github.com/leanprover/lean4),
Copyright (c) 2024-2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Henrik Böving

Changed to work over the classes of this library instead of `IO`, and rewritten in part.
-/

import IOSim.Classes

/-!
# Waiting for one of several events

The selectors of `Std.Async`, over any `MonadConc`. The leaves (channels, sockets, ...) are found
with the thing they wait for.
-/

namespace Conc

/-- Decides which event wins, see `race`. -/
structure Waiter (m : Type → Type) [MonadConc m] (α : Type) where
  finished : Ref m Bool
  promise : Promise m (Except IO.Error α)

/-- A source of events. -/
structure Selector (m : Type → Type) [MonadConc m] (α : Type) where
  /-- The next event, if there is one already. -/
  tryFn : m (Option α)
  /-- Have the waiter race once there is an event. Only if it wins may the event be consumed. -/
  registerFn : Waiter m α → m Unit
  /-- Called once some selector has won. Forget the waiters that have finished. -/
  unregisterFn : m Unit

/-- A source of events, and what to do with one. -/
structure Selectable (m : Type → Type) [MonadConc m] (α : Type) where
  case ::
  {β : Type}
  selector : Selector m β
  cont : β → m α

variable {m : Type → Type} [MonadConc m]

namespace Waiter

def withPromise (w : Waiter m α) (promise : Promise m (Except IO.Error β)) : Waiter m β :=
  { finished := w.finished, promise }

/-- Finish the waiter. The first to do so runs `win`, which has to resolve the promise. -/
def race {n : Type → Type} [Monad n] [MonadLiftT m n] (w : Waiter m α) (lose : n β)
    (win : Promise m (Except IO.Error α) → n β) : n β := do
  let first ← (w.finished.modifyGet fun s => (!s, true) : m Bool)
  if first then win w.promise else lose

def checkFinished (w : Waiter m α) : m Bool := w.finished.get

end Waiter

private def shuffle (xs : Array α) : m (Array α) := do
  let mut order := Array.range xs.size
  for i in [0:xs.size - 1] do order := order.swapIfInBounds i (← rand i (xs.size - 1))
  return order.filterMap (xs[·]?)

namespace Selectable

/-- Treat several selectables as one selector. -/
def combine (selectables : Array (Selectable m α)) : m (Selector m α) := do
  -- Promises that will never be resolved because someone else has won. `Std` relies on them
  -- being dropped, which a simulation cannot see.
  let open_ : Ref m (List (m Bool × m Unit)) ← mkRef []
  return {
    tryFn := do
      for i in ← shuffle (Array.range selectables.size) do
        let some s := selectables[i]? | continue
        if let some a ← s.selector.tryFn then return some (← s.cont a)
      return none
    registerFn := fun waiter => do
      for i in ← shuffle (Array.range selectables.size) do
        let some s := selectables[i]? | continue
        if ← waiter.checkFinished then return
        let p : Promise m (Except IO.Error s.β) ← Promise.new
        try s.selector.registerFn (waiter.withPromise p)
        catch e =>
          waiter.race (n := m) (pure ()) (·.resolve (.error e))
          return
        open_.modify ((waiter.checkFinished, p.resolve (.error (.userError "not selected"))) :: ·)
        chainTask p.result! fun r => do
          let r ← try .ok <$> (do s.cont (← MonadExcept.ofExcept r)) catch e => pure (.error e)
          waiter.promise.resolve r
    unregisterFn := do
      for s in selectables do
        try s.selector.unregisterFn catch _ => pure ()
      let mut rest := []
      for (finished, drop) in ← open_.swap [] do
        if ← finished then drop else rest := (finished, drop) :: rest
      open_.modify (rest ++ ·)
  }

/-- Wait for the first event, chosen at random among those that are there already, and handle it.
No event of the others is lost. -/
def one (selectables : Array (Selectable m α)) : m α := do
  if selectables.isEmpty then
    throw (.userError "Selectable.one requires at least one Selectable")
  let s ← combine selectables
  if let some a ← s.tryFn then return a
  let promise : Promise m (Except IO.Error α) ← Promise.new
  try
    s.registerFn { finished := ← mkRef false, promise }
    MonadExcept.ofExcept (← wait promise.result!)
  finally s.unregisterFn

/-- Handle an event if there is one already. -/
def tryOne (selectables : Array (Selectable m α)) : m (Option α) := do
  if selectables.isEmpty then
    throw (.userError "Selectable.tryOne requires at least one Selectable")
  (← combine selectables).tryFn

end Selectable

/-- An event after this time, counted anew for every select. -/
def Selector.sleep (ms : UInt32) : Selector m Unit where
  tryFn := return if ms == 0 then some () else none
  registerFn w := do
    chainTask (← sleepTask ms) fun _ => w.race (pure ()) (·.resolve (.ok ()))
  unregisterFn := pure ()

end Conc
