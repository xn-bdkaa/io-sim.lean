import IOSim.Run

/-!
# Checking a property under many schedules

`explore` is systematic: it visits every schedule that deviates from round robin at most
`maxDeviations` times, fewest first, so a counterexample is as simple as possible. `fuzz` picks
schedules at random, which suits programs too large for `explore`.
-/

namespace IOSim
open Internal

inductive Coverage where
  /-- Every schedule was checked. -/
  | exhaustive
  /-- There are schedules with more deviations, or a limit was reached. -/
  | incomplete
  deriving Repr, BEq

inductive ExploreResult (α : Type) where
  | passed (schedules : Nat) (coverage : Coverage)
  | failed (schedules : Nat) (counterexample : SimResult α)
  deriving Inhabited

namespace ExploreResult

def isPassed : ExploreResult α → Bool
  | .passed .. => true
  | .failed .. => false

def counterexample? : ExploreResult α → Option (SimResult α)
  | .passed .. => none
  | .failed _ r => some r

def pretty [ToString α] : ExploreResult α → String
  | .passed n .exhaustive => s!"passed all {n} schedules"
  | .passed n .incomplete => s!"passed {n} schedules, but there are more"
  | .failed n r => s!"failed after {n} schedules, with seed {r.seed} and schedule {r.schedule}:\n{r.pretty}"

end ExploreResult

/-- A branch still to be explored. -/
private structure Branch where
  state : State
  /-- Deviations this branch must still make. -/
  budget : Nat
  steps : Nat

/-- Check `prop` on every schedule with at most `maxDeviations` deviations. Equivalent schedules
are not recognised as such, so the number of schedules grows quickly. -/
partial def explore (main : ∀ σ, IOSim σ α) (prop : SimResult α → Bool) (config : Config := {})
    (maxDeviations : Nat := 3) (maxSchedules : Nat := 10000) : ExploreResult α :=
  level 0 0
where
  /-- Check the schedules with exactly `d` deviations. -/
  level (d count : Nat) : ExploreResult α :=
    go d [{ state := .init main config, budget := d, steps := config.maxSteps }] count false
  /-- `more`: some branch could have deviated again but had no budget left. -/
  go (d : Nat) (todo : List Branch) (count : Nat) (more : Bool) : ExploreResult α :=
    match todo with
    | [] =>
      if !more then .passed count .exhaustive
      else if d < maxDeviations then level (d + 1) count
      else .passed count .incomplete
    | b :: todo =>
      let leaf (r : SimResult α) :=
        -- Schedules with fewer deviations were checked at an earlier level.
        if b.budget != 0 then go d todo count more
        else if !prop r then .failed (count + 1) r
        else if count + 1 ≥ maxSchedules && (more || !todo.isEmpty) then
          .passed (count + 1) .incomplete
        else go d todo (count + 1) more
      if b.steps == 0 then leaf (b.state.result α .outOfSteps) else
      let steps := b.steps - 1
      match b.state.step with
      | .more state => go d ({ b with state, steps } :: todo) count more
      | .halt o s => leaf (s.result α o)
      | .choose s =>
        let next := { b with state := s.pick 0, steps }
        if b.budget == 0 then go d (next :: todo) count true else
        let others := (List.range (s.runq.length - 1)).map fun i =>
          { state := s.pick (i + 1), budget := b.budget - 1, steps }
        go d (next :: others ++ todo) count more

/-- Check `prop` on `runs` random schedules. Each run also has its own `Config.seed`, starting from
the one given, so `rand` and the network vary too. To replay a counterexample, pass its `seed` and
`schedule` to `runSim`. -/
def fuzz (main : ∀ σ, IOSim σ α) (prop : SimResult α → Bool) (config : Config := {})
    (runs : Nat := 1000) : ExploreResult α :=
  go runs config.seed
where
  go : Nat → Nat → ExploreResult α
    | 0, _ => .passed runs .incomplete
    | n + 1, seed =>
      let r := runWith (fun gen s => randNat gen 0 (s.runq.length - 1)) α
        config.maxSteps (mkStdGen seed) (.init main { config with seed })
      if prop r then go n (seed + 1) else .failed (runs - n) r

end IOSim
