import ExploreTests

/-! `lake exe exploretest [programs] [seed]`: compare `explore` with trying every schedule. -/

open ExploreTests

def main (args : List String) : IO UInt32 := do
  let arg (i default : Nat) := (args[i]?.bind String.toNat?).getD default
  let (count, first) := (arg 0 1000, arg 1 0)
  let mut failures := 0
  for (tasks, actions, workers) in [(2, 2, none), (2, 3, none), (3, 1, none), (3, 2, none), (4, 1, none),
      (2, 3, some 1), (3, 2, some 2)] do
    let mut (compared, reduced, all, found) := (0, 0, 0, 0)
    for seed in [first:first + count] do
      match compare (randomProgram tasks actions seed) { workers } 60000 with
      | .tooLarge => pure ()
      | .same o k n =>
        found := found + o
        compared := compared + 1; reduced := reduced + k; all := all + n
      | .different missing extra =>
        compared := compared + 1
        failures := failures + 1
        if failures ≤ 5 then
          IO.println s!"FAIL seed {seed}: {repr (randomProgram tasks actions seed)}\n  missing: {missing.take 3}\n  extra: {extra.take 3}"
    IO.println s!"{tasks} tasks, {actions} actions, workers {workers}: {compared} programs compared, {found} outcomes, {reduced} schedules instead of {all}"
  IO.println s!"{failures} failures"
  return if failures == 0 then 0 else 1
