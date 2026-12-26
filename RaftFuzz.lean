import RaftTests

/-! `lake exe raftfuzz [runs] [batch]`: look for failures of Raft, with and without mistakes. -/

open Raft

def main (args : List String) : IO Unit := do
  let arg (i default : Nat) := (args[i]?.bind String.toNat?).getD default
  let (runs, batch) := (arg 0 1000, arg 1 20)
  for mistake in [Mistake.none, .forgetVote, .voteForAnyone, .commitOldTerm, .noSync] do
    let result := match RaftTests.check mistake runs batch with
      | .passed n _ => s!"passed {n} runs"
      | .failed n r => s!"failed with seed {r.seed}, after {n} runs, {r.schedule.length} deviations left: {r.outcome}"
    IO.println s!"{repr mistake}: {result}"
