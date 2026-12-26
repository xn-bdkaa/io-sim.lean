import Std.Data.TreeMap
import IOSim.Run

/-!
# Checking a property under many schedules

* `explore` checks all schedules, up to the order of steps that have nothing to do with each other.
* `fuzz` checks random ones, which suits programs that are too large for that. It also varies the
  random numbers of the program and the network.
* `exploreNear` checks the schedules that differ least from round robin.

Properties should depend on the outcome and on what has been printed, but not on the order in which
other events appear in the trace, nor on the numbers of threads and cells.
-/

namespace IOSim
open Internal

inductive Coverage where
  /-- Every schedule was checked. -/
  | exhaustive
  /-- There are more schedules. -/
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

def isExhaustive : ExploreResult α → Bool
  | .passed _ .exhaustive => true
  | _ => false

def counterexample? : ExploreResult α → Option (SimResult α)
  | .passed .. => none
  | .failed _ r => some r

def pretty [ToString α] : ExploreResult α → String
  | .passed n .exhaustive => s!"passed all {n} schedules"
  | .passed n .incomplete => s!"passed {n} schedules, but there are more"
  | .failed n r =>
    s!"failed after {n} schedules, with seed {r.seed} and schedule {r.schedule}:\n{r.pretty}"

end ExploreResult

/-- Look for a simpler schedule that violates `prop` as well, by leaving out deviations from round
robin: first many at once, then fewer. -/
partial def simplify (main : ∀ σ, IOSim σ α) (prop : SimResult α → Bool) (config : Config)
    (r : SimResult α) (attempts : Nat := 100) : SimResult α :=
  go r (r.schedule.length / 2 |> max 1) 0 attempts
where
  go (r : SimResult α) (chunk start attempts : Nat) : SimResult α :=
    if attempts == 0 then r
    else if start ≥ r.schedule.length then
      if chunk ≤ 1 then r else go r (chunk / 2) 0 attempts
    else
      let schedule := r.schedule.take start ++ r.schedule.drop (start + chunk)
      let r' := runSim main { config with seed := r.seed } schedule
      if !prop r' && r'.schedule.length < r.schedule.length then go r' chunk start (attempts - 1)
      else go r chunk (start + chunk) (attempts - 1)

/-! ## All schedules

This is dynamic partial-order reduction with source sets and sleep sets (Abdulla et al., 2014). It runs one
schedule to the end. Where two steps in it conflict and could have come in the other order, it goes
back to the first of them and tries that. What it can leave out depends on what steps say that they
have used, see `Access`; `ExploreTests` compares the results with those of really trying everything.
-/

/-- Where a thread has got to, from one scheduling decision to the next one. -/
private inductive Next where
  | state (s : State) (steps : Nat)
  | halt (o : Outcome Any) (s : State)

/-- Run a thread, and what follows from that, until another decision is due. -/
private def runThread (s : State) : (steps : Nat) → Next
  | 0 => .halt .outOfSteps s
  | n + 1 =>
    if s.current.isNone && s.settle?.isNone then .state s (n + 1) else
    match s.step with
    | .more s => runThread s n
    | .halt o s => .halt o s
    | .choose s => .state s n

/-- A step of a thread on the path that is being explored. -/
private structure Taken where
  thread : Nat
  accesses : List Access
  /-- The earlier steps on the path that have to come before it, as a set of bits: those of the same
  thread, those it conflicts with, those that made it possible, and so on. -/
  before : Nat

/-- A scheduling decision on the path. -/
private structure Node where
  state : State
  steps : Nat
  /-- Threads that were tried here, or at an earlier decision, and whose step would still be the same:
  what begins with it has been covered. -/
  sleeping : List Taken
  /-- Threads to be tried here. -/
  todo : List Nat
  /-- For each thread, the steps that have to come before its next one. -/
  clocks : Std.TreeMap Nat Nat
  /-- The step that is being explored. -/
  taken : Option Taken := none
  /-- It makes no difference whether this step comes now or later. -/
  harmless : Bool := false

/-- True of a step that has not used anything, or only looked at something and now waits for that to
change, which it would find out later just as well. -/
private def isHarmless (thread : Nat) (accesses : List Access) : Next → Bool
  | .halt .. => false
  | .state s _ =>
    let waits := match s.threads[thread]?.map (·.status) with
      | some (.blocked ..) | some (.after _) => true
      | _ => false
    accesses.isEmpty || (waits && accesses.all (!·.write))

private def bit (i : Nat) : Nat := 1 <<< i

/-- After a step of `thread`, see to it that it is also tried before those earlier steps that it conflicts
with, unless they have to come first. `before` are the steps that have to come before it for other
reasons, `after` also those that it conflicts with. -/
private def handleRaces (path : Array Node) (time thread : Nat) (accesses : List Access)
    (before after : Nat) (limited : Bool) : Array Node :=
  if accesses.isEmpty then path else
  (List.range path.size).foldl (init := path) fun path i =>
    match path[i]? with
    | none => path
    | some node => match node.taken with
      | none => path
      | some e =>
        -- Time does not advance while a thread can run, so steps at different times keep their order.
        if node.harmless || node.state.time != time || e.thread == thread || before.testBit i ||
          !conflict e.accesses accesses then path
        else
          let runnable := node.state.runq
          -- What could come instead of step `i`: the later steps that do not depend on it, then this one.
          -- Find the threads that could begin with that.
          let (steps, first) := (List.range' (i + 1) (path.size - i - 1)).foldl (init := (0, []))
            fun (steps, first) k => match path[k]?.bind (·.taken) with
              | some x =>
                if x.before.testBit i then (steps, first)
                else (steps ||| bit k, if x.before &&& steps == 0 then x.thread :: first else first)
              | none => (steps, first)
          let first := if after &&& steps == 0 then thread :: first else first
          -- One of them is enough, and it may have been tried already.
          let covered t := e.thread == t || node.todo.contains t || node.sleeping.any (·.thread == t)
          let add :=
            if limited || !first.all runnable.contains then runnable
            else if first.any covered then []
            else first.take 1
          path.set! i { node with todo := node.todo ++ add.filter (!node.todo.contains ·) }

/-- Check `prop` on all schedules of `main`, except that of those that only differ in the order of
independent steps, one is enough. Gives up after `maxSchedules`. A counterexample is simplified. -/
partial def explore (main : ∀ σ, IOSim σ α) (prop : SimResult α → Bool) (config : Config := {})
    (maxSchedules : Nat := 10000) : ExploreResult α :=
  go #[node (.init main config) config.maxSteps [] {}] 0
where
  node (state : State) (steps : Nat) (sleeping : List Taken) (clocks : Std.TreeMap Nat Nat) : Node :=
    let awake := state.runq.filter fun t => !sleeping.any (·.thread == t)
    { state, steps, sleeping, clocks, todo := awake.take 1 }
  /-- Leave the last decision. The step that led there has been covered. -/
  back (path : Array Node) : Array Node :=
    let path := path.pop
    path.modify (path.size - 1) fun n => { n with
      taken := none, sleeping := n.taken.toList ++ n.sleeping }
  go (path : Array Node) (count : Nat) : ExploreResult α :=
    match path.back? with
    | none => .passed count .exhaustive
    | some n =>
      let last := path.size - 1
      let limited := config.workers.isSome
      match n.todo with
      | [] => go (back path) count
      | t :: todo =>
        if n.sleeping.any (·.thread == t) then go (path.set! last { n with todo }) count else
        let i := (n.state.runq.idxOf? t).getD 0
        let s : State := { n.state with accesses := some [] }
        let s := if s.runq.length ≤ 1 then { s with current := s.runq.head?, runq := [] } else s.pick i
        let next := runThread s n.steps
        let (s, ended) := match next with
          | .state s _ => (s, false)
          | .halt (.deadlock _) s => (s, false)
          | .halt _ s => (s, true)
        let accesses := (s.accesses.getD []).eraseDups
        -- What has been printed until the end matters.
        let accesses := if ended then { resource := .console, write := true } :: accesses else accesses
        let own := (n.clocks[t]?).getD 0
        let before := (List.range last).foldl (init := own) fun before i =>
          match path[i]?.bind (·.taken) with
          | some e =>
            if !before.testBit i && conflict e.accesses accesses then before ||| e.before ||| bit i
            else before
          | none => before
        let path := handleRaces path n.state.time t accesses own before limited
        let harmless := isHarmless t accesses next
        -- A step that ends other threads would hide what they do. Try that first as well.
        let final := ended || accesses.any (·.resource == .everything)
        let todo := if final then todo ++ n.state.runq.filter fun x => x != t && !todo.contains x else todo
        -- As a harmless step could come at any time, it does not order those that conflict with it.
        let taken : Taken := { thread := t, accesses := if harmless then [] else accesses, before }
        let path := path.set! last { n with todo, taken := some taken, harmless }
        match next with
        | .halt o s =>
          let r := s.result α o
          let path := path.modify last fun n => { n with
            taken := none, sleeping := taken :: n.sleeping }
          if !prop r then .failed (count + 1) (simplify main prop config r)
          else if count + 1 ≥ maxSchedules && path.any (!·.todo.isEmpty) then
            .passed (count + 1) .incomplete
          else go path (count + 1)
        | .state s steps =>
          let now := before ||| bit last
          -- The thread itself, and those that only this step could wake, because they waited for the end
          -- of a certain thread. Others might have been woken by someone else instead.
          let concerned := t :: s.runq.filter fun x => !n.state.runq.contains x &&
            match n.state.threads[x]?.map Thread.status with
            | some (.blocked [c] _) | some (.after c) => n.state.threads.any (·.cell == c)
            | _ => false
          let clocks := concerned.foldl (init := n.clocks) fun c x => c.insert x ((c[x]?).getD 0 ||| now)
          -- Threads that have been started, but wait for a worker or a task.
          let clocks := (List.range' n.state.threads.size (s.threads.size - n.state.threads.size)).foldl
            (init := clocks) fun c x => c.insert x now
          -- A harmless step only waits, or uses nothing. The others would still do the same.
          let sleeping :=
            if harmless then n.sleeping else n.sleeping.filter fun z => !conflict z.accesses accesses
          go (path.push (node s steps sleeping clocks)) count

/-! ## Schedules near round robin -/

/-- A branch still to be explored. -/
private structure Branch where
  state : State
  /-- Deviations this branch must still make. -/
  budget : Nat
  steps : Nat

/-- Check `prop` on every schedule with at most `maxDeviations` deviations from round robin, those with
fewer ones first, whether they are equivalent or not. -/
partial def exploreNear (main : ∀ σ, IOSim σ α) (prop : SimResult α → Bool) (config : Config := {})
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

/-! ## Random schedules -/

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
      if prop r then go n (seed + 1) else .failed (runs - n) (simplify main prop config r)

end IOSim
