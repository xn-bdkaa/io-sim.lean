import Examples.Raft

/-! Raft under crashes, power failures, cuts and a hostile network. -/

open Conc IOSim Std.Net Raft

namespace RaftTests

def peers : Array SocketAddress := #[1, 2, 3].map fun h => .v4 ⟨.ofParts 10 0 0 h, 7000⟩
def commands : List Nat := [1, 2, 3, 4, 5]

/-- What has been observed, by someone who sees everything and never crashes. -/
structure History where
  /-- Term and node. -/
  leaders : List (Nat × Nat) := []
  applied : Array Nat := #[]

/-- End the simulation if two leaders have the same term, or two nodes disagree on an entry. -/
def checker (history : Ref (IOSim σ) History) : Observer (IOSim σ) where
  elected term node := do
    let conflict ← history.modifyGet fun h =>
      (h.leaders.any fun (t, n) => t == term && n != node, { h with leaders := (term, node) :: h.leaders })
    if conflict then throw (.userError s!"two leaders in term {term}")
  applied node index command := do
    let conflict ← history.modifyGet fun h => match h.applied[index - 1]? with
      | some c => (c != command, h)
      | none => (index != h.applied.size + 1, { h with applied := h.applied.push command })
    if conflict then throw (.userError s!"node {node} disagrees on entry {index}")

/-- Do `rounds` harmful things while the client works, then repair everything. Returns the commands
applied when the client is done. -/
def cluster (rounds : Nat) (mistake : Mistake) (batch : Nat) : IOSim σ (List Nat) := do
  let history : Ref (IOSim σ) History ← mkRef {}
  let hosts ← (List.range 3).mapM fun i => return (i, ← Host.new peers[i]!.ipAddr)
  let start (i : Nat) (h : Host σ) : IOSim σ Unit :=
    h.start (runNode peers i "." (checker history) mistake batch)
  for (i, h) in hosts do start i h
  let client ← asTask do
    runClient peers (.v4 ⟨.ofParts 127 0 0 1, 0⟩) commands fun _ => pure ()
  let mut down := []
  for _ in [0:rounds] do
    sleep (← rand 0 700).toUInt32
    let victim ← rand 0 2
    let some (i, h) := hosts[victim]? | continue
    if down.contains i then
      start i h
      down := down.filter (· != i)
    else match ← rand 0 4 with
      | 0 => h.kill; down := i :: down
      | 1 => h.powerOff; down := i :: down
      | 2 => Network.cut [h.ip] (hosts.map (·.2.ip) |>.filter (· != h.ip))
      | 3 => h.kill; start i h
      | _ => Network.heal
  Network.heal
  for (i, h) in hosts do if down.contains i then start i h
  waitOk client
  return (← history.get).applied.toList

/-- Every command took effect once, in order. -/
def correct (r : SimResult (List Nat)) : Bool :=
  r.value?.any fun applied => applied.filter (· != 0) == commands

def check (mistake : Mistake) (runs : Nat) (batch : Nat := 20) (seed : Nat := 0) :
    ExploreResult (List Nat) :=
  let link := { minDelay := 100, maxDelay := 20000, loss := 5, duplicate := 5 }
  fuzz (fun _ => cluster 12 mistake batch) correct { seed, network := { link } } runs

#guard (check .none 100).isPassed
#guard (check .none 100 (batch := 1)).isPassed
#guard !(check .voteForAnyone 100).isPassed
#guard !(check .noSync 100).isPassed

/-! The other mistakes need rare coincidences. These seeds were found by `lake exe raftfuzz`; if a change
to the simulator or to Raft makes them useless, look for new ones. -/

def failsWith (s : String) (r : ExploreResult α) : Bool :=
  r.counterexample?.any fun r => match r.outcome with
    | .error e => (toString e).startsWith s
    | _ => false

#guard failsWith "two leaders in term" (check .forgetVote 1 (batch := 1) (seed := 8595))
#guard failsWith "node 1 disagrees" (check .commitOldTerm 1 (batch := 1) (seed := 14067))

/-! ## `IO` -/

/-- Run a cluster for real, on three loopback addresses. -/
def main : IO Bool := IO.FS.withTempDir fun dir => do
  let mut peers : Array SocketAddress := #[]
  for h in [1, 2, 3] do
    -- Let the system choose a port.
    let s : UDP.Socket IO ← UDP.Socket.mk
    s.bind (.v4 ⟨.ofParts 127 0 0 h, 0⟩)
    peers := peers.push (← s.getSockName)
  let applied ← IO.mkRef (#[] : Array Nat)
  let observer : Observer IO := {
    elected := fun _ _ => pure ()
    applied := fun node _ command => do
      if node == 0 && command != 0 then applied.modify (·.push command) }
  for i in [0:3] do
    let home := dir / toString i
    IO.FS.createDir home
    let _ ← asTask (prio := .dedicated) (runNode peers i home observer)
  let done ← IO.mkRef ([] : List Nat)
  let client ← asTask do
    runClient peers (.v4 ⟨.ofParts 127 0 0 1, 0⟩) commands fun c => done.modify (c :: ·)
  let finished := (← waitTimeout client 20000).isSome
  -- The first node may hear about the last commit a little later.
  sleep 300
  let ok := finished && (← done.get).reverse == commands && (← applied.get).toList == commands
  IO.println s!"{if ok then "ok  " else "FAIL"} raft: committed {(← done.get).reverse}, applied {← applied.get}"
  return ok

end RaftTests
