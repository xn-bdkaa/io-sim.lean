import IOSim

/-!
# Raft

Leader election and log replication for a fixed cluster, as an example of a program that runs both
for real and in the simulator. Commands are positive numbers, and each takes effect once.

The protocol itself is the pure function `Node.step`. `runNode` around it does what needs `m`: it
receives messages, saves the state, and only then sends the replies.
-/

namespace Raft
open Conc Std.Net

/-- Ways to get it wrong, to see whether the tests notice. -/
inductive Mistake where
  | none
  /-- Forget after a restart whom one has voted for. -/
  | forgetVote
  /-- Vote for candidates whose log is behind. -/
  | voteForAnyone
  /-- Consider an entry of an earlier term committed once a majority has it (figure 8 of the
  Raft paper). This does no harm as long as a leader sends its first entry together with all
  earlier ones, which depends on `Node.batch`. -/
  | commitOldTerm
  /-- Do not wait for the disk. -/
  | noSync
  deriving BEq, Repr

structure Entry where
  term : Nat
  /-- 0 is what a new leader begins with. -/
  command : Nat
  deriving BEq, Repr, Inhabited

/-! ## Messages -/

inductive Message where
  | requestVote (term candidate lastIndex lastTerm : Nat)
  | vote (term voter : Nat) (granted : Bool)
  | append (term leader prevIndex prevTerm commit : Nat) (entries : List Entry)
  /-- `index`: up to where the logs agree if `success`, else from where to try again. -/
  | appended (term follower : Nat) (success : Bool) (index : Nat)
  /-- From a client, and the answer once the command is committed. -/
  | propose (command : Nat)
  | committed (command : Nat)
  deriving BEq, Repr

namespace Message

def encode (msg : Message) : ByteArray :=
  let numbers := match msg with
    | requestVote t c i l => [0, t, c, i, l]
    | vote t v g => [1, t, v, g.toNat]
    | append t l i p c es => [2, t, l, i, p, c] ++ es.flatMap fun (e : Entry) => [e.term, e.command]
    | appended t f s i => [3, t, f, s.toNat, i]
    | propose c => [4, c]
    | committed c => [5, c]
  (" ".intercalate (numbers.map toString)).toUTF8

def decodeEntries : List Nat → Option (List Entry)
  | [] => some []
  | term :: command :: rest => ({ term, command } :: ·) <$> decodeEntries rest
  | _ => none

def decode (b : ByteArray) : Option Message := do
  match ← ((← String.fromUTF8? b).splitOn " ").mapM String.toNat? with
  | [0, t, c, i, l] => return requestVote t c i l
  | [1, t, v, g] => return vote t v (g == 1)
  | 2 :: t :: l :: i :: p :: c :: es => return append t l i p c (← decodeEntries es)
  | [3, t, f, s, i] => return appended t f (s == 1) i
  | [4, c] => return propose c
  | [5, c] => return committed c
  | _ => none

end Message

/-! ## The protocol -/

/-- What must survive a crash. -/
structure Persistent where
  term : Nat := 0
  votedFor : Option Nat := none
  /-- Indices start at 1, so entry `i` is `log[i - 1]`. -/
  log : Array Entry := #[]
  deriving BEq, Inhabited

inductive Role where
  | follower
  | candidate (votes : List Nat)
  /-- For each node: the next entry to send, and up to where its log is known to agree. -/
  | leader (next agree : Array Nat)
  deriving Inhabited

structure Node where
  id : Nat
  size : Nat
  mistake : Mistake := .none
  /-- How many entries to send at once. -/
  batch : Nat := 20
  saved : Persistent := {}
  role : Role := .follower
  commit : Nat := 0
  deriving Inhabited

/-- What a step asks for besides the new state. -/
structure Actions where
  /-- Messages to other nodes. -/
  send : List (Nat × Message) := []
  /-- Whether to wait for the leader anew. -/
  resetTimer : Bool := false

inductive Event where
  | timeout
  | message (msg : Message)

namespace Node

def lastTerm (n : Node) : Nat := (n.saved.log.back?.map (·.term)).getD 0

/-- The term of entry `i`; 0 before the first one. -/
def termAt? (n : Node) (i : Nat) : Option Nat :=
  if i == 0 then some 0 else (n.saved.log[i - 1]?).map (·.term)

def others (n : Node) : List Nat := (List.range n.size).filter (· != n.id)

def majority (n : Node) (count : Nat) : Bool := 2 * count > n.size

def isLeader (n : Node) : Bool := n.role matches .leader ..

/-- What `peer` lacks, as far as known. Empty messages tell it that the leader is alive. -/
def appendTo (n : Node) (next : Array Nat) (peer : Nat) : Nat × Message :=
  let prev := next[peer]! - 1
  (peer, .append n.saved.term n.id prev ((n.termAt? prev).getD 0) n.commit
    ((n.saved.log.toList.drop prev).take n.batch))

def replicate (n : Node) : List (Nat × Message) :=
  match n.role with
  | .leader next _ => n.others.map (n.appendTo next)
  | _ => []

def stepDown (n : Node) (term : Nat) : Node :=
  if term ≤ n.saved.term then n else
  { n with role := .follower, saved := { n.saved with term, votedFor := none } }

def becomeLeaderIfElected (n : Node) (votes : List Nat) : Node × Actions :=
  if !n.majority votes.length then ({ n with role := .candidate votes }, {}) else
  let next := Array.replicate n.size (n.saved.log.size + 1)
  let log := n.saved.log.push { term := n.saved.term, command := 0 }
  let n := { n with
    role := .leader next (.replicate n.size 0), saved := { n.saved with log } }
  (n, { send := n.replicate })

/-- Commit what a majority has. Entries of earlier terms only follow along with one of this term. -/
def advanceCommit (n : Node) (agree : Array Nat) : Node :=
  let committable i := n.majority (1 + (n.others.filter (agree[·]! ≥ i)).length) &&
    (n.mistake == .commitOldTerm || n.termAt? i == some n.saved.term)
  let candidates := (List.range' (n.commit + 1) (n.saved.log.size - n.commit)).filter committable
  { n with commit := candidates.foldl max n.commit }

/-- Add entries after `prev`. What conflicts with them goes, but what they merely lack stays: the
message may be an old one. -/
def merge (log : Array Entry) (prev : Nat) : List Entry → Array Entry
  | [] => log
  | e :: es =>
    if log[prev]?.any (·.term == e.term) then merge log (prev + 1) es
    else log.extract 0 prev ++ (e :: es).toArray

def step (n : Node) : Event → Node × Actions
  | .timeout =>
    if n.isLeader then (n, { send := n.replicate }) else
    let term := n.saved.term + 1
    let n := { n with saved := { n.saved with term, votedFor := some n.id } }
    let (n, actions) := n.becomeLeaderIfElected [n.id]
    let request := .requestVote term n.id n.saved.log.size n.lastTerm
    (n, { actions with
      send := actions.send ++ n.others.map (·, request), resetTimer := true })
  | .message msg => match msg with
    | .requestVote term candidate lastIndex lastTerm =>
      let n := n.stepDown term
      let upToDate := n.mistake == .voteForAnyone || lastTerm > n.lastTerm ||
        (lastTerm == n.lastTerm && lastIndex ≥ n.saved.log.size)
      let granted := term == n.saved.term && n.saved.votedFor.all (· == candidate) && upToDate
      let n := if granted then { n with saved.votedFor := some candidate } else n
      (n, { send := [(candidate, .vote n.saved.term n.id granted)], resetTimer := granted })
    | .vote term voter granted =>
      let n := n.stepDown term
      match n.role with
      | .candidate votes =>
        if granted && term == n.saved.term && !votes.contains voter then
          n.becomeLeaderIfElected (voter :: votes)
        else (n, {})
      | _ => (n, {})
    | .append term leader prev prevTerm commit entries =>
      let n := n.stepDown term
      let reply success index : List (Nat × Message) :=
        [(leader, .appended n.saved.term n.id success index)]
      if term < n.saved.term then (n, { send := reply false 1 }) else
      let n := { n with role := .follower }
      if n.termAt? prev != some prevTerm then
        (n, { send := reply false (min prev (n.saved.log.size + 1)), resetTimer := true })
      else
        let log := merge n.saved.log prev entries
        let agree := prev + entries.length
        let n := { n with saved.log := log, commit := max n.commit (min commit agree) }
        (n, { send := reply true agree, resetTimer := true })
    | .appended term follower success index =>
      let n := n.stepDown term
      match n.role with
      | .leader next agree =>
        if term != n.saved.term || follower ≥ n.size then (n, {})
        else if success then
          let agree := agree.modify follower (max index)
          let next := next.set! follower (agree[follower]! + 1)
          let n := { n with role := .leader next agree }.advanceCommit agree
          -- Send the rest at once.
          let more := if next[follower]! ≤ n.saved.log.size then [n.appendTo next follower] else []
          (n, { send := more })
        else
          -- Never go back behind what is known to agree: this may be an old message.
          let next := next.set! follower (max (agree[follower]! + 1) (min index (next[follower]! - 1)))
          let n := { n with role := .leader next agree }
          (n, { send := [n.appendTo next follower] })
      | _ => (n, {})
    | .propose command =>
      if !n.isLeader || n.saved.log.any (·.command == command) then (n, {}) else
      let n := { n with
        saved.log := n.saved.log.push { term := n.saved.term, command } }
      (n, { send := n.replicate })
    | .committed _ => (n, {})

end Node

/-! ## Running it -/

section
variable {m : Type → Type} [MonadConc m] [MonadNet m] [MonadFS m]

def Persistent.encode (p : Persistent) : String :=
  " ".intercalate <| (p.term :: p.votedFor.elim 0 (· + 1) ::
    p.log.toList.flatMap fun e => [e.term, e.command]).map toString

def Persistent.decode (s : String) : Option Persistent := do
  match ← (s.splitOn " ").mapM String.toNat? with
  | term :: vote :: entries => return {
      term, votedFor := if vote == 0 then none else some (vote - 1)
      log := (← Message.decodeEntries entries).toArray }
  | _ => none

/-- Replace the state on disk. -/
def Persistent.save (p : Persistent) (dir : System.FilePath) (sync : Bool) : m Unit := do
  FS.writeFile (dir / "state.new") p.encode
  if sync then FS.syncPath (dir / "state.new")
  FS.rename (dir / "state.new") (dir / "state")
  if sync then FS.syncPath dir

def Persistent.load (dir : System.FilePath) (sync : Bool) : m Persistent := do
  let file := dir / "state"
  if !(← FS.pathExists file) then return {}
  -- It may not have been synced by whoever wrote it.
  if sync then
    FS.syncPath file
    FS.syncPath dir
  match decode (← FS.readFile file) with
  | some p => return p
  | none => throw (.userError "damaged state")

/-- Called when something happens that one may want to observe. -/
structure Observer (m : Type → Type) where
  elected : (term node : Nat) → m Unit
  /-- Entries are applied in order, again from the first one after a restart. -/
  applied : (node index command : Nat) → m Unit

def heartbeat : Nat := 60

/-- Take part in the cluster as node `id`, forever. -/
def runNode (peers : Array SocketAddress) (id : Nat) (dir : System.FilePath) (observer : Observer m)
    (mistake : Mistake := .none) (batch : Nat := 20) : m Unit := do
  let sync := mistake != .noSync
  let saved ← Persistent.load dir sync
  let saved := if mistake == .forgetVote then { saved with votedFor := none } else saved
  let mut node : Node := { id, size := peers.size, mistake, batch, saved }
  let mut applied := 0
  let mut clients : List (Nat × SocketAddress) := []
  let socket : UDP.Socket m ← UDP.Socket.mk
  socket.bind peers[id]!
  let mut incoming ← socket.recvTask 65536
  let mut deadline := (← monoMsNow) + (← rand 300 600)
  while true do
    -- Wait for a message or the deadline.
    let time ← monoMsNow
    let mut event := Event.timeout
    if time < deadline then
      match ← waitTimeout incoming (deadline - time).toUInt32 with
      | none => pure ()
      | some (data, from?) =>
        incoming ← socket.recvTask 65536
        let some msg := Message.decode data | continue
        event := .message msg
        if let (.propose command, some client) := (msg, from?) then
          clients := (command, client) :: clients.filter (·.1 != command)
    let (next, actions) := node.step event
    -- Others may only see what a crash cannot take back.
    if next.saved != node.saved then next.saved.save dir sync
    if next.isLeader && !node.isLeader then observer.elected next.saved.term id
    node := next
    for (peer, msg) in actions.send do socket.send msg.encode peers[peer]!
    while applied < node.commit do
      applied := applied + 1
      observer.applied id applied node.saved.log[applied - 1]!.command
    -- Answer the clients whose commands are now committed.
    let done := fun (command, _) =>
      (node.saved.log.extract 0 node.commit).any (·.command == command)
    for (command, client) in clients.filter done do
      socket.send (Message.committed command).encode client
    clients := clients.filter (!done ·)
    if node.isLeader then
      if event matches .timeout then deadline := (← monoMsNow) + heartbeat
      else deadline := min deadline ((← monoMsNow) + heartbeat)
    else if actions.resetTimer then deadline := (← monoMsNow) + (← rand 300 600)

/-- Have the cluster commit these commands, one after the other. `committed` is called for each. -/
def runClient (peers : Array SocketAddress) (address : SocketAddress) (commands : List Nat)
    (committed : Nat → m Unit) : m Unit := do
  let socket : UDP.Socket m ← UDP.Socket.mk
  socket.bind address
  let mut incoming ← socket.recvTask 65536
  let mut target := 0
  for command in commands do
    let mut done := false
    while !done do
      socket.send (Message.propose command).encode peers[target]!
      let deadline := (← monoMsNow) + 400
      while !done && (← monoMsNow) < deadline do
        match ← waitTimeout incoming (deadline - (← monoMsNow)).toUInt32 with
        | none => break
        | some (data, _) =>
          incoming ← socket.recvTask 65536
          done := Message.decode data == some (.committed command)
      -- Perhaps someone else is the leader.
      if !done then target := (target + 1) % peers.size
    committed command

end
end Raft
