import Std.Net.Addr
import Std.Async.Signal
import Std.Async.DNS
import Std.Async.System
import Std.Async.Process
import IOSim.Heap
import IOSim.DiskData
import IOSim.ProcessData

/-!
# A model of TCP and UDP

Hosts are IP addresses. Code running on a `Host` can only use the address of that host. All other
code can bind sockets to any address that is not that of a `Host`, and has `127.0.0.1` (`::1`) if it
does not.

* UDP datagrams can be delayed, lost, duplicated and hence reordered.
* TCP is reliable: a lost segment is retransmitted with exponential backoff, holding up those behind
  it. A connection fails only after the retries that Linux makes: 127 seconds when connecting, about
  15 minutes when sending. Only a side with something in flight notices.
* What a sender has written and its peer has not read is limited by `bufferSize`; `send`
  completes when all of its data fits.
* Cutting a link loses everything that would arrive while it is cut.

Errors and corner cases follow what `Std.Async` gives on Linux.
-/

namespace IOSim
open Std.Net

/-- The behaviour of the network between two hosts, or within one. -/
structure Link where
  /-- One-way delay in microseconds, uniformly random between these. -/
  minDelay : Nat := 1000
  maxDelay : Nat := minDelay
  /-- Percentage of UDP datagrams and TCP segments lost. -/
  loss : Nat := 0
  /-- Percentage of UDP datagrams delivered twice. -/
  duplicate : Nat := 0
  deriving Repr, BEq

structure Network where
  link : Link := {}
  /-- Let `recv?` return a random part of the data available. TCP allows this at any time, so
  a program that needs a whole message in one `recv?` is wrong. -/
  splitReads : Bool := false
  /-- How many bytes a TCP connection buffers in each direction, and a UDP socket on receipt. -/
  bufferSize : Nat := 262144
  deriving Repr, BEq

/-- A network that does whatever the protocols allow. Pair it with `fuzz`. -/
def Network.hostile : Network where
  link := { minDelay := 100, maxDelay := 50000, loss := 10, duplicate := 10 }
  splitReads := true

/-- What programs find out about the machine they run on. -/
structure Machine where
  system : Std.Async.System.OSInfo :=
    { name := "Linux", release := "6.0", version := "simulated", machine := "x86_64" }
  cpus : Array Std.Async.System.CPUInfo := .replicate 4 { model := "simulated", speed := 1000, times := default }
  user : Std.Async.System.SystemUser :=
    { username := "user", userId := some ⟨1000⟩, groupId := some ⟨1000⟩, shell := some "/bin/sh"
      homeDir := some "/work" }
  groups : List Std.Async.System.GroupInfo := [{ groupName := "user", groupId := ⟨1000⟩, members := #[] }]
  /-- In bytes, and always the same. -/
  totalMemory : UInt64 := 8589934592
  freeMemory : UInt64 := 4294967296
  deriving Inhabited

/-! ## Errors, as `Std.Async` reports them on Linux -/

namespace Errno
def badFileDescriptor : IO.Error := .invalidArgument none 9 "bad file descriptor"
def invalidArgument (msg : String := "invalid argument") : IO.Error := .invalidArgument none 22 msg
def brokenPipe : IO.Error := .resourceVanished 32 "broken pipe"
def destinationRequired : IO.Error := .invalidArgument none 89 "destination address required"
def messageTooLong : IO.Error := .resourceExhausted none 90 "message too long"
def addressNotAvailable : IO.Error := .unsupportedOperation 99 "address not available"
def addressInUse : IO.Error := .resourceBusy 98 "address already in use"
def connectionAborted : IO.Error := .permissionDenied none 103 "software caused connection abort"
def connectionReset : IO.Error := .resourceVanished 104 "connection reset by peer"
def alreadyConnected : IO.Error := .alreadyExists none 106 "socket is already connected"
def notConnected : IO.Error := .invalidArgument none 107 "socket is not connected"
def timedOut : IO.Error := .timeExpired 110 "connection timed out"
def connectionRefused : IO.Error := .noSuchThing none 111 "connection refused"
def alreadyInProgress (msg : String := "connection already in progress") : IO.Error :=
  .otherError 114 msg
def canceled : IO.Error := .otherError 125 "operation canceled"
def unknownName : IO.Error := .otherError 3008 "unknown node or service"
def promiseDropped : IO.Error := .userError "the promise linked to the Async Task was dropped"
end Errno

namespace Internal

inductive Segment where
  | syn
  | synAck
  | data (bytes : ByteArray)
  | fin
  | rst

instance : ToString Segment where
  toString
    | .syn => "SYN"
    | .synAck => "SYN-ACK"
    | .data b => s!"{b.size} bytes"
    | .fin => "FIN"
    | .rst => "RST"

inductive Phase where
  | fresh
  /-- The cell is that of the `connect`. -/
  | connecting (cell : Nat)
  | connected
  /-- `connect` failed. -/
  | failed

/-- A TCP socket: a listener or an end of a connection. Fields called `cell`, or documented as
such, hold the cell of an operation in progress. -/
structure Tcp where
  host : Nat := 0
  process : Nat := 0
  closed : Bool := false
  bound : Option SocketAddress := none
  -- Listener
  backlog : Option Nat := none
  /-- Cells to be resolved once `accept` would not have to wait. -/
  acceptWatchers : List Nat := []
  /-- Connections to be accepted. -/
  queue : List Nat := []
  /-- Cell. -/
  acceptor : Option Nat := none
  -- Connection
  phase : Phase := .fresh
  remote : Option SocketAddress := none
  /-- The other end, once it exists. -/
  peer : Option Nat := none
  /-- The listener this end was created by. -/
  listener : Option Nat := none
  -- Receiving
  inbox : ByteArray := .empty
  /-- The peer will send no more. -/
  eof : Bool := false
  /-- How many bytes `recv?` has returned in total. -/
  consumed : Nat := 0
  /-- Cell and maximal size. -/
  reader : Option (Nat × Nat) := none
  /-- Cells to be resolved once `recv?` would not have to wait. -/
  watchers : List Nat := []
  -- Sending
  /-- In flight, with the times of arrival. The first one holds up the others. -/
  wire : List (Nat × Segment) := []
  /-- How often the first segment in flight has been lost. -/
  losses : Nat := 0
  /-- Whether there is an event to deliver the first segment in flight. -/
  active : Bool := false
  /-- Written, but not yet on the wire because the buffers are full. -/
  unsent : ByteArray := .empty
  /-- How many bytes have been put on the wire in total. -/
  sent : Nat := 0
  /-- Cells, each with the value of `sent` at which the operation is complete. -/
  writers : List (Nat × Nat) := []
  shutdown : Bool := false
  finSent : Bool := false
  -- Failure
  /-- The connection has failed. -/
  broken : Bool := false
  /-- Its error, until an operation has reported it. -/
  error : Option IO.Error := none
  deriving Inhabited

structure Udp where
  host : Nat := 0
  process : Nat := 0
  closed : Bool := false
  bound : Option SocketAddress := none
  remote : Option SocketAddress := none
  inbox : List (ByteArray × SocketAddress) := []
  /-- Cell and maximal size. -/
  reader : Option (Nat × Nat) := none
  /-- Cells to be resolved once `recv` would not have to wait. -/
  watchers : List Nat := []
  deriving Inhabited

inductive NetEvent where
  /-- The first segment in flight from this socket arrives, or is lost. -/
  | arrival (tcp : Nat)
  /-- The handshake is complete: this connection can be accepted. -/
  | established (tcp : Nat)
  /-- The answer to a segment that nobody expected arrives at its sender. -/
  | rejected (tcp : Nat)
  | datagram (src dst : SocketAddress) (bytes : ByteArray)
  /-- Not about the network: a timer finishes the task in this cell. -/
  | timer (cell : Nat)
  /-- The answer to a question about a name. -/
  | resolved (cell : Nat) (answer : Except IO.Error (Array IPAddr))
  | named (cell : Nat) (answer : Std.Async.DNS.NameInfo)

structure SignalWaiter where
  process : Nat
  signal : Std.Async.Signal
  repeating : Bool
  /-- The cell of the last `wait`; before the first one, the default action applies. -/
  cell : Option Nat := none
  stopped : Bool := false

structure HostState where
  /-- `none` only for host 0, where everything runs that was not started on a `Host`. -/
  ip : Option IPAddr := none
  /-- After a power failure, until restarted. -/
  down : Bool := false
  /-- How many milliseconds the wall clock is ahead. -/
  clockOffset : Int := 0
  signals : Array SignalWaiter := #[]
  /-- The process started last by `Host.start`. -/
  process : Option Nat := none

structure Net where
  config : Network
  hosts : Array HostState := #[{}]
  gen : StdGen
  /-- Sorted by time. -/
  events : List (Nat × NetEvent) := []
  tcp : Array Tcp := #[]
  udp : Array Udp := #[]
  nextPort : UInt16 := 49152
  /-- Exceptions to `config.link`, latest first. -/
  links : List (IPAddr × IPAddr × Link) := []
  cuts : List (IPAddr × IPAddr) := []

/-- What a simulation finds around it. -/
structure Environment where
  /-- The wall clock at the start, in milliseconds since 1970. -/
  startTime : Nat
  stdin : List String
  dns : List (String × Array IPAddr)
  machine : Machine

/-- What an action on the network, a disk, or the rest of the system works on. -/
structure World where
  now : Nat
  /-- The host of the thread that performs the action. -/
  host : Nat
  process : Nat
  procs : Array Proc
  pipes : Array Pipe
  net : Net
  /-- One for each host. -/
  disks : Array Disk
  env : Environment
  heap : Heap
  /-- Cells written so far, and messages for the trace, latest first. -/
  written : List Nat := []
  log : List String := []
  /-- What the action has used, provided that it is `precise` about it. -/
  accesses : List Access := []
  precise : Bool := false

namespace Net

abbrev M := StateM World

/-! ## Basics -/

def modifyNet (f : Net → Net) : M Unit := modify fun w => { w with net := f w.net }
def touch (resource : Resource) (write : Bool) : M Unit := modify fun w =>
  let a := { resource, write }
  if w.accesses.contains a then w else { w with accesses := a :: w.accesses }
/-- For actions that only use the network through the functions here. -/
def precise (x : M α) : M α := do modify ({ · with precise := true }); x
/-- All sockets. Use `getTcp` and `getUdp` for single ones. -/
def sockets : M (Array Tcp × Array Udp) := do
  touch .sockets false
  let { net, .. } ← get
  return (net.tcp, net.udp)
def getTcp (s : Nat) : M Tcp := do touch (.tcp s) false; return (← get).net.tcp[s]!
def modifyTcp (s : Nat) (f : Tcp → Tcp) : M Unit := do
  touch (.tcp s) true
  modifyNet fun n => { n with tcp := n.tcp.modify s f }
def getUdp (s : Nat) : M Udp := do touch (.udp s) false; return (← get).net.udp[s]!
def modifyUdp (s : Nat) (f : Udp → Udp) : M Unit := do
  touch (.udp s) true
  modifyNet fun n => { n with udp := n.udp.modify s f }
def log (msg : String) : M Unit := modify fun w => { w with log := msg :: w.log }

def random (lo hi : Nat) : M Nat := do
  if lo ≥ hi then return lo
  touch .links true
  let (n, gen) := randNat (← get).net.gen lo hi
  modifyNet ({ · with gen })
  return n

/-- True in the given percentage of cases. -/
def chance (percent : Nat) : M Bool := do
  if percent == 0 then return false
  return (← random 1 100) ≤ percent

def schedule (time : Nat) (e : NetEvent) : M Unit := modifyNet fun n =>
  let (before, after) := n.events.span (·.1 ≤ time)
  { n with events := before ++ (time, e) :: after }

/-- A cell for the result of an operation. -/
def newCell : M Nat := do
  let c := (← get).heap.size
  modify fun w => { w with heap := w.heap.push (.task none false) }
  return c

def resolve (cell : Nat) (r : Except IO.Error α) : M Unit := modify fun w => { w with
  heap := w.heap.modify cell fun
    | .task none canceled => .task (some (.mk r)) canceled
    | c => c
  written := cell :: w.written }

/-- An operation that ends at once. -/
def finished (r : Except IO.Error α) : M Nat := do
  let c ← newCell
  resolve c r
  return c

/-! ## Addresses and links -/

def withPort (a : SocketAddress) (port : UInt16) : SocketAddress :=
  match a with
  | .v4 a => .v4 { a with port }
  | .v6 a => .v6 { a with port }

def unspecified : AddressFamily → SocketAddress
  | .ipv4 => .v4 ⟨.ofParts 0 0 0 0, 0⟩
  | .ipv6 => .v6 ⟨.ofParts 0 0 0 0 0 0 0 0, 0⟩

def isUnspecified (a : SocketAddress) : Bool := a.ipAddr == (unspecified a.family).ipAddr

def hostIP? (net : Net) (host : Nat) : Option IPAddr := net.hosts[host]?.bind (·.ip)

def withIP (port : UInt16) : IPAddr → SocketAddress
  | .v4 addr => .v4 { addr, port }
  | .v6 addr => .v6 { addr, port }

/-- Replace the unspecified address by that of the host. -/
def concrete (host : Nat) (a : SocketAddress) : M SocketAddress := do
  if !isUnspecified a then return a
  return match hostIP? (← get).net host, a with
    | some ip, _ => withIP a.port ip
    | none, .v4 a => .v4 { a with addr := .ofParts 127 0 0 1 }
    | none, .v6 a => .v6 { a with addr := .ofParts 0 0 0 0 0 0 0 1 }

/-- Whether a socket of `host` bound to `bound` receives what is sent to `dst`. -/
def receives (net : Net) (host : Nat) (bound dst : SocketAddress) : Bool :=
  bound == dst || (bound.port == dst.port && isUnspecified bound && match hostIP? net host with
    | some ip => ip == dst.ipAddr
    | none => bound.family == dst.family && !net.hosts.any (·.ip == some dst.ipAddr))

/-- Whether a socket of `host` can be bound to `a`. -/
def available (host : Nat) (a : SocketAddress) : M Bool := do
  let net := (← get).net
  return isUnspecified a || match hostIP? net host with
    | some ip => a.ipAddr == ip
    | none => !net.hosts.any (·.ip == some a.ipAddr)

/-- Choose a port if none is given. -/
def assignPort (a : SocketAddress) : M SocketAddress := do
  if a.port != 0 then return a
  touch .ports true
  let port := (← get).net.nextPort
  modifyNet ({ · with nextPort := if port == 65535 then 49152 else port + 1 })
  return withPort a port

def link (a b : SocketAddress) : M Link := do
  touch .links false
  let net := (← get).net
  let same := fun (x, y) => (x, y) == (a.ipAddr, b.ipAddr) || (y, x) == (a.ipAddr, b.ipAddr)
  return (net.links.find? fun (x, y, _) => same (x, y)).elim net.config.link (·.2.2)

def isCut (a b : SocketAddress) : M Bool := do
  touch .links false
  let net := (← get).net
  let cut := net.cuts.any fun (x, y) =>
    (x, y) == (a.ipAddr, b.ipAddr) || (y, x) == (a.ipAddr, b.ipAddr)
  let down := net.hosts.any fun h => h.down && (h.ip == some a.ipAddr || h.ip == some b.ipAddr)
  return cut || down

def arrivalTime (a b : SocketAddress) : M Nat := do
  let l ← link a b
  return (← get).now + (← random l.minDelay (max l.minDelay l.maxDelay)) * 1000

/-! ## TCP: internals -/

def _root_.IOSim.Internal.Tcp.ends (t : Tcp) : SocketAddress × SocketAddress :=
  (t.bound.getD (unspecified .ipv4), t.remote.getD (unspecified .ipv4))

/-- Put a segment on the wire. -/
def transmit (s : Nat) (seg : Segment) : M Unit := do
  let t ← getTcp s
  let time ← arrivalTime t.ends.1 t.ends.2
  -- Segments that arrive at the same time are handled in the order in which they were sent.
  match t.peer with
  | some p => touch (.tcp p) true
  | none => touch (.address (toString t.ends.2)) true
  modifyTcp s fun t => { t with wire := t.wire ++ [(time, seg)], active := true }
  if !t.active then schedule time (.arrival s)

/-- Tell the sender of an unexpected segment. -/
def reject (s : Nat) : M Unit := do
  let t ← getTcp s
  touch (.tcp s) true
  schedule (← arrivalTime t.ends.2 t.ends.1) (.rejected s)

/-- Put on the wire what fits in the buffers, then the FIN if it is due. -/
def pump (s : Nat) : M Unit := do
  let t ← getTcp s
  let consumed ← match t.peer with
    | some p => pure (← getTcp p).consumed
    | none => pure 0
  let n := min t.unsent.size (consumed + (← get).net.config.bufferSize - t.sent)
  if n > 0 then transmit s (.data (t.unsent.extract 0 n))
  let sent := t.sent + n
  let finSent := t.shutdown && n == t.unsent.size
  if finSent && !t.finSent then transmit s .fin
  let (done, writers) := t.writers.partition (·.2 ≤ sent)
  modifyTcp s fun t => { t with
    unsent := t.unsent.extract n t.unsent.size, sent, writers, finSent }
  for (cell, _) in done do resolve cell (.ok ())

/-- What `recv?` gives now, if anything. -/
def tryRead (s size : Nat) : M (Option (Except IO.Error (Option ByteArray))) := do
  let t ← getTcp s
  if t.inbox.size > 0 then
    let available := min size t.inbox.size
    let n ← if (← get).net.config.splitReads then random 1 available else pure available
    modifyTcp s fun t => { t with
      inbox := t.inbox.extract n t.inbox.size, consumed := t.consumed + n }
    if let some p := t.peer then pump p
    return some (.ok (some (t.inbox.extract 0 n)))
  else if t.eof then return some (.ok none)
  else if let some e := t.error then
    modifyTcp s ({ · with error := none })
    return some (.error e)
  else if t.broken then return some (.error Errno.notConnected)
  else return none

def isReadable (t : Tcp) : Bool :=
  t.closed || t.inbox.size > 0 || t.eof || t.error.isSome || t.broken || !t.phase matches .connected

/-- Serve the `recv?` in progress, or those waiting for something to receive, if possible. -/
def finishReader (s : Nat) : M Unit := do
  let t ← getTcp s
  if t.reader.isNone && isReadable t then
    modifyTcp s ({ · with watchers := [] })
    for cell in t.watchers do resolve cell (.ok ())
  if let some (cell, size) := (← getTcp s).reader then
    if let some r ← tryRead s size then
      modifyTcp s ({ · with reader := none })
      resolve cell r

/-- The connection, or the attempt to make one, fails. -/
def fail (s : Nat) (e : IO.Error) : M Unit := do
  let t ← getTcp s
  modifyTcp s ({ · with wire := [], unsent := .empty, writers := [] })
  if t.closed || t.broken then return
  match t.phase with
  | .connecting cell =>
    modifyTcp s ({ · with phase := .failed })
    resolve cell (.error e : Except _ Unit)
  | _ => modifyTcp s ({ · with broken := true, error := some e })
  for (cell, _) in t.writers do resolve cell (.error e : Except _ Unit)
  finishReader s

/-- Fail because of a RST. -/
def reset (s : Nat) : M Unit := do
  let t ← getTcp s
  fail s <| match t.phase with
    | .connecting _ => Errno.connectionRefused
    | _ => if t.eof then Errno.brokenPipe else Errno.connectionReset

/-- Close an end of a connection. -/
def closeConnection (s : Nat) : M Unit := do
  let t ← getTcp s
  if t.closed then return
  modifyTcp s ({ · with closed := true, reader := none, writers := [], watchers := [] })
  for cell in t.watchers do resolve cell (.ok ())
  if let some (cell, _) := t.reader then
    resolve cell (.error Errno.canceled : Except _ (Option ByteArray))
  for (cell, _) in t.writers do resolve cell (.error Errno.canceled : Except _ Unit)
  match t.phase with
  | .connecting cell =>
    modifyTcp s ({ · with wire := [] })
    resolve cell (.error Errno.canceled : Except _ Unit)
  | .connected =>
    if t.broken then return
    -- What did not fit in the buffers is never sent.
    modifyTcp s ({ · with unsent := .empty })
    if t.inbox.size > 0 then transmit s .rst
    else if !t.finSent then transmit s .fin
  | _ => return

def findListener (dst : SocketAddress) : M (Option Nat) := do
  let net := (← get).net
  return (← sockets).1.findIdx? fun t =>
    !t.closed && t.backlog.isSome && t.bound.any (receives net t.host · dst)

/-- A segment from `s` has arrived. -/
def deliver (s : Nat) (seg : Segment) : M Unit := do
  let t ← getTcp s
  let (src, dst) := t.ends
  log s!"tcp {src} -> {dst}: {seg}"
  match seg, t.peer with
  | .syn, _ => match ← findListener dst with
    | none => reject s
    | some l =>
      let new := (← get).net.tcp.size
      let conn : Tcp :=
        { host := (← getTcp l).host, process := (← getTcp l).process, bound := dst, remote := src, phase := .connected, peer := s, listener := l }
      modifyNet fun n => { n with tcp := n.tcp.push conn }
      modifyTcp s ({ · with peer := new })
      transmit new .synAck
  | _, none => return
  | .synAck, some p =>
    if (← getTcp p).closed then reject s else
    if let .connecting cell := (← getTcp p).phase then
      modifyTcp p ({ · with phase := .connected })
      resolve cell (.ok ())
      schedule (← arrivalTime dst src) (.established s)
  | .data b, some p =>
    let q ← getTcp p
    if q.closed || q.broken then reject s else
    modifyTcp p fun q => { q with inbox := q.inbox ++ b }
    finishReader p
  | .fin, some p =>
    modifyTcp p ({ · with eof := true })
    finishReader p
  | .rst, some p => reset p

def isHandshake : Segment → Bool
  | .syn | .synAck => true
  | _ => false

/-- Time until the next retransmission. -/
def backoff (seg : Segment) (losses : Nat) : Nat :=
  let first := if isHandshake seg then 1000 else 200
  min 120000 (first * 2 ^ (losses - 1)) * 1000000

def arrival (s : Nat) : M Unit := do
  let t ← getTcp s
  let now := (← get).now
  match t.wire with
  | [] => modifyTcp s ({ · with active := false })
  | (_, seg) :: rest =>
    let retries := if isHandshake seg then 6 else 15
    if t.losses > retries then
      fail s Errno.timedOut
      modifyTcp s ({ · with active := false })
      return
    let (src, dst) := t.ends
    -- A listener with a full backlog ignores new connections.
    let full : Bool ← match seg with
      | .syn => do match ← findListener dst with
        | some l => let l ← getTcp l; pure (decide (l.queue.length > l.backlog.getD 0))
        | none => pure false
      | _ => pure false
    if full || (← isCut src dst) || (← chance (← link src dst).loss) then
      log s!"tcp {src} -> {dst}: {seg} lost"
      modifyTcp s ({ · with losses := t.losses + 1 })
      schedule (now + backoff seg (t.losses + 1)) (.arrival s)
    else
      modifyTcp s ({ · with wire := rest, losses := 0 })
      deliver s seg
      match (← getTcp s).wire with
      | [] => modifyTcp s ({ · with active := false })
      | (time, _) :: _ => schedule (max now time) (.arrival s)

def established (s : Nat) : M Unit := do
  let some l := (← getTcp s).listener | return
  let t ← getTcp l
  if t.closed then closeConnection s
  else if let some cell := t.acceptor then
    modifyTcp l ({ · with acceptor := none })
    resolve cell (.ok s)
  else
    modifyTcp l fun t => { t with queue := t.queue ++ [s], acceptWatchers := [] }
    for cell in t.acceptWatchers do resolve cell (.ok ())

/-! ## TCP: operations

Those that take time return the cell their result will be in. -/

def newTcp : M Nat := do
  let s := (← get).net.tcp.size
  let { host, process, .. } ← get
  modifyNet fun n => { n with tcp := n.tcp.push { host, process } }
  return s

def tcpBind (s : Nat) (addr : SocketAddress) : M (Except IO.Error Unit) := do
  let t ← getTcp s
  if t.closed then return .error Errno.badFileDescriptor
  if t.bound.isSome then return .error Errno.invalidArgument
  if !(← available t.host addr) then return .error Errno.addressNotAvailable
  let addr ← assignPort addr
  modifyTcp s ({ · with bound := addr })
  return .ok ()

def listen (s : Nat) (backlog : Nat) : M (Except IO.Error Unit) := do
  let t ← getTcp s
  if t.closed then return .error Errno.badFileDescriptor
  let addr ← match t.bound with
    | some a => pure a
    | none => assignPort (unspecified .ipv4)
  let net := (← get).net
  let mine ← concrete t.host addr
  let used ← (← sockets).1.zipIdx.anyM fun (o, i) => do
    if i == s || o.closed || o.backlog.isNone then return false
    let some a := o.bound | return false
    return receives net o.host a mine || receives net t.host addr (← concrete o.host a)
  if used then return .error Errno.addressInUse
  modifyTcp s ({ · with bound := addr, backlog := some backlog })
  return .ok ()

def notListening : IO.Error := Errno.invalidArgument "socket is not listening"
def parallelAccept : IO.Error := Errno.alreadyInProgress
  "parallel accept is not allowed! consider binding multiple sockets to the same address and accepting on them instead"

def tryAccept (s : Nat) : M (Except IO.Error (Option Nat)) := do
  let t ← getTcp s
  if t.closed then return .error Errno.badFileDescriptor
  if t.acceptor.isSome then return .error parallelAccept
  if t.backlog.isNone then return .error notListening
  match t.queue with
  | c :: queue => modifyTcp s ({ · with queue }); return .ok (some c)
  | [] => return .ok none

def accept (s : Nat) : M Nat := do
  match ← tryAccept s with
  | .error e => finished (.error e : Except _ Nat)
  | .ok (some c) => finished (.ok c)
  | .ok none =>
    let cell ← newCell
    modifyTcp s ({ · with acceptor := cell })
    return cell

/-- The cell is resolved once `accept` would not have to wait. -/
def watchAccept (s : Nat) : M Nat := do
  let t ← getTcp s
  if t.closed || t.backlog.isNone || !t.queue.isEmpty then return ← finished (.ok ())
  let cell ← newCell
  modifyTcp s fun t => { t with acceptWatchers := cell :: t.acceptWatchers }
  return cell

/-- The cell is resolved once `recv?` would not have to wait. -/
def watchTcp (s : Nat) : M Nat := do
  if isReadable (← getTcp s) then return ← finished (.ok ())
  let cell ← newCell
  modifyTcp s fun t => { t with watchers := cell :: t.watchers }
  return cell

def tcpReadable (s : Nat) : M Bool := return isReadable (← getTcp s)

def connect (s : Nat) (addr : SocketAddress) : M Nat := do
  let t ← getTcp s
  let done (r : Except IO.Error Unit) := finished r
  if t.closed then return ← done (.error Errno.badFileDescriptor)
  if t.backlog.isSome then return ← done (.error Errno.invalidArgument)
  match t.phase with
  | .connecting _ => done (.error Errno.alreadyInProgress)
  -- These two are what Linux and libuv do.
  | .connected => done (.ok ())
  | .failed => done (.error Errno.connectionAborted)
  | .fresh =>
    let addr ← concrete t.host addr
    let local_ ← assignPort (← concrete t.host (t.bound.getD (unspecified addr.family)))
    let cell ← newCell
    modifyTcp s ({ · with bound := local_, remote := addr, phase := .connecting cell })
    transmit s .syn
    return cell

def tcpSend (s : Nat) (data : ByteArray) : M Nat := do
  let t ← getTcp s
  let done (r : Except IO.Error Unit) := finished r
  if t.closed || t.phase matches .fresh then return ← done (.error Errno.badFileDescriptor)
  if let some e := t.error then
    modifyTcp s ({ · with error := none })
    return ← done (.error e)
  if t.broken || t.shutdown || t.phase matches .failed then
    return ← done (.error Errno.brokenPipe)
  if data.isEmpty then return ← done (.ok ())
  let cell ← newCell
  let unsent := t.unsent ++ data
  modifyTcp s fun t => { t with unsent, writers := t.writers ++ [(cell, t.sent + unsent.size)] }
  pump s
  return cell

def tcpRecv (s : Nat) (size : Nat) : M Nat := do
  let t ← getTcp s
  let done (r : Except IO.Error (Option ByteArray)) := finished r
  if t.closed then return ← done (.error Errno.badFileDescriptor)
  if t.reader.isSome then return ← done (.error Errno.alreadyInProgress)
  if size == 0 then
    return ← done (.error (Errno.invalidArgument "receive buffer size must be positive"))
  if !t.phase matches .connected then return ← done (.error Errno.notConnected)
  match ← tryRead s size with
  | some r => done r
  | none =>
    let cell ← newCell
    modifyTcp s ({ · with reader := some (cell, size) })
    return cell

def shutdown (s : Nat) : M Nat := do
  let t ← getTcp s
  let done (r : Except IO.Error Unit) := finished r
  if t.closed then return ← done (.error Errno.badFileDescriptor)
  if t.shutdown then return ← done (.error (Errno.alreadyInProgress "shutdown already requested"))
  if t.broken || !t.phase matches .connected then return ← done (.error Errno.notConnected)
  let cell ← newCell
  modifyTcp s fun t => { t with
    shutdown := true, writers := t.writers ++ [(cell, t.sent + t.unsent.size)] }
  pump s
  return cell

def closeTcp (s : Nat) : M Unit := do
  let t ← getTcp s
  if t.backlog.isNone then closeConnection s
  else if !t.closed then
    modifyTcp s ({ · with closed := true, acceptor := none, queue := [] })
    if let some cell := t.acceptor then resolve cell (.error Errno.canceled : Except _ Nat)
    for cell in t.acceptWatchers do resolve cell (.ok ())
    for c in t.queue do closeConnection c

def tcpSockName (s : Nat) : M (Except IO.Error SocketAddress) := do
  let t ← getTcp s
  if t.closed then return .error Errno.badFileDescriptor
  return t.bound.elim (.error Errno.badFileDescriptor) .ok

def tcpPeerName (s : Nat) : M (Except IO.Error SocketAddress) := do
  let t ← getTcp s
  if t.closed || t.bound.isNone then return .error Errno.badFileDescriptor
  match t.phase, t.remote with
  | .connected, some a => return if t.broken then .error Errno.notConnected else .ok a
  | _, _ => return .error Errno.notConnected

/-! ## UDP -/

def newUdp : M Nat := do
  let s := (← get).net.udp.size
  let { host, process, .. } ← get
  modifyNet fun n => { n with udp := n.udp.push { host, process } }
  return s

def udpBind (s : Nat) (addr : SocketAddress) : M (Except IO.Error Unit) := do
  let u ← getUdp s
  if u.bound.isSome then return .error Errno.invalidArgument
  if !(← available u.host addr) then return .error Errno.addressNotAvailable
  let addr ← assignPort addr
  modifyUdp s ({ · with bound := addr })
  return .ok ()

/-- The address of a socket, which is bound first if necessary. -/
def udpAddress (s : Nat) (family : AddressFamily) : M SocketAddress := do
  if (← getUdp s).bound.isNone then let _ ← udpBind s (unspecified family)
  return (← getUdp s).bound.getD (unspecified family)

def udpConnect (s : Nat) (addr : SocketAddress) : M (Except IO.Error Unit) := do
  let u ← getUdp s
  if u.remote.isSome then return .error Errno.alreadyConnected
  let _ ← udpAddress s addr.family
  let addr ← concrete u.host addr
  modifyUdp s ({ · with remote := addr })
  return .ok ()

def udpSend (s : Nat) (data : ByteArray) (addr : Option SocketAddress) :
    M (Except IO.Error Unit) := do
  let u ← getUdp s
  let dst ← match addr, u.remote with
    | some _, some _ => return .error Errno.alreadyConnected
    | none, none => return .error Errno.destinationRequired
    | some a, none | none, some a => concrete u.host a
  let src ← concrete u.host (← udpAddress s dst.family)
  if data.size > 65507 then return .error Errno.messageTooLong
  let l ← link src dst
  let copies := if ← chance l.duplicate then 2 else 1
  for _ in [0:copies] do
    if ← chance l.loss then log s!"udp {src} -> {dst}: {data.size} bytes lost"
    else
      touch (.address (toString dst)) true
      schedule (← arrivalTime src dst) (.datagram src dst data)
  return .ok ()

def tryReceive (s size : Nat) : M (Option (Except IO.Error (ByteArray × Option SocketAddress))) := do
  match (← getUdp s).inbox with
  | [] => return none
  | (data, src) :: inbox =>
    modifyUdp s ({ · with inbox })
    return some (if data.size ≤ size then .ok (data, some src) else .error Errno.messageTooLong)

def udpRecv (s : Nat) (size : Nat) : M Nat := do
  let _ ← udpAddress s .ipv4
  let done (r : Except IO.Error (ByteArray × Option SocketAddress)) := finished r
  if (← getUdp s).reader.isSome then return ← done (.error Errno.alreadyInProgress)
  if size == 0 then
    return ← done (.error (Errno.invalidArgument "receive buffer size must be positive"))
  match ← tryReceive s size with
  | some r => done r
  | none =>
    let cell ← newCell
    modifyUdp s ({ · with reader := some (cell, size) })
    return cell

/-- The cell is resolved once `recv` would not have to wait. -/
def watchUdp (s : Nat) : M Nat := do
  let _ ← udpAddress s .ipv4
  if !(← getUdp s).inbox.isEmpty then return ← finished (.ok ())
  let cell ← newCell
  modifyUdp s fun u => { u with watchers := cell :: u.watchers }
  return cell

def udpReadable (s : Nat) : M Bool := return !(← getUdp s).inbox.isEmpty

def datagram (src dst : SocketAddress) (data : ByteArray) : M Unit := do
  let net := (← get).net
  touch .sockets false
  let target := (List.range net.udp.size).reverse.find? fun i => net.udp[i]?.any fun u =>
    !u.closed && u.bound.any (receives net u.host · dst) && u.remote.all (· == src)
  let lost why := log s!"udp {src} -> {dst}: {data.size} bytes lost ({why})"
  if ← isCut src dst then lost "cut" else
  let some s := target | lost "no socket"
  let u ← getUdp s
  if u.inbox.foldl (· + ·.1.size) data.size > net.config.bufferSize then lost "buffer full" else
  log s!"udp {src} -> {dst}: {data.size} bytes"
  modifyUdp s ({ · with inbox := u.inbox ++ [(data, src)] })
  if u.reader.isNone then
    modifyUdp s ({ · with watchers := [] })
    for cell in u.watchers do resolve cell (.ok ())
  if let some (cell, size) := u.reader then
    if let some r ← tryReceive s size then
      modifyUdp s ({ · with reader := none })
      resolve cell r

def udpSockName (s : Nat) : M (Except IO.Error SocketAddress) :=
  return (← getUdp s).bound.elim (.error Errno.badFileDescriptor) .ok

def udpPeerName (s : Nat) : M (Except IO.Error SocketAddress) := do
  let u ← getUdp s
  if u.bound.isNone then return .error Errno.badFileDescriptor
  return u.remote.elim (.error Errno.notConnected) .ok

/-! ## Names, timers and signals -/

/-- Host names are answered after a millisecond, numeric addresses at once. -/
def getAddrInfo (host : String) (family : Option AddressFamily) : M Nat := do
  let fits (a : IPAddr) := family.all (· == a.family)
  let literal := (IPv4Addr.ofString host).map IPAddr.v4 <|> (IPv6Addr.ofString host).map IPAddr.v6
  if let some a := literal then
    if fits a then return ← finished (.ok #[a])
  let r : Except IO.Error (Array IPAddr) := match (← get).env.dns.lookup host with
    | some addrs => if (addrs.filter fits).isEmpty then .error Errno.unknownName else .ok (addrs.filter fits)
    | none => .error Errno.unknownName
  let cell ← newCell
  schedule ((← get).now + 1000000) (.resolved cell r)
  return cell

/-- Services that everyone knows. -/
def services : List (UInt16 × String) := [(21, "ftp"), (22, "ssh"), (23, "telnet"), (25, "smtp"),
  (53, "domain"), (80, "http"), (110, "pop3"), (123, "ntp"), (143, "imap"), (443, "https")]

def getNameInfo (a : SocketAddress) : M Nat := do
  let host := (← get).env.dns.find? fun (_, addrs) => addrs.contains a.ipAddr
  let cell ← newCell
  schedule ((← get).now + 1000000) (.named cell {
    host := host.elim (toString a.ipAddr) (·.1)
    service := (services.lookup a.port).getD (toString a.port) })
  return cell

def startTimer (ms : Nat) : M Nat := do
  let cell ← newCell
  schedule ((← get).now + ms * 1000000) (.timer cell)
  return cell

def modifyHost (host : Nat) (f : HostState → HostState) : M Unit :=
  modifyNet fun n => { n with hosts := n.hosts.modify host f }

/-- Milliseconds since 1970 according to the host. -/
def wallClock : M Int := do
  let w ← get
  let offset := (w.net.hosts[w.host]?.map (·.clockOffset)).getD 0
  return w.env.startTime + w.now / 1000000 + offset

def newSignalWaiter (signal : Std.Async.Signal) (repeating : Bool) : M Nat := do
  let w ← get
  modifyHost w.host fun h => { h with signals := h.signals.push { process := w.process, signal, repeating } }
  return (w.net.hosts[w.host]?.map (·.signals.size)).getD 0

def modifySignal (s : Nat) (f : SignalWaiter → SignalWaiter) : M Unit := do
  modifyHost (← get).host fun h => { h with signals := h.signals.modify s f }

def isFinished (cell : Nat) : M Bool := return (← get).heap[cell]? matches some (.task (some _) _)

def waitSignal (s : Nat) : M Nat := do
  let w ← get
  let some x := w.net.hosts[w.host]?.bind (·.signals[s]?) | finished (.error Errno.invalidArgument : Except _ Int)
  let last ← match x.cell with
    | some c => if x.repeating && (← isFinished c) then pure none else pure (some c)
    | none => pure none
  if let some c := last then return c
  if x.stopped then return ← finished (.error Errno.promiseDropped : Except _ Int)
  let cell ← newCell
  modifySignal s ({ · with cell })
  return cell

def stopSignal (s : Nat) : M Unit := do
  let w ← get
  let some x := w.net.hosts[w.host]?.bind (·.signals[s]?) | return
  modifySignal s ({ · with stopped := true })
  if let some c := x.cell then resolve c (.error Errno.promiseDropped : Except _ Int)

/-- As in `man 7 signal`, like `Std.Async.Signal`, where it is private. -/
def signalNumber : Std.Async.Signal → Int
  | .sighup => 1 | .sigint => 2 | .sigquit => 3 | .sigtrap => 5 | .sigabrt => 6 | .sigusr1 => 10
  | .sigusr2 => 12 | .sigalrm => 14 | .sigterm => 15 | .sigchld => 17 | .sigcont => 18
  | .sigtstp => 20 | .sigttin => 21 | .sigttou => 22 | .sigurg => 23 | .sigxcpu => 24
  | .sigxfsz => 25 | .sigvtalrm => 26 | .sigprof => 27 | .sigwinch => 28 | .sigio => 29
  | .sigsys => 31

/-- Send a signal to a process. False if it dies of it. -/
def sendSignal (process : Nat) (signal : Std.Async.Signal) : M Bool := do
  let signals := (← get).net.hosts.flatMap (·.signals)
  let listening := signals.filter fun s =>
    s.process == process && s.signal == signal && s.cell.isSome && !s.stopped
  for s in listening do
    if let some c := s.cell then resolve c (.ok (signalNumber signal))
  let ignored := signal matches .sigchld | .sigcont | .sigurg | .sigwinch | .sigtstp | .sigttin | .sigttou
  return ignored || !listening.isEmpty

/-! ## Hosts -/

/-- Close the sockets of a process. -/
def endProcess (process : Nat) : M Unit := do
  let net := (← get).net
  for (t, s) in net.tcp.zipIdx do if t.process == process then closeTcp s
  modifyNet fun n => { n with
    udp := n.udp.map fun u => if u.process == process then { u with closed := true } else u }

/-- A host vanishes from the network without a word. -/
def powerOff (host : Nat) : M Unit := modifyNet fun n => { n with
  tcp := n.tcp.map fun t =>
    if t.host == host then { t with closed := true, wire := [], unsent := .empty } else t
  udp := n.udp.map fun u => if u.host == host then { u with closed := true } else u
  hosts := n.hosts.modify host ({ · with down := true, signals := #[] }) }

def handle : NetEvent → M Unit
  | .arrival s => arrival s
  | .established s => established s
  | .rejected s => reset s
  | .datagram src dst data => datagram src dst data
  | .timer cell => resolve cell (.ok ())
  | .resolved cell r => resolve cell r
  | .named cell r => resolve cell (.ok r)

end Net
end Internal
end IOSim
