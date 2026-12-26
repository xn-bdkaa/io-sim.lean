import IOSim

/-! Network tests. `cornerCases` runs in `IO` and in the simulator, which have to agree. -/

open Conc IOSim Std.Net
open Conc.TCP.Socket (Server Client)

def host (h : UInt8) (port : UInt16 := 0) : SocketAddress := .v4 ⟨.ofParts 127 0 0 h, port⟩
def hostIP (h : UInt8) : IPAddr := (host h).ipAddr

section Programs
variable (m : Type → Type) [MonadConc m] [MonadNet m]

/-! ## Corner cases -/

/-- A listener and the two ends of a connection to it. -/
def connection : m (Server m × Client m × Client m) := do
  let s : Server m ← TCP.Socket.Server.mk
  s.bind (host 1)
  s.listen 8
  let c : Client m ← TCP.Socket.Client.mk
  c.connect (← s.getSockName)
  return (s, c, ← s.accept)

/-- One line per operation, with its result or error. -/
def cornerCases : m (List String) := do
  let out : Ref m (List String) ← mkRef []
  let rec try_ {α} (name : String) (x : m α) (render : α → String) : m Unit := do
    let r ← try render <$> x catch e => pure s!"error: {e}"
    out.modify (s!"{name}: {r}" :: ·)
  let text (b : ByteArray) : String := (String.fromUTF8? b).getD s!"{b.size} bytes"
  let unit (name : String) (x : m Unit) := try_ name x fun _ => "ok"
  let recv (name : String) (c : Client m) := try_ name (c.recv? 100) fun
    | some b => text b
    | none => "eof"
  let send (name : String) (c : Client m) := unit name (c.send "x".toUTF8)
  let settle : m Unit := sleep 30

  let c : Client m ← TCP.Socket.Client.mk
  unit "connect, refused" (c.connect (host 1 9))
  unit "connect again" (c.connect (host 1 9))
  let c : Client m ← TCP.Socket.Client.mk
  send "send, not connected" c
  recv "recv, not connected" c
  unit "shutdown, not connected" c.shutdown
  try_ "peer name, not connected" c.getPeerName toString
  try_ "own name, not bound" c.getSockName toString

  let (s, a, b) ← connection m
  unit "connect twice" (do a.connect (← s.getSockName))
  a.send "hel".toUTF8; a.send "lo".toUTF8; settle
  recv "two sends" b
  try_ "recv nothing" (b.recv? 0) fun _ => "ok"
  let t ← b.recvTask 10
  recv "second recv" b
  b.close
  try_ "recv in progress, closed" (waitOk t) fun _ => "ok"
  recv "recv, closed" b
  send "send, closed" b
  try_ "own name, closed" b.getSockName toString
  recv "recv, peer closed" a
  send "send, peer closed" a; settle
  recv "recv, peer closed again" a
  send "send, peer closed again" a
  send "send, peer closed once more" a

  let (_, a, b) ← connection m
  a.send "unread".toUTF8; b.send "data".toUTF8; settle
  b.close; settle
  recv "peer closed with data unread" a
  recv "  recv again" a
  recv "  and again" a
  send "  send" a
  let (_, a, b) ← connection m
  a.send "unread".toUTF8; b.send "data".toUTF8; settle
  b.close; settle
  send "peer closed with data unread: send" a
  send "  send again" a
  let (_, a, b) ← connection m
  let t ← a.recvTask 10
  a.send "unread".toUTF8; settle; b.close
  try_ "recv in progress, peer closed with data unread" (waitOk t) fun _ => "ok"
  send "  send" a

  let (_, a, b) ← connection m
  unit "shutdown" a.shutdown
  unit "shutdown twice" a.shutdown
  send "send after shutdown" a
  recv "recv, peer shut down" b
  recv "  again" b
  b.send "half".toUTF8
  recv "recv after shutdown" a

  let s : Server m ← TCP.Socket.Server.mk
  try_ "accept, not listening" s.accept fun _ => "ok"
  s.bind (host 1); s.listen 1
  let s2 : Server m ← TCP.Socket.Server.mk
  unit "bind, in use" (do s2.bind (← s.getSockName))
  unit "listen, in use" (s2.listen 1)
  try_ "tryAccept" s.tryAccept fun c => toString c.isSome
  let t ← s.acceptTask
  try_ "second accept" s.accept fun _ => "ok"
  s.close
  try_ "accept in progress, closed" (waitOk t) fun _ => "ok"
  unit "listen, closed" (s.listen 1)
  try_ "accept, closed" s.accept fun _ => "ok"
  let (s, _, _) ← connection m
  let c : Client m ← TCP.Socket.Client.mk
  c.connect (← s.getSockName); settle; s.close; settle
  recv "never accepted, server closed" c
  let (s, _, _) ← connection m
  let c : Client m ← TCP.Socket.Client.mk
  c.bind (host 2); c.connect (← s.getSockName)
  try_ "address of a bound client" (do (← s.accept).getPeerName) (toString ·.ipAddr)

  let (_, a, b) ← connection m
  let big ← a.sendTask (.mk (.replicate 20000000 0)); sleep 200
  try_ "big send done" (hasFinished big) toString
  a.close
  unit "big send, closed" (waitOk big)
  let mut n := 0
  while true do
    match ← b.recv? 1000000 with
    | some d => n := n + d.size
    | none => break
  out.modify (s!"arrived in part: {0 < n && n < 20000000}" :: ·)
  let (_, a, b) ← connection m
  let big ← a.sendTask (.mk (.replicate 20000000 0))
  let mut got := 0
  while got < 20000000 do got := got + ((← b.recv? 1000000).map (·.size)).getD 0
  unit "big send, received" (waitOk big)

  let u : UDP.Socket m ← UDP.Socket.mk
  let v : UDP.Socket m ← UDP.Socket.mk
  let receive (name : String) (size : UInt64) := try_ name (v.recv size) fun (b, _) => text b
  unit "udp: send, no address" (u.send "x".toUTF8)
  try_ "udp: own name, not bound" u.getSockName toString
  v.bind (host 1)
  let addr ← v.getSockName
  unit "udp: send" (u.send "hello".toUTF8 addr)
  receive "udp: recv, too small" 2
  unit "udp: send" (u.send "hey".toUTF8 addr)
  receive "udp: recv" 10
  try_ "udp: own name" u.getSockName (toString ·.ipAddr)
  try_ "udp: peer name, not connected" u.getPeerName toString
  unit "udp: send nothing" (u.send .empty addr)
  receive "udp: recv nothing" 10
  unit "udp: send too much" (u.send (.mk (.replicate 70000 0)) addr)
  unit "udp: connect" (u.connect addr)
  unit "udp: send, connected" (u.send "hi".toUTF8)
  receive "udp: recv" 10
  unit "udp: send with address, connected" (u.send "x".toUTF8 addr)
  let _ ← v.recvTask 10
  receive "udp: second recv" 10
  return (← out.get).reverse

/-! ## Protocols -/

/-- Receive exactly `n` bytes, or do a single `recv?` if `sloppy`. -/
def receive (sloppy : Bool) (c : Client m) (n : Nat) : m ByteArray := do
  let mut buf := ByteArray.empty
  while buf.size < n do
    match ← c.recv? (n - buf.size).toUInt64 with
    | some b => buf := buf ++ b
    | none => throw (.userError "connection closed early")
    if sloppy then return buf
  return buf

/-- Echo five messages of ten bytes over TCP. -/
def tcpEcho (sloppy : Bool) : m Bool := do
  let s : Server m ← TCP.Socket.Server.mk
  s.bind (host 1); s.listen 8
  let addr ← s.getSockName
  let server ← asTask do
    let c ← s.accept
    for _ in [0:5] do c.send (← receive m sloppy c 10)
    c.close
  let c : Client m ← TCP.Socket.Client.mk
  c.bind (host 2)
  c.connect addr
  let mut ok := true
  for i in [0:5] do
    let msg := ByteArray.mk (.replicate 10 i.toUInt8)
    c.send msg
    ok := ok && (← receive m sloppy c 10) == msg
  waitOk server
  c.close; s.close
  return ok

/-- Add `0, ..., n - 1` to a sum kept by a UDP server, which acknowledges each request.
`retry`: send again if there is no answer. `dedup`: the server ignores repeated requests. -/
def udpSum (retry dedup : Bool) (n : Nat) : m Nat := do
  let server : UDP.Socket m ← UDP.Socket.mk
  server.bind (host 1)
  let sum : Ref m Nat ← mkRef 0
  let _ ← asTask (prio := .dedicated) do
    let mut next := 0
    while true do
      let (req, from?) ← server.recv 100
      let i := (req.get! 0).toNat
      if !dedup || i == next then
        sum.modify (· + i)
        next := i + 1
      server.send req from?
  let c : UDP.Socket m ← UDP.Socket.mk
  c.bind (host 2)
  c.connect (← server.getSockName)
  let mut answer ← c.recvTask 100
  for i in [0:n] do
    let req := ByteArray.mk #[i.toUInt8]
    c.send req
    let mut acked := false
    while !acked do
      match ← waitTimeout answer 200 with
      | some (r, _) =>
        acked := r == req
        answer ← c.recvTask 100
      | none =>
        if !retry then throw (.userError "no answer")
        c.send req
  sum.get

end Programs

/-! ## Simulation -/

namespace NetTests
def yields [BEq α] (a : α) (r : SimResult α) : Bool := r.value? == some a
def fails (s : String) (r : SimResult α) : Bool :=
  match r.outcome with | .error e => (toString e).startsWith s | _ => false
def hostile : Config := { network := .hostile }
def lossy : Config := { network := { link := { loss := 30 } } }

#guard yields true (runSim fun _ => tcpEcho _ false)
#guard yields 10 (runSim fun _ => udpSum _ false false 5)
#guard explore (fun _ => tcpEcho _ false) (yields true) (maxDeviations := 1) |>.isPassed

-- On a good network both of these bugs are invisible.
#guard yields true (runSim fun _ => tcpEcho _ true)
#guard !(fuzz (fun _ => tcpEcho _ true) (yields true) hostile (runs := 50)).isPassed
#guard !(fuzz (fun _ => udpSum _ false true 5) (yields 10) hostile (runs := 50)).isPassed
#guard !(fuzz (fun _ => udpSum _ true false 5) (yields 10) hostile (runs := 50)).isPassed
-- The correct protocols survive.
#guard fuzz (fun _ => tcpEcho _ false) (yields true) hostile (runs := 200) |>.isPassed
#guard fuzz (fun _ => udpSum _ true true 5) (yields 10) hostile (runs := 200) |>.isPassed
#guard fuzz (fun _ => tcpEcho _ false) (yields true) lossy (runs := 100) |>.isPassed

-- Counterexamples can be replayed.
#guard match (fuzz (fun _ => tcpEcho _ true) (yields true) hostile).counterexample? with
  | some r => (runSim (fun _ => tcpEcho _ true) { hostile with seed := r.seed } r.schedule).trace
      == r.trace
  | none => false

/-- Cut host 1 from host 2, run `x` on a connection between them, given the listener. -/
def withCut (x : Server (IOSim σ) → Client (IOSim σ) → Client (IOSim σ) → IOSim σ α) :
    IOSim σ α := do
  let s : Server (IOSim σ) ← TCP.Socket.Server.mk
  s.bind (host 1); s.listen 8
  let c : Client (IOSim σ) ← TCP.Socket.Client.mk
  c.bind (host 2); c.connect (← s.getSockName)
  let d ← s.accept
  Network.cut [hostIP 1] [hostIP 2]
  x s c d

-- Connecting gives up after 127 seconds, sending after about 15 minutes, as on Linux.
#guard let r := runSim fun _ => withCut fun s _ _ => do
    let c : Client (IOSim _) ← TCP.Socket.Client.mk
    c.bind (host 2); c.connect (← s.getSockName)
  fails "time expired" r && r.time / 10^9 == 127
#guard let r := runSim fun _ => withCut fun _ c _ => do c.send "x".toUTF8; let _ ← c.recv? 10
  fails "time expired" r && r.time / 10^9 == 924
-- Without anything in flight, nobody notices.
#guard (runSim fun _ => withCut fun _ c _ => c.recv? 10).outcome matches .deadlock _
-- Once healed, the data arrives, by retransmission.
#guard let r := runSim fun _ => withCut fun _ c d => do
    c.send "x".toUTF8
    let t ← d.recvTask 10
    let early ← waitTimeout t 5000
    Network.heal
    return (early.isNone, (← waitOk t).isSome)
  yields (true, true) r && r.time / 10^9 < 15
-- Other hosts are not affected.
#guard yields true (runSim fun _ => withCut fun s _ _ => do
  let c : Client (IOSim _) ← TCP.Socket.Client.mk
  c.bind (host 3); c.connect (← s.getSockName)
  return true)
-- Links can differ: 40 ms each way to host 2.
#guard (runSim fun σ => (do
  Network.setLink (hostIP 1) (hostIP 2) { minDelay := 40000 }
  let u : UDP.Socket (IOSim σ) ← UDP.Socket.mk
  let v : UDP.Socket (IOSim σ) ← UDP.Socket.mk
  u.bind (host 1); v.bind (host 2)
  u.send "x".toUTF8 (← v.getSockName)
  let _ ← v.recv 10 : IOSim σ Unit)).time == 40 * 10^6


/-- Each side sends `n` bytes before it reads. -/
def bothSendFirst (n : Nat) : IOSim σ Unit := do
  let (_, a, b) ← connection _
  let talk (c : Client (IOSim σ)) : IOSim σ Unit := do
    c.send (.mk (.replicate n 0))
    let _ ← receive _ false c n
  let t ← asTask (talk a)
  talk b
  waitOk t

-- This works until the messages outgrow the buffers.
#guard yields () (runSim (config := { network := { bufferSize := 1000 } }) fun _ => bothSendFirst 1000)
#guard (runSim (config := { network := { bufferSize := 1000 } }) fun _ => bothSendFirst 1001).outcome
  matches .deadlock _

/-! ## `IO` -/

/-- Compare the simulator with reality. -/
def main : IO Bool := do
  let real ← cornerCases IO
  let sim := (runSim fun _ => cornerCases _)
  let some sim := sim.value? | IO.println "FAIL cornerCases: did not finish in the simulator"; return false
  let mut same := 0
  for (r, s) in real.zip sim do
    if r == s then same := same + 1 else IO.println s!"  in IO:         {r}\n  in simulation: {s}"
  let ok := same == real.length && real.length == sim.length
  IO.println s!"{if ok then "ok  " else "FAIL"} cornerCases: {same} of {real.length} agree"
  let echo ← tcpEcho IO false
  IO.println s!"{if echo then "ok  " else "FAIL"} tcpEcho"
  let sum ← udpSum IO true true 5
  IO.println s!"{if sum == 10 then "ok  " else "FAIL"} udpSum: {sum}"
  return ok && echo && sum == 10
end NetTests
