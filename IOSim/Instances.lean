import IOSim.Core
import IOSim.Sync
import IOSim.NetClasses
import IOSim.FSClasses
import IOSim.SystemClasses
import IOSim.Disk

open Conc in
instance : MonadChannel (IOSim σ) where
  CloseableChannel := ChannelImpl.Channel (IOSim σ)
  new := ChannelImpl.new
  trySend := ChannelImpl.trySend
  send := ChannelImpl.send
  close := ChannelImpl.close
  isClosed := ChannelImpl.isClosed
  tryRecv := ChannelImpl.tryRecv
  recv := ChannelImpl.recv
  recvSelector := ChannelImpl.recvSelector

/-! ## Network -/

namespace IOSim
open Internal Std.Net

structure TcpSocket (σ : Type) where
  private mk ::
  private id : Nat

structure UdpSocket (σ : Type) where
  private mk ::
  private id : Nat

private def tryWorld (name : String) (act : StateM World (Except IO.Error α)) : IOSim σ α := do
  match ← worldOp name act with
  | .ok a => return a
  | .error e => throw e

private def startNet (α : Type) (wrap : α → β) (name : String) (act : StateM World Nat) :
    IOSim σ (Task σ (Except IO.Error β)) := do
  return netTask (← worldOp name act) wrap

/-- The selector for something that can be tried without waiting, given `ready`, and a cell that
tells when it might be worth it. -/
private def selector (name : String) (ready : StateM World Bool) (watch : StateM World Nat)
    (get : IOSim σ α) : Conc.Selector (IOSim σ) α where
  tryFn := do if ← worldOp s!"try {name}" ready then some <$> get else return none
  registerFn w := register w
  unregisterFn := pure ()
where
  register (w : Conc.Waiter (IOSim σ) α) : IOSim σ Unit := do
    let t : Task σ (Except IO.Error Unit) ← startNet Unit id s!"watch for {name}" watch
    Conc.chainTask t fun _ => do
      -- The race comes first: whoever loses must not take anything.
      w.race (n := IOSim σ) (pure ()) fun p => do
        p.resolve (← try .ok <$> get catch e => pure (.error e))

instance : MonadNet (IOSim σ) where
  TcpServer := TcpSocket σ
  TcpClient := TcpSocket σ
  UdpSocket := UdpSocket σ
  serverMk := return ⟨← worldOp "new tcp server" Net.newTcp⟩
  serverBind s a := tryWorld s!"bind tcp {a}" (Net.tcpBind s.id a)
  serverListen s n := tryWorld "listen" (Net.listen s.id n.toNat)
  serverAcceptTask s := startNet Nat .mk "accept" (Net.accept s.id)
  serverTryAccept s := do return (← tryWorld "tryAccept" (Net.tryAccept s.id)).map .mk
  serverAcceptSelector s := selector "accept" (return (← Net.getTcp s.id).queue.isEmpty == false)
    (Net.watchAccept s.id) do
      Conc.waitOk (m := IOSim σ) (← startNet Nat TcpSocket.mk "accept" (Net.accept s.id))
  serverClose s := worldOp "close tcp server" (Net.closeTcp s.id)
  serverSockName s := tryWorld "getSockName" (Net.tcpSockName s.id)
  clientMk := return ⟨← worldOp "new tcp client" Net.newTcp⟩
  clientBind s a := tryWorld s!"bind tcp {a}" (Net.tcpBind s.id a)
  clientConnectTask s a := startNet Unit id s!"connect to {a}" (Net.connect s.id a)
  clientSendTask s d := startNet Unit id s!"send {d.size} bytes" (Net.tcpSend s.id d)
  clientRecvTask s n := startNet (Option ByteArray) id "recv?" (Net.tcpRecv s.id n.toNat)
  clientRecvSelector s n := selector "recv?" (Net.tcpReadable s.id) (Net.watchTcp s.id) do
    Conc.waitOk (m := IOSim σ)
      (← startNet (Option ByteArray) id "recv?" (Net.tcpRecv s.id n.toNat))
  clientShutdownTask s := startNet Unit id "shutdown" (Net.shutdown s.id)
  clientClose s := worldOp "close tcp client" (Net.closeTcp s.id)
  clientSockName s := tryWorld "getSockName" (Net.tcpSockName s.id)
  clientPeerName s := tryWorld "getPeerName" (Net.tcpPeerName s.id)
  udpMk := return ⟨← worldOp "new udp socket" Net.newUdp⟩
  udpBind s a := tryWorld s!"bind udp {a}" (Net.udpBind s.id a)
  udpConnect s a := tryWorld s!"connect udp to {a}" (Net.udpConnect s.id a)
  udpSendTask s d a := startNet Unit id s!"send {d.size} bytes" do
    Net.finished (← Net.udpSend s.id d a)
  udpRecvTask s n := startNet (ByteArray × Option SocketAddress) id "recv" (Net.udpRecv s.id n.toNat)
  udpRecvSelector s n := selector "recv" (Net.udpReadable s.id) (Net.watchUdp s.id) do
    Conc.waitOk (m := IOSim σ)
      (← startNet (ByteArray × Option SocketAddress) id "recv" (Net.udpRecv s.id n.toNat))
  getAddrInfoTask h _ f := startNet (Array IPAddr) id s!"look up {h}" (Net.getAddrInfo h f)
  udpSockName s := tryWorld "getSockName" (Net.udpSockName s.id)
  udpPeerName s := tryWorld "getPeerName" (Net.udpPeerName s.id)

/-! ### Faults, for the test around a program -/

namespace Network

/-- Cut the links between every host in `a` and every host in `b`. -/
def cut (a b : List IPAddr) : IOSim σ Unit := worldOp s!"cut {a} from {b}" <| Net.modifyNet fun n =>
  { n with cuts := a.flatMap (fun x => b.map (x, ·)) ++ n.cuts }

/-- Repair every link that was cut. -/
def heal : IOSim σ Unit := worldOp "heal" <| Net.modifyNet ({ · with cuts := [] })

/-- Change the link between two hosts, in both directions. -/
def setLink (a b : IPAddr) (link : Link) : IOSim σ Unit :=
  worldOp s!"change link {a} - {b}" <| Net.modifyNet fun n => { n with links := (a, b, link) :: n.links }

end Network

/-! ## Files -/

structure FileHandle (σ : Type) where
  private mk ::
  private id : Nat

private def lockHandle (h : FileHandle σ) (exclusive : Bool) : Nat → IOSim σ Unit
  | 0 => throw (.userError "internal error: lock")
  | n + 1 => do
    let watch : StateM World (Option Nat) := do
      if ← Disk.tryLock h.id exclusive then return none else some <$> Disk.watchLock h.id
    if let some cell ← worldOp "lock file" watch then
      let t : Task σ (Except IO.Error Unit) := netTask cell id
      discard (Conc.wait (m := IOSim σ) t)
      lockHandle h exclusive n

instance : MonadFS (IOSim σ) where
  Handle := FileHandle σ
  openHandle p mode := return ⟨← tryWorld s!"open {p}" (Disk.openHandle p mode)⟩
  handleWrite h d := tryWorld s!"write {d.size} bytes to buffer" (Disk.write h.id d)
  handleFlush h := tryWorld "flush" (Disk.flush h.id)
  handleRead h n := tryWorld "read" (Disk.read h.id n.toNat)
  handleGetLine h := tryWorld "getLine" (Disk.getLine h.id)
  handleRewind h := tryWorld "rewind" (Disk.rewind h.id)
  handleTruncate h := tryWorld "truncate" (Disk.truncate h.id)
  handleLock h exclusive := lockHandle h exclusive 1000000
  handleTryLock h exclusive := worldOp "try to lock file" (Disk.tryLock h.id exclusive)
  handleUnlock h := worldOp "unlock file" (Disk.unlock h.id)
  readBinFile p := tryWorld s!"read {p}" (Disk.readFile p)
  writeBinFile p d := do
    -- Two steps, as a crash can come in between.
    let f ← tryWorld s!"truncate {p}" (Disk.openFile p .write)
    tryWorld s!"write {d.size} bytes to {p}" (Disk.writeAt f 0 d)
  rename a b := tryWorld s!"rename {a} to {b}" (Disk.rename a b)
  renameIfNew a b := tryWorld s!"rename {a} to new {b}" (Disk.rename a b (replace := false))
  hardLink a b := tryWorld s!"link {b} to {a}" (Disk.hardLink a b)
  removeFile p := tryWorld s!"remove {p}" (Disk.removeFile p)
  pathExists p := worldOp s!"exists {p}" (Disk.exists_ p)
  metadata p := tryWorld s!"metadata of {p}" (Disk.metadata p)
  createDir p := tryWorld s!"create directory {p}" (Disk.createDir p)
  removeDir p := tryWorld s!"remove directory {p}" (Disk.removeDir p)
  readDir p := tryWorld s!"list {p}" (Disk.readDir p)
  createTempFile := do
    let (h, p) ← tryWorld "create temporary file" do
      let p ← Disk.createTemp false
      return (← Disk.openHandle p .write).map (·, p)
    return (⟨h⟩, p)
  createTempDir := worldOp "create temporary directory" (Disk.createTemp true)
  syncPath p := do
    let ms ← worldOp s!"start sync {p}" (Net.random 1 10)
    -- Until it has taken this time, nothing is certain.
    Conc.sleep ms.toUInt32
    tryWorld s!"sync {p}" (Disk.syncPath p)

/-! ## The system -/

structure SignalWaiter (σ : Type) where
  private mk ::
  private id : Nat

instance : MonadSystem (IOSim σ) where
  eprintln := printError
  readLine := worldOp "readLine" do
    let w ← get
    match w.env.stdin with
    | [] => return ""
    | line :: stdin => set { w with env := { w.env with stdin } }; return line ++ "\n"
  getEnv name := worldOp s!"getEnv {name}" do return (← get).env.variables.lookup name
  getTimestamp := worldOp "getTimestamp" do
    return .ofMillisecondsSinceUnixEpoch (.ofInt (← Net.wallClock))
  getRandomBytes n := worldOp s!"{n} random bytes" do
    let mut b := ByteArray.empty
    for _ in [0:n.toNat] do b := b.push (← Net.random 0 255).toUInt8
    return b
  exit := exit
  processOutput args := tryWorld s!"run {args.cmd}" do return (← get).env.runProcess args
  SignalWaiter := SignalWaiter σ
  newSignalWaiter s r := return ⟨← worldOp s!"new waiter for {repr s}" (Net.newSignalWaiter s r)⟩
  waitSignal w := startNet Int id "wait for signal" (Net.waitSignal w.id)
  stopSignal w := worldOp "stop waiting for signal" (Net.stopSignal w.id)

/-! ## Hosts -/

/-- A simulated machine with an address and a disk. It runs one process at a time, which has its
own pool of `Config.workers` workers. For tests; `IO` has no counterpart. -/
structure Host (σ : Type) where
  private mk ::
  private id : Nat
  ip : IPAddr

namespace Host

/-- A machine with an empty disk. The address must not be in use by another one. -/
def new (ip : IPAddr) : IOSim σ (Host σ) := do
  let id ← tryWorld s!"new host {ip}" do
    let w ← get
    if w.net.hosts.any (·.ip == some ip) then return .error Errno.addressInUse
    set { w with
      net := { w.net with hosts := w.net.hosts.push { ip } }, disks := w.disks.push {} }
    return .ok w.disks.size
  return { id, ip }

/-- Start a process, after a power failure by booting the machine. It should set up its state from
the disk: what it shares through references with the outside is not lost in a crash. An exception
escaping `main` ends the whole simulation. Throws if a process is running. -/
def start (h : Host σ) (main : IOSim σ Unit) : IOSim σ Unit :=
  startHost h.id (fun w => { w with
    net := { w.net with hosts := w.net.hosts.modify h.id ({ · with down := false }) } }) main

/-- End the process, as by `kill -9`. The operating system closes its sockets and keeps the files as
they are; only what handles have buffered is lost. -/
def kill (h : Host σ) : IOSim σ Unit :=
  stopHost h.id s!"kill process on {h.ip}" fun w =>
    let (_, w') := (do Net.endProcess h.id; Disk.endProcess : StateM World Unit) { w with host := h.id }
    { w' with host := w.host }

/-- Send a signal to the process. If it does not wait for it, the default action applies, which is to
do nothing for some signals, and to end the process for the others. -/
def signal (h : Host σ) (s : Std.Async.Signal) : IOSim σ Unit := do
  if !(← worldOp s!"send {repr s} to {h.ip}" (Net.sendSignal h.id s)) then h.kill

/-- Set how many milliseconds the wall clock is ahead of the true time. -/
def setClock (h : Host σ) (ahead : Int) : IOSim σ Unit :=
  worldOp s!"set clock of {h.ip} {ahead}ms ahead" (Net.modifyHost h.id ({ · with clockOffset := ahead }))

/-- Whether writing files fails for lack of space. -/
def setDiskFull (h : Host σ) (full : Bool) : IOSim σ Unit :=
  worldOp s!"set disk of {h.ip} full: {full}" <| modify fun w => { w with
    disks := w.disks.modify h.id ({ · with full }) }

/-- Cut the power. Peers are not told, and files lose what was not synced, see `IOSim.Disk`. -/
def powerOff (h : Host σ) : IOSim σ Unit :=
  stopHost h.id s!"power failure on {h.ip}" fun w =>
    let (_, w') := (do Net.powerOff h.id; Disk.powerFailure : StateM World Unit) { w with host := h.id }
    { w' with host := w.host }

end Host
end IOSim
