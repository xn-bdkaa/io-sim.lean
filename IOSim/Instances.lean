import IOSim.Core
import IOSim.Sync
import IOSim.NetClasses
import IOSim.FSClasses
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

instance : MonadNet (IOSim σ) where
  TcpServer := TcpSocket σ
  TcpClient := TcpSocket σ
  UdpSocket := UdpSocket σ
  serverMk := return ⟨← worldOp "new tcp server" Net.newTcp⟩
  serverBind s a := tryWorld s!"bind tcp {a}" (Net.tcpBind s.id a)
  serverListen s n := tryWorld "listen" (Net.listen s.id n.toNat)
  serverAcceptTask s := startNet Nat .mk "accept" (Net.accept s.id)
  serverTryAccept s := do return (← tryWorld "tryAccept" (Net.tryAccept s.id)).map .mk
  serverClose s := worldOp "close tcp server" (Net.closeTcp s.id)
  serverSockName s := tryWorld "getSockName" (Net.tcpSockName s.id)
  clientMk := return ⟨← worldOp "new tcp client" Net.newTcp⟩
  clientBind s a := tryWorld s!"bind tcp {a}" (Net.tcpBind s.id a)
  clientConnectTask s a := startNet Unit id s!"connect to {a}" (Net.connect s.id a)
  clientSendTask s d := startNet Unit id s!"send {d.size} bytes" (Net.tcpSend s.id d)
  clientRecvTask s n := startNet (Option ByteArray) id "recv?" (Net.tcpRecv s.id n.toNat)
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

instance : MonadFS (IOSim σ) where
  Handle := FileHandle σ
  openHandle p mode := return ⟨← tryWorld s!"open {p}" (Disk.openHandle p mode)⟩
  handleWrite h d := tryWorld s!"write {d.size} bytes to buffer" (Disk.write h.id d)
  handleFlush h := tryWorld "flush" (Disk.flush h.id)
  handleRead h n := tryWorld "read" (Disk.read h.id n.toNat)
  readBinFile p := tryWorld s!"read {p}" (Disk.readFile p)
  writeBinFile p d := do
    let f ← tryWorld s!"truncate {p}" (Disk.truncateFile p)
    worldOp s!"write {d.size} bytes to {p}" (Disk.fileOp f (.write 0 d))
  rename a b := tryWorld s!"rename {a} to {b}" (Disk.rename a b)
  removeFile p := tryWorld s!"remove {p}" (Disk.removeFile p)
  pathExists p := worldOp s!"exists {p}" do return (← Disk.lookup p).isSome
  syncPath p := do
    let ms ← worldOp s!"start sync {p}" (Net.random 1 10)
    -- Until it has taken this time, nothing is certain.
    Conc.sleep ms.toUInt32
    worldOp s!"sync {p}" (Disk.syncPath p)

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
  stopHost h.id s!"kill process on {h.ip}" fun w => (Net.endProcess h.id w).2

/-- Cut the power. Peers are not told, and files lose what was not synced, see `IOSim.Disk`. -/
def powerOff (h : Host σ) : IOSim σ Unit :=
  stopHost h.id s!"power failure on {h.ip}" fun w =>
    let (_, w') := (do Net.powerOff h.id; Disk.powerFailure : StateM World Unit) { w with host := h.id }
    { w' with host := w.host }

end Host
end IOSim
