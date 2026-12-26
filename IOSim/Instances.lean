import IOSim.Core
import IOSim.Sync
import IOSim.NetClasses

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

private def tryNet (name : String) (act : StateM World (Except IO.Error α)) : IOSim σ α := do
  match ← netOp name act with
  | .ok a => return a
  | .error e => throw e

private def startNet (α : Type) (wrap : α → β) (name : String) (act : StateM World Nat) :
    IOSim σ (Task σ (Except IO.Error β)) := do
  return netTask (← netOp name act) wrap

instance : MonadNet (IOSim σ) where
  TcpServer := TcpSocket σ
  TcpClient := TcpSocket σ
  UdpSocket := UdpSocket σ
  serverMk := return ⟨← netOp "new tcp server" Net.newTcp⟩
  serverBind s a := tryNet s!"bind tcp {a}" (Net.tcpBind s.id a)
  serverListen s n := tryNet "listen" (Net.listen s.id n.toNat)
  serverAcceptTask s := startNet Nat .mk "accept" (Net.accept s.id)
  serverTryAccept s := do return (← tryNet "tryAccept" (Net.tryAccept s.id)).map .mk
  serverClose s := netOp "close tcp server" (Net.closeTcp s.id)
  serverSockName s := tryNet "getSockName" (Net.tcpSockName s.id)
  clientMk := return ⟨← netOp "new tcp client" Net.newTcp⟩
  clientBind s a := tryNet s!"bind tcp {a}" (Net.tcpBind s.id a)
  clientConnectTask s a := startNet Unit id s!"connect to {a}" (Net.connect s.id a)
  clientSendTask s d := startNet Unit id s!"send {d.size} bytes" (Net.tcpSend s.id d)
  clientRecvTask s n := startNet (Option ByteArray) id "recv?" (Net.tcpRecv s.id n.toNat)
  clientShutdownTask s := startNet Unit id "shutdown" (Net.shutdown s.id)
  clientClose s := netOp "close tcp client" (Net.closeTcp s.id)
  clientSockName s := tryNet "getSockName" (Net.tcpSockName s.id)
  clientPeerName s := tryNet "getPeerName" (Net.tcpPeerName s.id)
  udpMk := return ⟨← netOp "new udp socket" Net.newUdp⟩
  udpBind s a := tryNet s!"bind udp {a}" (Net.udpBind s.id a)
  udpConnect s a := tryNet s!"connect udp to {a}" (Net.udpConnect s.id a)
  udpSendTask s d a := startNet Unit id s!"send {d.size} bytes" do
    Net.finished (← Net.udpSend s.id d a)
  udpRecvTask s n := startNet (ByteArray × Option SocketAddress) id "recv" (Net.udpRecv s.id n.toNat)
  udpSockName s := tryNet "getSockName" (Net.udpSockName s.id)
  udpPeerName s := tryNet "getPeerName" (Net.udpPeerName s.id)

/-! ### Faults, for the test around a program -/

namespace Network

/-- Cut the links between every host in `a` and every host in `b`. -/
def cut (a b : List IPAddr) : IOSim σ Unit := netOp s!"cut {a} from {b}" <| Net.modifyNet fun n =>
  { n with cuts := a.flatMap (fun x => b.map (x, ·)) ++ n.cuts }

/-- Repair every link that was cut. -/
def heal : IOSim σ Unit := netOp "heal" <| Net.modifyNet ({ · with cuts := [] })

/-- Change the link between two hosts, in both directions. -/
def setLink (a b : IPAddr) (link : Link) : IOSim σ Unit :=
  netOp s!"change link {a} - {b}" <| Net.modifyNet fun n => { n with links := (a, b, link) :: n.links }

end Network
end IOSim
