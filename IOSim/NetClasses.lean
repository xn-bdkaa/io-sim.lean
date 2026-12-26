import Std.Net.Addr
import Std.Async.DNS
import IOSim.Select

/-!
# Sockets, abstracted over the monad

`MonadNet m` has the sockets of `Std.Async.TCP` and `Std.Async.UDP`. Where those return `Async α`,
the functions here come in two forms: one that waits, such as `recv?`, and one that returns a task,
such as `recvTask`. As in `Std`, at most one receive or accept may be in progress on a socket.
-/

open Std.Net

/-- The operations ending in `Task` are the ones that take time. -/
class MonadNet (m : Type → Type) [MonadConc m] where
  TcpServer : Type
  TcpClient : Type
  UdpSocket : Type
  serverMk : m TcpServer
  serverBind : TcpServer → SocketAddress → m Unit
  serverListen : TcpServer → UInt32 → m Unit
  serverAcceptTask : TcpServer → m (MonadConc.Task m (Except IO.Error TcpClient))
  serverTryAccept : TcpServer → m (Option TcpClient)
  serverAcceptSelector : TcpServer → Conc.Selector m TcpClient
  serverClose : TcpServer → m Unit
  serverSockName : TcpServer → m SocketAddress
  clientMk : m TcpClient
  clientBind : TcpClient → SocketAddress → m Unit
  clientConnectTask : TcpClient → SocketAddress → m (MonadConc.Task m (Except IO.Error Unit))
  clientSendTask : TcpClient → ByteArray → m (MonadConc.Task m (Except IO.Error Unit))
  clientRecvTask : TcpClient → UInt64 → m (MonadConc.Task m (Except IO.Error (Option ByteArray)))
  clientRecvSelector : TcpClient → UInt64 → Conc.Selector m (Option ByteArray)
  clientShutdownTask : TcpClient → m (MonadConc.Task m (Except IO.Error Unit))
  clientClose : TcpClient → m Unit
  clientSockName : TcpClient → m SocketAddress
  clientPeerName : TcpClient → m SocketAddress
  udpMk : m UdpSocket
  udpBind : UdpSocket → SocketAddress → m Unit
  udpConnect : UdpSocket → SocketAddress → m Unit
  udpSendTask : UdpSocket → ByteArray → Option SocketAddress →
    m (MonadConc.Task m (Except IO.Error Unit))
  udpRecvTask : UdpSocket → UInt64 →
    m (MonadConc.Task m (Except IO.Error (ByteArray × Option SocketAddress)))
  udpRecvSelector : UdpSocket → UInt64 → Conc.Selector m (ByteArray × Option SocketAddress)
  udpSockName : UdpSocket → m SocketAddress
  udpPeerName : UdpSocket → m SocketAddress
  getAddrInfoTask : (host service : String) → Option AddressFamily →
    m (MonadConc.Task m (Except IO.Error (Array IPAddr)))
  getNameInfoTask : SocketAddress → m (MonadConc.Task m (Except IO.Error Std.Async.DNS.NameInfo))

namespace Conc
variable {m : Type → Type} [MonadConc m]

variable [MonadNet m]

namespace TCP.Socket

abbrev Server (m : Type → Type) [MonadConc m] [MonadNet m] : Type := MonadNet.TcpServer m
abbrev Client (m : Type → Type) [MonadConc m] [MonadNet m] : Type := MonadNet.TcpClient m

namespace Server
def mk : m (Server m) := MonadNet.serverMk
def bind (s : Server m) (addr : SocketAddress) : m Unit := MonadNet.serverBind s addr
def listen (s : Server m) (backlog : UInt32) : m Unit := MonadNet.serverListen s backlog
def acceptTask (s : Server m) : m (Conc.Task m (Except IO.Error (Client m))) :=
  MonadNet.serverAcceptTask s
def accept (s : Server m) : m (Client m) := do waitOk (← s.acceptTask)
def tryAccept (s : Server m) : m (Option (Client m)) := MonadNet.serverTryAccept s
def acceptSelector (s : Server m) : Selector m (Client m) := MonadNet.serverAcceptSelector s
def close (s : Server m) : m Unit := MonadNet.serverClose s
def getSockName (s : Server m) : m SocketAddress := MonadNet.serverSockName s
end Server

namespace Client
def mk : m (Client m) := MonadNet.clientMk
def bind (s : Client m) (addr : SocketAddress) : m Unit := MonadNet.clientBind s addr
def connectTask (s : Client m) (addr : SocketAddress) :
    m (Conc.Task m (Except IO.Error Unit)) := MonadNet.clientConnectTask s addr
def connect (s : Client m) (addr : SocketAddress) : m Unit := do waitOk (← s.connectTask addr)
def sendTask (s : Client m) (data : ByteArray) : m (Conc.Task m (Except IO.Error Unit)) :=
  MonadNet.clientSendTask s data
/-- Returns once the data is buffered, which does not mean that the peer has got it. -/
def send (s : Client m) (data : ByteArray) : m Unit := do waitOk (← s.sendTask data)
def recvTask (s : Client m) (size : UInt64) :
    m (Conc.Task m (Except IO.Error (Option ByteArray))) := MonadNet.clientRecvTask s size
/-- Some of the available data, or `none` at the end of the stream. -/
def recv? (s : Client m) (size : UInt64) : m (Option ByteArray) := do waitOk (← s.recvTask size)
def recvSelector (s : Client m) (size : UInt64) : Selector m (Option ByteArray) :=
  MonadNet.clientRecvSelector s size
def shutdownTask (s : Client m) : m (Conc.Task m (Except IO.Error Unit)) :=
  MonadNet.clientShutdownTask s
/-- Send no more, which the peer sees as the end of the stream. -/
def shutdown (s : Client m) : m Unit := do waitOk (← s.shutdownTask)
def close (s : Client m) : m Unit := MonadNet.clientClose s
def getSockName (s : Client m) : m SocketAddress := MonadNet.clientSockName s
def getPeerName (s : Client m) : m SocketAddress := MonadNet.clientPeerName s
end Client
end TCP.Socket

namespace UDP

abbrev Socket (m : Type → Type) [MonadConc m] [MonadNet m] : Type := MonadNet.UdpSocket m

namespace Socket
def mk : m (Socket m) := MonadNet.udpMk
def bind (s : Socket m) (addr : SocketAddress) : m Unit := MonadNet.udpBind s addr
def connect (s : Socket m) (addr : SocketAddress) : m Unit := MonadNet.udpConnect s addr
def sendTask (s : Socket m) (data : ByteArray) (addr : Option SocketAddress := none) :
    m (Conc.Task m (Except IO.Error Unit)) := MonadNet.udpSendTask s data addr
def send (s : Socket m) (data : ByteArray) (addr : Option SocketAddress := none) : m Unit := do
  waitOk (← s.sendTask data addr)
def recvTask (s : Socket m) (size : UInt64) :
    m (Conc.Task m (Except IO.Error (ByteArray × Option SocketAddress))) :=
  MonadNet.udpRecvTask s size
def recv (s : Socket m) (size : UInt64) : m (ByteArray × Option SocketAddress) := do
  waitOk (← s.recvTask size)
def recvSelector (s : Socket m) (size : UInt64) :
    Selector m (ByteArray × Option SocketAddress) := MonadNet.udpRecvSelector s size
def getSockName (s : Socket m) : m SocketAddress := MonadNet.udpSockName s
def getPeerName (s : Socket m) : m SocketAddress := MonadNet.udpPeerName s
end Socket
end UDP

/-- Look up the addresses of a host. -/
def DNS.getAddrInfo (host service : String) (family : Option AddressFamily := none) :
    m (Array IPAddr) := do
  waitOk (← MonadNet.getAddrInfoTask host service family)

/-- Look up the names of a host and a service, or write them as numbers if they have none. -/
def DNS.getNameInfo (address : SocketAddress) : m Std.Async.DNS.NameInfo := do
  waitOk (← MonadNet.getNameInfoTask address)
end Conc
