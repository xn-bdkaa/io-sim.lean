import Std.Async.TCP
import Std.Async.UDP
import IOSim.NetClasses
import IOSim.FSClasses

/-! # Running for real: every operation is the one from `IO` or `Std` -/

instance : MonadConc IO where
  Ref := IO.Ref
  mkRef a := IO.mkRef a
  getRef r := r.get
  setRef r a := r.set a
  modifyGetRef r f := r.modifyGet f
  BaseMutex := Std.BaseMutex
  newBaseMutex := Std.BaseMutex.new
  lock x := x.lock
  tryLock x := x.tryLock
  unlock x := x.unlock
  Condvar := Std.Condvar
  newCondvar := Std.Condvar.new
  waitCondvar c x := c.wait x
  notifyOne c := c.notifyOne
  notifyAll c := c.notifyAll
  Task := Task
  functorTask := { map := fun f t => t.map f (sync := true) }
  pureTask := Task.pure
  asTask act prio := IO.asTask act prio
  mapTask f t prio := IO.mapTask f t prio
  bindTask t f prio := IO.bindTask t f prio
  wait t := IO.wait t
  waitAny ts h := IO.waitAny ts h
  cancel t := IO.cancel t
  checkCanceled := IO.checkCanceled
  hasFinished t := IO.hasFinished t
  Promise := IO.Promise
  newPromise := IO.Promise.new
  resolvePromise p a := p.resolve a
  promiseResult? p := p.result?
  promiseResult! p := p.result!
  sleep ms := IO.sleep ms
  monoNanosNow := IO.monoNanosNow
  rand lo hi := IO.rand lo hi
  println s := IO.println s

instance : MonadChannel IO where
  CloseableChannel := Std.CloseableChannel
  new cap := Std.CloseableChannel.new cap
  trySend c a := c.trySend a
  send c a := (c.send a : BaseIO _)
  close c := c.close
  isClosed c := c.isClosed
  tryRecv c := c.tryRecv
  recv c := (c.recv : BaseIO _)

open Std.Async in
instance : MonadNet IO where
  TcpServer := TCP.Socket.Server
  TcpClient := TCP.Socket.Client
  UdpSocket := UDP.Socket
  serverMk := TCP.Socket.Server.mk
  serverBind s a := s.bind a
  serverListen s n := s.listen n
  serverAcceptTask s := s.accept.toIO
  serverTryAccept s := s.tryAccept
  serverClose s := s.close
  serverSockName s := s.getSockName
  clientMk := TCP.Socket.Client.mk
  clientBind s a := s.bind a
  clientConnectTask s a := (s.connect a).toIO
  clientSendTask s d := (s.send d).toIO
  clientRecvTask s n := (s.recv? n).toIO
  clientShutdownTask s := s.shutdown.toIO
  clientClose s := s.close
  clientSockName s := s.getSockName
  clientPeerName s := s.getPeerName
  udpMk := UDP.Socket.mk
  udpBind s a := s.bind a
  udpConnect s a := s.connect a
  udpSendTask s d a := (s.send d a).toIO
  udpRecvTask s n := (s.recv n).toIO
  udpSockName s := s.getSockName
  udpPeerName s := s.getPeerName

instance : MonadFS IO where
  Handle := IO.FS.Handle
  openHandle p mode := IO.FS.Handle.mk p mode
  handleWrite h d := h.write d
  handleFlush h := h.flush
  handleRead h n := h.read n
  readBinFile p := IO.FS.readBinFile p
  writeBinFile p d := IO.FS.writeBinFile p d
  rename a b := IO.FS.rename a b
  removeFile p := IO.FS.removeFile p
  pathExists p := p.pathExists
  syncPath p := do
    let _ ← IO.Process.run { cmd := "sync", args := #["--", p.toString] }
