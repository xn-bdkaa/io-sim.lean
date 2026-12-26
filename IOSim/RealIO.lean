import Std.Async.TCP
import Std.Async.DNS
import Std.Async.Timer
import Std.Async.System
import Std.Async.Process
import Std.Sync.SharedMutex
import Std.Sync.RecursiveMutex
import Std.Async.UDP
import IOSim.NetClasses
import IOSim.FSClasses
import IOSim.SystemClasses
import IOSim.ChannelClasses
import IOSim.StdBridge
import IOSim.ProcessClasses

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
  BaseSharedMutex := Std.BaseSharedMutex
  newBaseSharedMutex := Std.BaseSharedMutex.new
  writeLock x := x.write
  tryWriteLock x := x.tryWrite
  unlockWrite x := x.unlockWrite
  readLock x := x.read
  tryReadLock x := x.tryRead
  unlockRead x := x.unlockRead
  BaseRecursiveMutex := Std.BaseRecursiveMutex
  newBaseRecursiveMutex := Std.BaseRecursiveMutex.new
  lockRecursive x := x.lock
  tryLockRecursive x := x.tryLock
  unlockRecursive x := x.unlock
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
  getTaskState t := IO.getTaskState t
  Promise := IO.Promise
  newPromise := IO.Promise.new
  resolvePromise p a := p.resolve a
  promiseResult? p := p.result?
  promiseResult! p := p.result!
  sleep ms := IO.sleep ms
  sleepTask ms := do
    let t ← (Std.Async.sleep (.ofNat ms.toNat)).toIO
    return Task.map (fun _ => ()) t (sync := true)
  monoNanosNow := IO.monoNanosNow
  rand lo hi := IO.rand lo hi
  println s := IO.println s

/-- A selector of `Std`, which works alike. -/
private def fromStd (s : Std.Async.Selector α) : Conc.Selector IO α where
  tryFn := s.tryFn.block
  registerFn w := (s.registerFn (.ofParts w.finished w.promise)).block
  unregisterFn := s.unregisterFn.block

instance : MonadChannel IO where
  CloseableChannel := Std.CloseableChannel
  new cap := Std.CloseableChannel.new cap
  trySend c a := c.trySend a
  send c a := (c.send a : BaseIO _)
  close c := c.close
  isClosed c := c.isClosed
  tryRecv c := c.tryRecv
  recv c := (c.recv : BaseIO _)
  recvSelector c := fromStd c.recvSelector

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
  serverAcceptSelector s := fromStd s.acceptSelector
  serverClose s := s.close
  serverSockName s := s.getSockName
  clientMk := TCP.Socket.Client.mk
  clientBind s a := s.bind a
  clientConnectTask s a := (s.connect a).toIO
  clientSendTask s d := (s.send d).toIO
  clientRecvTask s n := (s.recv? n).toIO
  clientRecvSelector s n := fromStd (s.recvSelector n)
  clientShutdownTask s := s.shutdown.toIO
  clientClose s := s.close
  clientSockName s := s.getSockName
  clientPeerName s := s.getPeerName
  udpMk := UDP.Socket.mk
  udpBind s a := s.bind a
  udpConnect s a := s.connect a
  udpSendTask s d a := (s.send d a).toIO
  udpRecvTask s n := (s.recv n).toIO
  udpRecvSelector s n := fromStd (s.recvSelector n)
  udpSockName s := s.getSockName
  udpPeerName s := s.getPeerName
  getAddrInfoTask h s f := (DNS.getAddrInfo h s f).toIO
  getNameInfoTask a := (DNS.getNameInfo a).toIO

instance : MonadFS IO where
  Handle := IO.FS.Handle
  openHandle p mode := IO.FS.Handle.mk p mode
  handleWrite h d := h.write d
  handleFlush h := h.flush
  handleRead h n := h.read n
  handleGetLine h := h.getLine
  handleRewind h := h.rewind
  handleTruncate h := h.truncate
  handleLock h exclusive := h.lock exclusive
  handleTryLock h exclusive := h.tryLock exclusive
  handleUnlock h := h.unlock
  readBinFile p := IO.FS.readBinFile p
  writeBinFile p d := IO.FS.writeBinFile p d
  rename a b := IO.FS.rename a b
  removeFile p := IO.FS.removeFile p
  pathExists p := p.pathExists
  renameIfNew a b := IO.FS.renameIfNew a b
  hardLink a b := IO.FS.hardLink a b
  metadata p := p.metadata
  createDir p := IO.FS.createDir p
  removeDir p := IO.FS.removeDir p
  readDir p := p.readDir
  createTempFile := IO.FS.createTempFile
  createTempDir := IO.FS.createTempDir
  syncPath p := do
    let _ ← IO.Process.run { cmd := "sync", args := #["--", p.toString] }

open Std.Async Std.IO in
private def callSystem : Conc.SystemCall α → IO α
  | .getSystemInfo => System.getSystemInfo
  | .getCPUInfo => System.getCPUInfo
  | .getUpTime => System.getUpTime
  | .getHostName => System.getHostName
  | .getHomeDir => System.getHomeDir
  | .getTmpDir => System.getTmpDir
  | .getCurrentUser => System.getCurrentUser
  | .getGroup id => System.getGroup id
  | .getEnvironment => Std.Internal.UV.System.osEnviron
  | .setEnvVar name value => System.setEnvVar name value
  | .unsetEnvVar name => System.unsetEnvVar name
  | .getCwd => Process.getCwd
  | .setCwd path => Process.setCwd path
  | .getId => Process.getId
  | .getParentId => Process.getParentId
  | .getProcessTitle => Process.getProcessTitle
  | .setProcessTitle title => Process.setProcessTitle title
  | .getPriority pid => Process.getPriority pid
  | .setPriority pid priority => Process.setPriority pid priority
  | .getExecutablePath => Process.getExecutablePath
  | .getResourceUsage => Process.getResourceUsage
  | .freeMemory => Process.freeMemory
  | .totalMemory => Process.totalMemory
  | .constrainedMemory => Process.constrainedMemory
  | .availableMemory => Process.availableMemory

instance : MonadSystem IO where
  call := callSystem
  print s := IO.print s
  eprint s := IO.eprint s
  flushStdout := do (← IO.getStdout).flush
  readLine := do (← IO.getStdin).getLine
  getEnv s := IO.getEnv s
  getTimestamp := Std.Time.Timestamp.now
  getRandomBytes n := IO.getRandomBytes n
  exit code := IO.Process.exit code
  SignalWaiter := Std.Async.Signal.Waiter
  newSignalWaiter s repeating := Std.Async.Signal.Waiter.mk s repeating
  waitSignal w := w.wait
  stopSignal w := w.stop

private def handle? : (s : IO.Process.Stdio) → s.toHandleType → Option IO.FS.Handle
  | .piped, h => some h
  | .inherit, _ | .null, _ => none

instance : MonadProcess IO where
  Process := (cfg : IO.Process.StdioConfig) × IO.Process.Child cfg
  spawn args := do
    let c ← IO.Process.spawn args
    return (⟨_, c⟩, handle? _ c.stdin, handle? _ c.stdout, handle? _ c.stderr)
  closeStdin | ⟨_, c⟩ => do
    -- The handle is dropped here.
    let (_, c) ← c.takeStdin
    return ⟨_, c⟩
  wait c := c.2.wait
  tryWait c := c.2.tryWait
  kill c force := c.2.kill force
  pid c := c.2.pid
