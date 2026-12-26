import IOSim.Async
import IOSim.NetClasses
import IOSim.FSClasses
import IOSim.SystemClasses
import IOSim.ChannelClasses
import IOSim.ProcessClasses

/-! # Channels, sockets, files and the system in `Async` and `ReaderT` -/

namespace Conc

set_option hygiene false in
/-- The instances for a monad `n` over `m`, given the function from the one to the other. The types
of the two are the same. -/
local macro "lift_instances " n:term " via " up:term : command => `(
  section
  variable {m : Type → Type} [MonadConc m] {ρ : Type}

  private def liftSelector (s : Selector m α) : Selector $n α where
    tryFn := $up s.tryFn
    registerFn w := $up (s.registerFn { finished := w.finished, promise := w.promise })
    unregisterFn := $up s.unregisterFn

  instance [MonadChannel m] : MonadChannel $n where
    CloseableChannel := MonadChannel.CloseableChannel m
    new cap := $up (MonadChannel.new cap)
    trySend c a := $up (MonadChannel.trySend c a)
    send c a := $up (MonadChannel.send c a)
    close c := $up (MonadChannel.close c)
    isClosed c := $up (MonadChannel.isClosed c)
    tryRecv c := $up (MonadChannel.tryRecv c)
    recv c := $up (MonadChannel.recv c)
    recvSelector c := liftSelector (MonadChannel.recvSelector c)

  instance [MonadNet m] : MonadNet $n where
    TcpServer := MonadNet.TcpServer m
    TcpClient := MonadNet.TcpClient m
    UdpSocket := MonadNet.UdpSocket m
    serverMk := $up MonadNet.serverMk
    serverBind s a := $up (MonadNet.serverBind s a)
    serverListen s n := $up (MonadNet.serverListen s n)
    serverAcceptTask s := $up (MonadNet.serverAcceptTask s)
    serverTryAccept s := $up (MonadNet.serverTryAccept s)
    serverAcceptSelector s := liftSelector (MonadNet.serverAcceptSelector s)
    serverClose s := $up (MonadNet.serverClose s)
    serverSockName s := $up (MonadNet.serverSockName s)
    clientMk := $up MonadNet.clientMk
    clientBind s a := $up (MonadNet.clientBind s a)
    clientConnectTask s a := $up (MonadNet.clientConnectTask s a)
    clientSendTask s d := $up (MonadNet.clientSendTask s d)
    clientRecvTask s n := $up (MonadNet.clientRecvTask s n)
    clientRecvSelector s n := liftSelector (MonadNet.clientRecvSelector s n)
    clientShutdownTask s := $up (MonadNet.clientShutdownTask s)
    clientClose s := $up (MonadNet.clientClose s)
    clientSockName s := $up (MonadNet.clientSockName s)
    clientPeerName s := $up (MonadNet.clientPeerName s)
    udpMk := $up MonadNet.udpMk
    udpBind s a := $up (MonadNet.udpBind s a)
    udpConnect s a := $up (MonadNet.udpConnect s a)
    udpSendTask s d a := $up (MonadNet.udpSendTask s d a)
    udpRecvTask s n := $up (MonadNet.udpRecvTask s n)
    udpRecvSelector s n := liftSelector (MonadNet.udpRecvSelector s n)
    udpSockName s := $up (MonadNet.udpSockName s)
    udpPeerName s := $up (MonadNet.udpPeerName s)
    getAddrInfoTask h s f := $up (MonadNet.getAddrInfoTask h s f)
    getNameInfoTask a := $up (MonadNet.getNameInfoTask a)

  instance [MonadFS m] : MonadFS $n where
    Handle := MonadFS.Handle m
    openHandle p mode := $up (MonadFS.openHandle p mode)
    handleWrite h d := $up (MonadFS.handleWrite h d)
    handleFlush h := $up (MonadFS.handleFlush h)
    handleRead h n := $up (MonadFS.handleRead h n)
    handleGetLine h := $up (MonadFS.handleGetLine h)
    handleRewind h := $up (MonadFS.handleRewind h)
    handleTruncate h := $up (MonadFS.handleTruncate h)
    handleLock h x := $up (MonadFS.handleLock h x)
    handleTryLock h x := $up (MonadFS.handleTryLock h x)
    handleUnlock h := $up (MonadFS.handleUnlock h)
    readBinFile p := $up (MonadFS.readBinFile p)
    writeBinFile p d := $up (MonadFS.writeBinFile p d)
    rename a b := $up (MonadFS.rename a b)
    removeFile p := $up (MonadFS.removeFile p)
    pathExists p := $up (MonadFS.pathExists p)
    renameIfNew a b := $up (MonadFS.renameIfNew a b)
    hardLink a b := $up (MonadFS.hardLink a b)
    metadata p := $up (MonadFS.metadata p)
    createDir p := $up (MonadFS.createDir p)
    removeDir p := $up (MonadFS.removeDir p)
    readDir p := $up (MonadFS.readDir p)
    createTempFile := $up MonadFS.createTempFile
    createTempDir := $up MonadFS.createTempDir
    syncPath p := $up (MonadFS.syncPath p)

  instance [MonadSystem m] : MonadSystem $n where
    call c := $up (MonadSystem.call c)
    print s := $up (MonadSystem.print s)
    eprint s := $up (MonadSystem.eprint s)
    flushStdout := $up MonadSystem.flushStdout
    readLine := $up MonadSystem.readLine
    getEnv s := $up (MonadSystem.getEnv s)
    getTimestamp := $up MonadSystem.getTimestamp
    getRandomBytes n := $up (MonadSystem.getRandomBytes n)
    exit code := $up (MonadSystem.exit code)
    SignalWaiter := MonadSystem.SignalWaiter m
    newSignalWaiter s r := $up (MonadSystem.newSignalWaiter s r)
    waitSignal w := $up (MonadSystem.waitSignal w)
    stopSignal w := $up (MonadSystem.stopSignal w)

  instance [MonadFS m] [MonadProcess m] : MonadProcess $n where
    Process := MonadProcess.Process m
    spawn args := $up (MonadProcess.spawn args)
    closeStdin p := $up (MonadProcess.closeStdin p)
    wait p := $up (MonadProcess.wait p)
    tryWait p := $up (MonadProcess.tryWait p)
    kill p force := $up (MonadProcess.kill p force)
    pid p := MonadProcess.pid (m := m) p
  end)

namespace Async
lift_instances (Async m) via Async.lift
end Async

namespace ReaderT
private def lift (x : m α) : ReaderT ρ m α := fun _ => x
lift_instances (ReaderT ρ m) via lift
end ReaderT

end Conc
