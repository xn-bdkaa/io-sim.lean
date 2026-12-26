import IOSim.Core
import IOSim.Sync
import IOSim.NetClasses
import IOSim.FSClasses
import IOSim.SystemClasses
import IOSim.ProcessClasses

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

private def startWorld (α : Type) (wrap : α → β) (name : String) (act : StateM World Nat) :
    IOSim σ (Task σ (Except IO.Error β)) := do
  return netTask (← worldOp name act) wrap

private def netOp (name : String) (act : StateM World α) : IOSim σ α := worldOp name (Net.precise act)
private def tryNet (name : String) (act : StateM World (Except IO.Error α)) : IOSim σ α :=
  tryWorld name (Net.precise act)
private def startNet (α : Type) (wrap : α → β) (name : String) (act : StateM World Nat) :
    IOSim σ (Task σ (Except IO.Error β)) := startWorld α wrap name (Net.precise act)
private def diskOp (name : String) (act : StateM World α) : IOSim σ α := worldOp name (Disk.precise act)
private def tryDisk (name : String) (act : StateM World (Except IO.Error α)) : IOSim σ α :=
  tryWorld name (Disk.precise act)

/-- The selector for something that can be tried without waiting, given `ready`, and a cell that
tells when it might be worth it. -/
private def selector (name : String) (ready : StateM World Bool) (watch : StateM World Nat)
    (get : IOSim σ α) : Conc.Selector (IOSim σ) α where
  tryFn := do if ← netOp s!"try {name}" ready then some <$> get else return none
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
  serverMk := return ⟨← netOp "new tcp server" Net.newTcp⟩
  serverBind s a := tryNet s!"bind tcp {a}" (Net.tcpBind s.id a)
  serverListen s n := tryNet "listen" (Net.listen s.id n.toNat)
  serverAcceptTask s := startNet Nat .mk "accept" (Net.accept s.id)
  serverTryAccept s := do return (← tryNet "tryAccept" (Net.tryAccept s.id)).map .mk
  serverAcceptSelector s := selector "accept" (return (← Net.getTcp s.id).queue.isEmpty == false)
    (Net.watchAccept s.id) do
      Conc.waitOk (m := IOSim σ) (← startNet Nat TcpSocket.mk "accept" (Net.accept s.id))
  serverClose s := netOp "close tcp server" (Net.closeTcp s.id)
  serverSockName s := tryNet "getSockName" (Net.tcpSockName s.id)
  clientMk := return ⟨← netOp "new tcp client" Net.newTcp⟩
  clientBind s a := tryNet s!"bind tcp {a}" (Net.tcpBind s.id a)
  clientConnectTask s a := startNet Unit id s!"connect to {a}" (Net.connect s.id a)
  clientSendTask s d := startNet Unit id s!"send {d.size} bytes" (Net.tcpSend s.id d)
  clientRecvTask s n := startNet (Option ByteArray) id "recv?" (Net.tcpRecv s.id n.toNat)
  clientRecvSelector s n := selector "recv?" (Net.tcpReadable s.id) (Net.watchTcp s.id) do
    Conc.waitOk (m := IOSim σ)
      (← startNet (Option ByteArray) id "recv?" (Net.tcpRecv s.id n.toNat))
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
  udpRecvSelector s n := selector "recv" (Net.udpReadable s.id) (Net.watchUdp s.id) do
    Conc.waitOk (m := IOSim σ)
      (← startNet (ByteArray × Option SocketAddress) id "recv" (Net.udpRecv s.id n.toNat))
  getNameInfoTask a := startNet Std.Async.DNS.NameInfo id s!"look up {a}" (Net.getNameInfo a)
  getAddrInfoTask h _ f := startNet (Array IPAddr) id s!"look up {h}" (Net.getAddrInfo h f)
  udpSockName s := tryNet "getSockName" (Net.udpSockName s.id)
  udpPeerName s := tryNet "getPeerName" (Net.udpPeerName s.id)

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
  /-- The pipe that it is an end of, instead of a file. -/
  private pipe : Option Nat := none

/-- What pipes cannot do. -/
private def onFile (h : FileHandle σ) (x : IOSim σ α) : IOSim σ α :=
  if h.pipe.isSome then throw (.unsupportedOperation 29 "invalid seek") else x

private def flushHandle (h : FileHandle σ) : IOSim σ Unit := match h.pipe with
  | none => tryDisk "flush" (Disk.flush h.id)
  | some i => do writePipe i (← worldOp "flush" (Procs.takeBuffer h.id))

private def bytesToString (b : ByteArray) : IOSim σ String := match String.fromUTF8? b with
  | some s => pure s
  | none => throw (.invalidArgument none 84 "invalid or incomplete multibyte or wide character")

private def readPipeLine (i : Nat) : IOSim σ String := do
  bytesToString (← readPipe i fun _ data => match data.toList.findIdx? (· == 10) with
    | some n => (n + 1, true)
    | none => (data.size, false))

private def lockHandle (h : FileHandle σ) (exclusive : Bool) : Nat → IOSim σ Unit
  | 0 => throw (.userError "internal error: lock")
  | n + 1 => do
    let watch : StateM World (Option Nat) := do
      if ← Disk.tryLock h.id exclusive then return none else some <$> Disk.watchLock h.id
    if let some cell ← diskOp "lock file" watch then
      let t : Task σ (Except IO.Error Unit) := netTask cell id
      discard (Conc.wait (m := IOSim σ) t)
      lockHandle h exclusive n

instance : MonadFS (IOSim σ) where
  Handle := FileHandle σ
  openHandle p mode := return ⟨← tryDisk s!"open {p}" (Disk.openHandle p mode), none⟩
  handleWrite h d := do
    let name := s!"write {d.size} bytes to buffer"
    if h.pipe.isNone then tryDisk name (Disk.write h.id d)
    else if ← tryWorld name (Procs.bufferPipe h.id d) then flushHandle h
  handleFlush := flushHandle
  handleRead h n := match h.pipe with
    | none => tryDisk "read" (Disk.read h.id n.toNat)
    -- Like the C library, wait for all of it.
    | some i => if n == 0 then return .empty else readPipe i fun read data =>
      let taken := min (n.toNat - read.size) data.size
      (taken, read.size + taken == n.toNat)
  handleGetLine h := match h.pipe with
    | none => tryDisk "getLine" (Disk.getLine h.id)
    | some i => readPipeLine i
  handleRewind h := onFile h (tryDisk "rewind" (Disk.rewind h.id))
  handleTruncate h := onFile h (tryDisk "truncate" (Disk.truncate h.id))
  handleLock h exclusive := lockHandle h exclusive 1000000
  handleTryLock h exclusive := diskOp "try to lock file" (Disk.tryLock h.id exclusive)
  handleUnlock h := diskOp "unlock file" (Disk.unlock h.id)
  readBinFile p := tryDisk s!"read {p}" (Disk.readFile p)
  writeBinFile p d := do
    -- Two steps, as a crash can come in between.
    let f ← tryDisk s!"truncate {p}" (Disk.openFile p .write)
    tryDisk s!"write {d.size} bytes to {p}" (Disk.writeAt f 0 d)
  rename a b := tryDisk s!"rename {a} to {b}" (Disk.rename a b)
  renameIfNew a b := tryDisk s!"rename {a} to new {b}" (Disk.rename a b (replace := false))
  hardLink a b := tryDisk s!"link {b} to {a}" (Disk.hardLink a b)
  removeFile p := tryDisk s!"remove {p}" (Disk.removeFile p)
  pathExists p := diskOp s!"exists {p}" (Disk.exists_ p)
  metadata p := tryDisk s!"metadata of {p}" (Disk.metadata p)
  createDir p := tryDisk s!"create directory {p}" (Disk.createDir p)
  removeDir p := tryDisk s!"remove directory {p}" (Disk.removeDir p)
  readDir p := tryDisk s!"list {p}" (Disk.readDir p)
  createTempFile := do
    let (h, p) ← tryDisk "create temporary file" do
      let p ← Disk.createTemp false
      return (← Disk.openHandle p .write).map (·, p)
    return (⟨h, none⟩, p)
  createTempDir := diskOp "create temporary directory" (Disk.createTemp true)
  syncPath p := do
    let ms ← netOp s!"start sync {p}" (Net.random 1 10)
    -- Until it has taken this time, nothing is certain.
    Conc.sleep ms.toUInt32
    tryDisk s!"sync {p}" (Disk.syncPath p)

/-! ## The system -/

structure SignalWaiter (σ : Type) where
  private mk ::
  private id : Nat

private def ownProc (f : Proc → α) : StateM World α := return f (← Procs.proc (← get).process)
private def modifyOwn (f : Proc → Proc) : StateM World Unit := do Procs.modifyProc (← get).process f
/-- Process identifiers as programs see them. -/
private def pidOf (p : Nat) : Std.IO.Process.PId := ⟨1000 + p.toUInt64⟩

private def callSystem : Conc.SystemCall α → IOSim σ α
  | .getSystemInfo => machine (·.system)
  | .getCPUInfo => machine (·.cpus)
  | .getUpTime => worldOp "getUpTime" do return .ofNat ((← get).now / 1000000000)
  | .getHostName => worldOp "getHostName" do
    let w ← get
    return match Net.hostIP? w.net w.host with
      | some ip => (w.env.dns.find? (·.2.contains ip)).elim (toString ip) (·.1)
      | none => "localhost"
  | .getHomeDir => do
    let some home := (← machine (·.user)).homeDir | throw (Errno.noSuchFile "home")
    return home
  | .getTmpDir => pure "/tmp"
  | .getCurrentUser => machine (·.user)
  | .getGroup id => machine (·.groups.find? (·.groupId == id))
  | .getEnvironment => worldOp "getEnvironment" (ownProc (·.env.toArray))
  | .setEnvVar name value => worldOp s!"set {name}" <| modifyOwn fun p =>
    { p with env := (name, value) :: p.env.filter (·.1 != name) }
  | .unsetEnvVar name => worldOp s!"unset {name}" <| modifyOwn fun p =>
    { p with env := p.env.filter (·.1 != name) }
  | .getCwd => worldOp "getCwd" (ownProc (·.cwd))
  | .setCwd path => tryWorld s!"enter {path}" do
    match ← Disk.enter path with
    | .ok cwd => modifyOwn ({ · with cwd }); return .ok ()
    | .error e => return .error e
  | .getId => worldOp "getId" do return pidOf (← get).process
  | .getParentId => worldOp "getParentId" (ownProc fun p => p.parent.elim ⟨1⟩ pidOf)
  | .getProcessTitle => worldOp "getProcessTitle" (ownProc (·.title))
  | .setProcessTitle title => worldOp "setProcessTitle" (modifyOwn ({ · with title }))
  | .getPriority pid => tryWorld "getPriority" do
    return (find? (← get) pid).map fun (_, p) => .ofInt p.priority
  | .setPriority pid priority => tryWorld "setPriority" do
    if priority < -20 || priority > 19 then return .error Errno.invalidArgument
    match find? (← get) pid with
    | .error e => return .error e
    | .ok (i, _) => Procs.modifyProc i ({ · with priority := priority.toInt }); return .ok ()
  | .getExecutablePath => worldOp "getExecutablePath" (ownProc fun p => s!"/bin/{p.title}")
  | .getResourceUsage => pure default
  | .freeMemory => machine (·.freeMemory)
  | .totalMemory => machine (·.totalMemory)
  | .constrainedMemory => pure 0
  | .availableMemory => machine (·.freeMemory)
where
  machine {β} (f : Machine → β) : IOSim σ β := worldOp "ask about the machine" do
    return f (← get).env.machine
  find? (w : World) (pid : Std.IO.Process.PId) : Except IO.Error (Nat × Proc) :=
    let i := pid.toUInt64.toNat - 1000
    match w.procs[i]? with
    | some p => if p.ended || pid.toUInt64 < 1000 then .error noProcess else .ok (i, p)
    | none => .error noProcess
  noProcess : IO.Error := .noSuchThing none 3 "no such process"

instance : MonadSystem (IOSim σ) where
  call := callSystem
  print := printTo false
  eprint := printTo true
  flushStdout := flushStdio false
  readLine := do
    match ← worldOp "readLine" Procs.readLine with
    | .inl line => return line
    | .inr i => readPipeLine i
  getEnv name := worldOp s!"getEnv {name}" do
    return (← Procs.proc (← get).process).env.lookup name
  getTimestamp := worldOp "getTimestamp" do
    return .ofMillisecondsSinceUnixEpoch (.ofInt (← Net.wallClock))
  getRandomBytes n := worldOp s!"{n} random bytes" do
    let mut b := ByteArray.empty
    for _ in [0:n.toNat] do b := b.push (← Net.random 0 255).toUInt8
    return b
  exit code := do
    try flushStdio false catch _ => pure ()
    exit code
  SignalWaiter := SignalWaiter σ
  newSignalWaiter s r := return ⟨← worldOp s!"new waiter for {repr s}" (Net.newSignalWaiter s r)⟩
  waitSignal w := startWorld Int id "wait for signal" (Net.waitSignal w.id)
  stopSignal w := worldOp "stop waiting for signal" (Net.stopSignal w.id)

/-! ## Child processes -/

structure ChildProcess (σ : Type) where
  private mk ::
  private id : Nat
  /-- The parent's end of the pipe for the standard input. -/
  private stdin : Option (FileHandle σ) := none

instance : MonadProcess (IOSim σ) where
  Process := ChildProcess σ
  spawn args := do
    let cwd ← args.cwd.mapM fun p => tryDisk s!"enter {p}" (Disk.enter p)
    let some (p, i, o, e) ← startProgram args.cmd args.args.toList (Procs.spawn args cwd)
      | throw (Errno.noSuchFile args.cmd)
    let handle (h : Option Nat) : IOSim σ (Option (FileHandle σ)) := h.mapM fun h => do
      return ⟨h, ← worldOp "pipe" do return (← Disk.handle h).pipe⟩
    let stdin ← handle i
    return (⟨p, stdin⟩, stdin, ← handle o, ← handle e)
  closeStdin c := do
    if let some h := c.stdin then
      try flushHandle h catch _ => pure ()
      worldOp "close" (Procs.closeHandle h.id)
    return { c with stdin := none }
  wait c := do
    awaitCell (← worldOp s!"wait for process {c.id}" do return (← Procs.proc c.id).cell)
    let t : Task σ (Except IO.Error UInt32) :=
      netTask (← worldOp "exit code" do return (← Procs.proc c.id).cell) id
    Conc.waitOk (m := IOSim σ) t
  tryWait c := worldOp s!"look at process {c.id}" do
    let p ← Procs.proc c.id
    let some (.task (some r) _) := (← get).heap[p.cell]? | return none
    return (r.get (Except IO.Error UInt32)).bind (·.toOption)
  kill c force := stopProcesses s!"kill process {c.id}" <|
    Procs.killChild c.id force
  pid c := 1000 + c.id.toUInt32

/-! ## Hosts -/

/-- A simulated machine with an address and a disk. It runs one main process at a time, and the
children of it. Every process has its own pool of `Config.workers` workers. For tests; `IO` has no counterpart. -/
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

/-- Start the main process, after a power failure by booting the machine. It should set up its state
from the disk: what it shares through references with the outside is not lost in a crash. An
exception escaping `main` ends the whole simulation. Throws if the last one is still running. -/
def start (h : Host σ) (main : IOSim σ Unit) : IOSim σ Unit := do
  let create : StateM World (Except IO.Error Nat) := do
    let w ← get
    if let some p := w.net.hosts[h.id]?.bind (·.process) then
      if !w.procs[p]!.ended then
        return .error (.userError "a process is already running on this host")
    let p ← Procs.create h.id { env := w.procs[0]!.env }
    Net.modifyHost h.id ({ · with down := false, process := p })
    return .ok p
  if let .error e ← startProcess create main then throw e

private def onMain (h : Host σ) (act : Nat → StateM World (List Nat)) : StateM World (List Nat) := do
  match (← get).net.hosts[h.id]?.bind (·.process) with
  | some p => act p
  | none => return []

/-- End the main process, as by `kill -9`. The operating system closes its sockets and keeps the
files as they are; only what handles have buffered is lost. Its children go on. -/
def kill (h : Host σ) : IOSim σ Unit :=
  stopProcesses s!"kill process on {h.ip}" (onMain h Procs.kill)

/-- Send a signal to the main process. If it does not wait for it, the default action applies, which
is to do nothing for some signals, and to end the process for the others. -/
def signal (h : Host σ) (s : Std.Async.Signal) : IOSim σ Unit :=
  stopProcesses s!"send {repr s} to {h.ip}" (onMain h (Procs.signal · s))

/-- Set how many milliseconds the wall clock is ahead of the true time. -/
def setClock (h : Host σ) (ahead : Int) : IOSim σ Unit :=
  worldOp s!"set clock of {h.ip} {ahead}ms ahead" (Net.modifyHost h.id ({ · with clockOffset := ahead }))

/-- Whether writing files fails for lack of space. -/
def setDiskFull (h : Host σ) (full : Bool) : IOSim σ Unit :=
  worldOp s!"set disk of {h.ip} full: {full}" <| modify fun w => { w with
    disks := w.disks.modify h.id ({ · with full }) }

/-- Cut the power. Peers are not told, and files lose what was not synced, see `IOSim.Disk`. -/
def powerOff (h : Host σ) : IOSim σ Unit :=
  stopProcesses s!"power failure on {h.ip}" (Procs.powerOff h.id)

end Host
end IOSim
