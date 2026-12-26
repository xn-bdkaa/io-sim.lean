import IOSim

/-! Tests of files and hosts. `fileCases` runs in `IO` and in the simulator, which have to agree. -/

open Conc IOSim Std.Net
open Conc.TCP.Socket (Server Client)
open Conc.FS (Handle)

namespace HostTests

section Programs
variable (m : Type → Type) [MonadConc m] [MonadFS m]

/-- One line per operation, with its result or error. `dir` is an empty directory. -/
def fileCases (dir : System.FilePath) : m (List String) := do
  let out : Ref m (List String) ← mkRef []
  let show_ (name : String) (x : m String) : m Unit := do
    let r ← try x catch e => pure s!"error: {e}"
    out.modify (s!"{name}: {(r.replace dir.toString "DIR")}" :: ·)
  let do_ (name : String) (x : m Unit) : m Unit := show_ name (do x; pure "ok")
  let a := dir / "a"
  let b := dir / "b"
  let text (h : Handle m) (n : USize) : m String := return String.fromUTF8! (← h.read n)
  show_ "read, missing" (FS.readFile a)
  do_ "remove, missing" (FS.removeFile a)
  do_ "rename, missing" (FS.rename a b)
  do_ "open to read, missing" (discard (Handle.mk a .read : m (Handle m)))
  do_ "open to update, missing" (discard (Handle.mk a .readWrite : m (Handle m)))
  do_ "append creates" (FS.withFile a .append fun h => h.putStr "abc")
  show_ "  read" (FS.readFile a)
  do_ "open new, existing" (discard (Handle.mk a .writeNew : m (Handle m)))
  let h : Handle m ← Handle.mk a .append
  h.putStr "def"
  show_ "not flushed" (FS.readFile a)
  h.flush
  show_ "flushed" (FS.readFile a)
  do_ "rename while open" (FS.rename a b)
  h.putStr "ghi"; h.flush
  show_ "  handle follows" (FS.readFile b)
  show_ "  old name" (return toString (← FS.pathExists a))
  FS.writeFile a "other"
  do_ "rename over existing" (FS.rename a b)
  show_ "  read" (FS.readFile b)
  h.putStr "lost"; h.flush
  show_ "  write to the replaced file" (FS.readFile b)
  let r : Handle m ← Handle.mk b .read
  do_ "remove while open" (FS.removeFile b)
  show_ "  read removed file" (text r 3)
  show_ "  continue" (text r 100)
  show_ "  end" (text r 100)
  do_ "write, opened to read" (do r.putStr "x"; r.flush)
  let w : Handle m ← Handle.mk a .write
  show_ "read, opened to write" (text w 10)
  FS.writeFile a "0123456789"
  let u : Handle m ← Handle.mk a .readWrite
  u.putStr "ab"; u.flush
  show_ "update" (FS.readFile a)
  FS.writeFile a "short"
  show_ "write replaces" (FS.readFile a)
  FS.writeBinFile a (.mk #[255])
  show_ "not text" (FS.readFile a)
  let big : Handle m ← Handle.mk b .write
  big.write (.mk (.replicate 100000 7))
  show_ "big writes are not buffered" (return toString (!(← FS.readBinFile b).isEmpty))
  let h : Handle m ← Handle.mk b .write
  h.putStr "one\ntwo\r\nthree"; h.flush
  show_ "lines" (return toString (← FS.lines b))
  let h : Handle m ← Handle.mk b .readWrite
  show_ "getLine" (return (← h.getLine).quote)
  h.rewind
  show_ "rewind, readToEnd" (return (← h.readToEnd).quote)
  show_ "  getLine at the end" (return (← h.getLine).quote)
  h.rewind
  let _ ← h.read 5
  do_ "truncate" h.truncate
  h.flush
  show_ "  read" (return (← FS.readFile b).quote)
  let h2 : Handle m ← Handle.mk b .read
  do_ "lock" h.lock
  show_ "  tryLock" (return toString (← h2.tryLock))
  show_ "  tryLock shared" (return toString (← h2.tryLock false))
  h.unlock
  show_ "  tryLock, unlocked" (return toString (← h2.tryLock false))
  show_ "  both shared" (return toString (← h.tryLock false))
  h.unlock; h2.unlock
  let names (d : System.FilePath) : m String := do
    return toString ((← FS.readDir d).map (·.fileName) |>.qsort (· < ·))
  let d := dir / "d"
  do_ "mkdir, missing parent" (FS.createDir (d / "x"))
  do_ "mkdir" (FS.createDir d)
  do_ "mkdir, existing" (FS.createDir d)
  do_ "mkdir, over a file" (FS.createDir a)
  do_ "createDirAll" (FS.createDirAll (d / "p" / "q"))
  do_ "createDirAll, existing" (FS.createDirAll (d / "p"))
  show_ "read a directory" (FS.readFile d)
  do_ "write a directory" (FS.writeFile d "x")
  show_ "read below a file" (FS.readFile (a / "x"))
  do_ "write below a file" (FS.writeFile (a / "x") "x")
  do_ "write below nothing" (FS.writeFile (dir / "no" / "x") "x")
  show_ "list" (names dir)
  show_ "list, missing" (names (dir / "no"))
  show_ "list, file" (names a)
  do_ "rmdir, not empty" (FS.removeDir d)
  do_ "rmdir, missing" (FS.removeDir (dir / "no"))
  do_ "rmdir, file" (FS.removeDir a)
  do_ "remove a directory as a file" (FS.removeFile d)
  do_ "rename a directory" (FS.rename d (dir / "e"))
  show_ "  below it" (return toString (← FS.isDir (dir / "e" / "p" / "q")))
  do_ "rename a file over a directory" (FS.rename a (dir / "e"))
  do_ "rename a directory over a file" (FS.rename (dir / "e") a)
  FS.createDir d
  do_ "rename a directory over a full one" (FS.rename d (dir / "e"))
  do_ "rename a directory over an empty one" (FS.rename (dir / "e") d)
  do_ "rename into itself" (FS.rename d (d / "z"))
  do_ "rename to nowhere" (FS.rename a (dir / "no" / "a"))
  do_ "renameIfNew, existing" (FS.renameIfNew a b)
  do_ "renameIfNew" (FS.renameIfNew a (dir / "c"))
  do_ "link" (FS.hardLink b (dir / "l"))
  do_ "link, existing" (FS.hardLink b (dir / "l"))
  do_ "link, missing" (FS.hardLink a (dir / "l2"))
  do_ "link, directory" (FS.hardLink d (dir / "l2"))
  FS.writeFile b "shared"
  show_ "  read through the link" (FS.readFile (dir / "l"))
  show_ "metadata" (do
    let i ← FS.metadata b
    return s!"{i.byteSize} bytes, {i.numLinks} links, {repr i.type}")
  show_ "metadata, missing" (do discard (FS.metadata (dir / "no")); return "ok")
  do_ "removeDirAll" (FS.removeDirAll d)
  do_ "removeDirAll, missing" (FS.removeDirAll d)
  FS.writeFile a "again"
  do_ "sync file" (FS.syncPath a)
  do_ "sync directory" (FS.syncPath dir)
  return (← out.get).reverse

/-! ## Saving a file -/

inductive Method where
  | overwrite | rename | syncAndRename | syncAll

def save (how : Method) (contents : String) : m Unit := do
  if how matches .overwrite then FS.writeFile "state" contents else
  FS.writeFile "state.new" contents
  if how matches .syncAndRename | .syncAll then FS.syncPath "state.new"
  FS.rename "state.new" "state"
  if how matches .syncAll then FS.syncPath "."

def load : m (Option String) := do
  if ← FS.pathExists "state" then some <$> FS.readFile "state" else return none

/-! ## A server that adds numbers, exactly once each -/

inductive Mistake where
  | none
  /-- Answer before the result is saved. -/
  | answerEarly
  /-- Trust what is found at the start. It may have been written by a process that was killed before
  it could sync, and be lost in a later power failure, after requests were answered based on it. -/
  | noSyncAtStart
  deriving BEq

def adder [MonadNet m] (addr : SocketAddress) (mistake : Mistake) : m Unit := do
  if mistake != .noSyncAtStart && (← FS.pathExists "state") then
    FS.syncPath "state"
    FS.syncPath "."
  let (next, sum) := match ((← load m).getD "0 0").splitOn " " with
    | [a, b] => (a.toNat!, b.toNat!)
    | _ => (0, 0)
  let s : UDP.Socket m ← UDP.Socket.mk
  s.bind addr
  let mut next := next
  let mut sum := sum
  while true do
    let (req, from?) ← s.recv 100
    let i := (req.get! 0).toNat
    if mistake == .answerEarly then s.send req from?
    if i == next then
      sum := sum + i
      next := next + 1
      save m .syncAll s!"{next} {sum}"
    if mistake != .answerEarly && i < next then s.send req from?

/-- Send `0, ..., n - 1`, each until it is acknowledged. -/
def addAll [MonadNet m] (server : SocketAddress) (n : Nat) : m Unit := do
  let c : UDP.Socket m ← UDP.Socket.mk
  c.connect server
  let mut answer ← c.recvTask 100
  for i in [0:n] do
    let mut tries := 0
    let mut acked := false
    while !acked do
      tries := tries + 1
      if tries > 100 then throw (.userError "giving up")
      c.send (.mk #[i.toUInt8])
      if let some (r, _) ← waitTimeout answer 200 then
        acked := r.get! 0 == i.toUInt8
        answer ← c.recvTask 100

end Programs

def ip (h : UInt8) : IPAddr := .v4 (.ofParts 10 0 0 h)
def addr (h : UInt8) (port : UInt16) : SocketAddress := .v4 ⟨.ofParts 10 0 0 h, port⟩
def anyAddr (port : UInt16) : SocketAddress := .v4 ⟨.ofParts 0 0 0 0, port⟩
def yields [BEq α] (a : α) (r : SimResult α) : Bool := r.value? == some a

/-! ## Crashes while saving -/

/-- Save "1111", "2222", "3333" and crash meanwhile. Returns the last one whose saving was complete,
and the contents of the file after the restart. -/
def crashWhileSaving (power : Bool) (how : Method) : IOSim σ (Nat × Option String) := do
  let h : Host σ ← Host.new (ip 1)
  let saved : Ref (IOSim σ) Nat ← mkRef 0
  h.start do
    for i in [1:4] do
      save _ how ("".pushn (Char.ofNat (48 + i)) 4)
      saved.set i
  -- Let the process perform some of its operations. All but `syncPath` take no time.
  sleep (← rand 0 40).toUInt32
  for _ in [0:(← rand 0 20)] do discard checkCanceled
  if power then h.powerOff else h.kill
  let found : Promise (IOSim σ) (Option String) ← Promise.new
  h.start do found.resolve (← load _)
  return (← saved.get, ← wait found.result!)

/-- The file is what some call of `save` wrote, or missing. -/
def intact (r : SimResult (Nat × Option String)) : Bool :=
  r.value?.any fun (_, s) => [none, some "1111", some "2222", some "3333"].contains s
/-- What was saved is still there, unless a later version is. -/
def kept (r : SimResult (Nat × Option String)) : Bool :=
  r.value?.any fun (n, s) => n == 0 || s.any fun s => (s.take 1).toString.toNat?.any (n ≤ ·)

def always (power : Bool) (how : Method) (prop : SimResult (Nat × Option String) → Bool) : Bool :=
  fuzz (fun _ => crashWhileSaving power how) prop (runs := 500) |>.isPassed

-- When a process is killed, renaming is enough. Overwriting is not.
#guard !always false .overwrite intact
#guard always false .rename intact && always false .rename kept
-- When power fails, an unsynced file may be empty under its new name, and an unsynced name be lost.
#guard !always true .rename intact
#guard always true .syncAndRename intact
#guard !always true .syncAndRename kept
#guard always true .syncAll intact && always true .syncAll kept

/-! ## Recovery under everything at once -/

/-- Clients add 0 + ... + 4 while the server crashes three times. Returns the sum on disk. -/
def recovery (mistake : Mistake) : IOSim σ String := do
  let h : Host σ ← Host.new (ip 1)
  let server := adder _ (anyAddr 7000) mistake
  h.start server
  let client ← asTask (addAll _ (addr 1 7000) 5)
  for _ in [0:3] do
    sleep (← rand 0 400).toUInt32
    if (← rand 0 1) == 0 then h.kill else h.powerOff
    sleep (← rand 0 400).toUInt32
    h.start server
  waitOk client
  h.kill
  let found : Promise (IOSim σ) (Option String) ← Promise.new
  h.start do found.resolve (← load _)
  return (← wait found.result!).getD "none"

def recovers (mistake : Mistake) : Bool :=
  fuzz (fun _ => recovery mistake) (yields "5 10") { network := .hostile } (runs := 1000) |>.isPassed

#guard recovers .none
#guard !recovers .answerEarly
#guard !recovers .noSyncAtStart

/-! ## What peers of a crashed host see -/

/-- A connection to a server on host 1 that never answers, and that host. -/
def connected : IOSim σ (Host σ × Client (IOSim σ)) := do
  let h : Host σ ← Host.new (ip 1)
  let up : Promise (IOSim σ) Unit ← Promise.new
  h.start do
    let s : Server (IOSim σ) ← TCP.Socket.Server.mk
    s.bind (anyAddr 80); s.listen 8
    up.resolve ()
    let _ ← s.accept
    sleep 1000000000
  let _ ← wait up.result!
  let c : Client (IOSim σ) ← TCP.Socket.Client.mk
  c.connect (addr 1 80)
  sleep 10
  return (h, c)

def failsWith (s : String) (r : SimResult α) : Bool :=
  match r.outcome with | .error e => (toString e).startsWith s | _ => false

-- The operating system closes the connections of a killed process.
#guard yields true (runSim fun _ => do
  let (h, c) ← connected
  h.kill
  return (← c.recv? 10).isNone)
#guard failsWith "no such thing (error code: 111" (runSim fun _ => do
  let (h, _) ← connected
  h.kill
  let c : Client (IOSim _) ← TCP.Socket.Client.mk
  c.connect (addr 1 80))
-- Without power, nothing does. Someone who only listens never learns.
#guard (runSim fun _ => do
  let (h, c) ← connected
  h.powerOff
  c.recv? 10).outcome matches .deadlock _
-- Once the machine is back, it rejects what belongs to a connection it does not know.
#guard let r := runSim fun _ => do
    let (h, c) ← connected
    h.powerOff
    c.send "x".toUTF8
    sleep 1000
    h.start (sleep 100000)
    c.recv? 10
  failsWith "resource vanished (error code: 104" r && r.time < 10 * 10^9

-- Hosts have their own ports, workers, and disks, and only their own address.
#guard yields [none, some "1"] (runSim (config := { workers := some 1 }) fun σ => do
  let results ← [1, 2].mapM fun i => do
    let h : Host σ ← Host.new (ip i)
    let p : Promise (IOSim σ) (Option String) ← Promise.new
    h.start do
      let s : Server (IOSim σ) ← TCP.Socket.Server.mk
      s.bind (anyAddr 80); s.listen 8
      let t ← asTask do
        if i == 2 then FS.writeFile "state" "1"
        p.resolve (← load _)
        sleep 1000
      waitOk t
    return p
  results.mapM fun p => wait p.result!)
#guard failsWith "unsupported operation (error code: 99" (runSim fun σ => do
  let h : Host σ ← Host.new (ip 1)
  h.start do
    let s : UDP.Socket (IOSim σ) ← UDP.Socket.mk
    s.bind (addr 2 80)
  sleep 1)
#guard failsWith "a process is already running" (runSim fun σ => do
  let h : Host σ ← Host.new (ip 1)
  h.start (sleep 10)
  h.start (sleep 10))
-- A process can end itself.
#guard (runSim fun σ => do
  let h : Host σ ← Host.new (ip 1)
  h.start do println "a"; h.kill; println "b"
  sleep 10).stdout == ["a"]

/-! ## Signals, clocks, and disks that are full -/

/-- A server that saves its state when asked to stop. -/
def graceful (σ : Type) : IOSim σ Unit := do
  let stop ← Signal.Waiter.mk (m := IOSim σ) .sigterm false
  FS.writeFile "state" "running"
  let n ← stop.wait
  FS.writeFile "state" s!"stopped by {n}"
  Process.exit 0

def afterSignal (s : Std.Async.Signal) : IOSim σ (Option String) := do
  let h : Host σ ← Host.new (ip 1)
  h.start (graceful σ)
  sleep 10
  h.signal s
  sleep 10
  let found : Promise (IOSim σ) (Option String) ← Promise.new
  h.start do found.resolve (← load _)
  wait found.result!

#guard yields (some "stopped by 15") (runSim fun _ => afterSignal .sigterm)
-- Its default action ends the process, for which `start` is no longer an error.
#guard yields (some "running") (runSim fun _ => afterSignal .sigint)
-- This one is ignored by default.
#guard failsWith "a process is already running" (runSim fun _ => afterSignal .sigwinch)

/-- How much time passes on the wall clock of a host while it is set back by an hour. -/
def clockJump : IOSim σ Int := do
  let h : Host σ ← Host.new (ip 1)
  let result : Promise (IOSim σ) Int ← Promise.new
  h.start do
    let t ← getTimestamp
    sleep 1000
    result.resolve ((← getTimestamp).toMillisecondsSinceUnixEpoch.val - t.toMillisecondsSinceUnixEpoch.val)
  sleep 500
  h.setClock (-3600000)
  wait result.result!

#guard yields (1000 - 3600000) (runSim fun _ => clockJump)

/-- Overwriting a file on a full disk loses the old contents too; with a new file they stay. -/
def saveOnFullDisk (how : Method) : IOSim σ (Option String) := do
  let h : Host σ ← Host.new (ip 1)
  let found : Promise (IOSim σ) (Option String) ← Promise.new
  h.start do
    save _ how "1111"
    h.setDiskFull true
    try save _ how "2222" catch _ => pure ()
    found.resolve (← load _)
  wait found.result!

#guard yields (some "") (runSim fun _ => saveOnFullDisk .overwrite)
#guard yields (some "1111") (runSim fun _ => saveOnFullDisk .syncAll)

/-! ## `IO` -/

/-- Compare the simulator with reality. -/
def main : IO Bool := IO.FS.withTempDir fun dir => do
  let real ← fileCases IO dir
  let some sim := (runSim fun _ => do FS.createDirAll dir; fileCases _ dir).value?
    | IO.println "FAIL fileCases: did not finish in the simulator"; return false
  for (r, s) in real.zip sim do
    if r != s then IO.println s!"  in IO:         {r}\n  in simulation: {s}"
  let same := ((real.zip sim).filter fun (r, s) => r == s).length
  let ok := same == real.length && real.length == sim.length
  IO.println s!"{if ok then "ok  " else "FAIL"} fileCases: {same} of {real.length} agree"
  return ok

end HostTests
