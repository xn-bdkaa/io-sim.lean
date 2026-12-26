import IOSim.Network

/-!
# A model of a disk

Every host has its own. The disk distinguishes what programs see from what would survive a power
failure. If there is one, for each file separately, some first part of the writes since its last
`syncPath` survives, the last of them possibly cut short. So does some first part of the changes to
names (creation, renaming, removal) since the last `syncPath` of a directory, regardless of the
contents of the files. In particular a file that was written and then renamed over another may
be found under its new name, but empty.

`syncPath` takes 1 to 10 ms and has its effect at the end, so that a crash can come in between. All
other operations take no time.

The directories `/` and `/work`, where processes start, always exist. There are no symbolic links.
-/

namespace IOSim
open System (FilePath)

namespace Errno
def noSuchFile (path : String) : IO.Error := .noFileOrDirectory path 2 "no such file or directory"
def fileExists (path : String) : IO.Error := .alreadyExists path 17 "file already exists"
def notDirectory (path : String) : IO.Error := .inappropriateType path 20 "not a directory"
def isDirectory (path : Option String) : IO.Error :=
  .inappropriateType path 21 "illegal operation on a directory"
def noSpace : IO.Error := .resourceExhausted none 28 "no space left on device"
def notEmpty : IO.Error := .unsatisfiedConstraints 39 "directory not empty"
def notPermitted (path : String) : IO.Error :=
  .permissionDenied path 1 "operation not permitted"
end Errno

namespace Internal.Disk

abbrev M := StateM World
/-- Operations that can fail. -/
abbrev E := ExceptT IO.Error M

/-- For actions that only use the disk of the host, and its clock. -/
def precise (x : M α) : M α := do
  Net.touch (.disk (← get).host) true
  modify ({ · with precise := true })
  x
def disk : M Disk := do let w ← get; return w.disks[w.host]!
def modifyDisk (f : Disk → Disk) : M Unit :=
  modify fun w => { w with disks := w.disks.modify w.host f }
def modifyFile (file : Nat) (f : File → File) : M Unit :=
  modifyDisk fun d => { d with files := d.files.modify file f }
def file (i : Nat) : M File := return (← disk).files[i]!

def fileOp (i : Nat) (op : FileOp) : M Unit := do
  let modified ← Net.wallClock
  modifyFile i fun f => { f with data := op.apply f.data, pending := f.pending ++ [op], modified }

def writeAt (i offset : Nat) (data : ByteArray) : E Unit := do
  if (← disk).full && !data.isEmpty then throw Errno.noSpace
  fileOp i (.write offset data)

def nameOp (op : NameOp) : M Unit := modifyDisk fun d => { d with
  names := op.apply d.names, pendingNames := d.pendingNames ++ [op] }

/-! ## Names -/

/-- The directory in which processes start. -/
def home : String := "/work"

/-- Make a path absolute, and remove `.`, `..` and the like. -/
def absolute (cwd : String) (path : FilePath) : String :=
  let path := if path.isAbsolute then path.toString else cwd ++ "/" ++ path.toString
  let parts := (path.splitOn "/").foldl (init := []) fun parts part => match part with
    | "" | "." => parts
    | ".." => parts.tail
    | part => part :: parts
  "/" ++ "/".intercalate parts.reverse

/-- The absolute path, by which files are known. -/
def key (path : FilePath) : M String := do
  let w ← get
  return absolute ((w.procs[w.process]?.map (·.cwd)).getD home) path
def isRoot (key : String) : Bool := key == home || key == "/"

inductive Found where
  | nothing
  | file (i : Nat)
  | directory

def find (path : FilePath) : M Found := do
  if isRoot (← key path) then return .directory
  let d ← disk
  return match d.names.lookup (← key path) with
    | none => .nothing
    | some i => if d.files[i]!.isDir then .directory else .file i

def exists_ (path : FilePath) : M Bool := return !(← find path) matches .nothing

/-- Fail unless the path is in a directory. `name` is the one to report. -/
def checkParent (path : FilePath) (name := path.toString) : E Unit := do
  let mut dir := directory (← key path)
  -- The first directory that exists decides about the error.
  while !isRoot dir do
    match ← find dir with
    | .file _ => throw (Errno.notDirectory name)
    | .directory => if dir == directory (← key path) then return else throw (Errno.noSuchFile name)
    | .nothing => dir := directory dir
  if !isRoot (directory (← key path)) then throw (Errno.noSuchFile name)

def create (path : FilePath) (isDir := false) : M Nat := do
  let i := (← disk).files.size
  let modified ← Net.wallClock
  modifyDisk fun d => { d with files := d.files.push { isDir, modified } }
  nameOp (.set (← key path) i)
  return i

def children (dir : FilePath) : M (List String) := do
  let dir ← key dir
  return (← disk).names.map (·.1) |>.filter (directory · == dir)

def pair (a b : FilePath) : String := s!"{a} and/or {b}"

def rename (old new : FilePath) (replace := true) : E Unit := do
  let both := pair old new
  checkParent old both
  if (← find old) matches .nothing then throw (Errno.noSuchFile both)
  checkParent new both
  if below (← key old) (← key new) then
    throw (.invalidArgument both 22 "invalid argument")
  if !replace && (← exists_ new) then throw (Errno.fileExists both)
  if (← key old) == (← key new) then return
  match ← find old, ← find new with
  | .file _, .directory => throw (Errno.isDirectory both)
  | .directory, .file _ => throw (Errno.notDirectory both)
  | .directory, .directory => if !(← children new).isEmpty then throw Errno.notEmpty
  | _, _ => pure ()
  nameOp (.rename (← key old) (← key new))

def hardLink (orig link : FilePath) : E Unit := do
  checkParent orig
  match ← find orig with
  | .nothing => throw (Errno.noSuchFile orig.toString)
  | .directory => throw (Errno.notPermitted orig.toString)
  | .file i =>
    if ← exists_ link then throw (Errno.fileExists orig.toString)
    checkParent link orig.toString
    nameOp (.set (← key link) i)

def removeFile (path : FilePath) : E Unit := do
  checkParent path
  match ← find path with
  | .nothing => throw (Errno.noSuchFile path.toString)
  | .directory => throw (Errno.isDirectory path.toString)
  | .file _ => nameOp (.remove (← key path))

def createDir (path : FilePath) : E Unit := do
  if ← exists_ path then throw (Errno.fileExists path.toString)
  checkParent path
  discard (create path (isDir := true))

def removeDir (path : FilePath) : E Unit := do
  checkParent path
  match ← find path with
  | .nothing => throw (Errno.noSuchFile path.toString)
  | .file _ => throw (Errno.notDirectory path.toString)
  | .directory =>
    if !(← children path).isEmpty then throw Errno.notEmpty
    nameOp (.remove (← key path))

def readDir (path : FilePath) : E (Array IO.FS.DirEntry) := do
  checkParent path
  match ← find path with
  | .nothing => throw (Errno.noSuchFile path.toString)
  | .file _ => throw (Errno.notDirectory path.toString)
  | .directory =>
    return (← children path).toArray.map fun p =>
      { root := path, fileName := (FilePath.mk p).fileName.getD "" }

def metadata (path : FilePath) : E IO.FS.Metadata := do
  checkParent path
  let info (type : IO.FS.FileType) (f : File) (numLinks : Nat) : IO.FS.Metadata :=
    let time : IO.FS.SystemTime :=
      { sec := f.modified / 1000, nsec := (f.modified % 1000).toNat.toUInt32 * 1000000 }
    { accessed := time, modified := time, byteSize := f.data.size.toUInt64, type
      numLinks := numLinks.toUInt64 }
  let d ← disk
  match ← find path with
  | .nothing => throw (Errno.noSuchFile path.toString)
  | .file i => return info .file d.files[i]! (d.names.filter (·.2 == i)).length
  | .directory => return info .dir ((d.names.lookup (← key path)).map (d.files[·]!) |>.getD {}) 1

/-- The absolute path of a directory, to work in it. -/
def enter (path : FilePath) : E String := do
  checkParent path
  match ← find path with
  | .nothing => throw (Errno.noSuchFile path.toString)
  | .file _ => throw (Errno.notDirectory path.toString)
  | .directory => key path

/-! ## Handles -/

/-- The file to be used in this mode, created or truncated if necessary. -/
def openFile (path : FilePath) (mode : IO.FS.Mode) : E Nat := do
  checkParent path
  match mode, ← find path with
  | .writeNew, .file _ | .writeNew, .directory => throw (Errno.fileExists path.toString)
  -- Really, only the first read fails.
  | .read, .directory => throw (Errno.isDirectory none)
  | _, .directory => throw (Errno.isDirectory path.toString)
  | .write, .file i => fileOp i (.truncate 0); return i
  | _, .file i => return i
  | .read, .nothing | .readWrite, .nothing => throw (Errno.noSuchFile path.toString)
  | _, .nothing => create path

def openHandle (path : FilePath) (mode : IO.FS.Mode) : E Nat := do
  let file ← openFile path mode
  let h := (← disk).handles.size
  let process := (← get).process
  modifyDisk fun d => { d with handles := d.handles.push { file, mode, process } }
  return h

def handle (h : Nat) : M Handle := return (← disk).handles[h]!
def modifyHandle (h : Nat) (f : Handle → Handle) : M Unit :=
  modifyDisk fun d => { d with handles := d.handles.modify h f }

def flush (h : Nat) : E Unit := do
  let x ← handle h
  if x.buffer.isEmpty then return
  let offset ← if x.mode matches .append then pure (← file x.file).data.size else pure x.offset
  -- The C library forgets what it could not write.
  modifyHandle h ({ · with buffer := .empty })
  writeAt x.file offset x.buffer
  modifyHandle h ({ · with offset := offset + x.buffer.size })

def isWritable (x : Handle) : Bool := !x.mode matches .read
def isReadable (x : Handle) : Bool := x.mode matches .read | .readWrite

def write (h : Nat) (data : ByteArray) : E Unit := do
  let x ← handle h
  if !isWritable x then throw Errno.badFileDescriptor
  modifyHandle h fun x => { x with buffer := x.buffer ++ data }
  -- Like the C library, do not let the buffer grow.
  if x.buffer.size + data.size ≥ 4096 then flush h

/-- What is left to read. -/
def rest (h : Nat) : E ByteArray := do
  if !isReadable (← handle h) then throw Errno.badFileDescriptor
  flush h
  let x ← handle h
  let data := (← file x.file).data
  return data.extract x.offset data.size

def read (h n : Nat) : E ByteArray := do
  let data := (← rest h).extract 0 n
  modifyHandle h fun x => { x with offset := x.offset + data.size }
  return data

def getLine (h : Nat) : E String := do
  let data ← rest h
  let n := (data.toList.findIdx? (· == 10)).elim data.size (· + 1)
  match String.fromUTF8? (← read h n) with
  | some s => return s
  | none => throw (.invalidArgument none 84 "invalid or incomplete multibyte or wide character")

def rewind (h : Nat) : E Unit := do
  flush h
  modifyHandle h ({ · with offset := 0 })

def truncate (h : Nat) : E Unit := do
  flush h
  let x ← handle h
  if !isWritable x then throw Errno.invalidArgument
  fileOp x.file (.truncate x.offset)

/-- True if the handle has the lock now. -/
def tryLock (h : Nat) (exclusive : Bool) : M Bool := do
  let i := (← handle h).file
  let others := (← file i).locks.filter (·.handle != h)
  if others.any fun l => l.exclusive || exclusive then return false
  modifyFile i ({ · with locks := { handle := h, exclusive } :: others })
  return true

/-- Resolved when it is worth trying again. -/
def watchLock (h : Nat) : M Nat := do
  let cell ← Net.newCell
  let i := (← handle h).file
  modifyFile i fun f => { f with lockWaiters := cell :: f.lockWaiters }
  return cell

def unlock (h : Nat) : M Unit := do
  let x ← handle h
  if x.pipe.isSome then return
  let i := x.file
  let waiters := (← file i).lockWaiters
  modifyFile i fun f => { f with locks := f.locks.filter (·.handle != h), lockWaiters := [] }
  for c in waiters do Net.resolve c (.ok ())

/-! ## Whole files -/

def readFile (path : FilePath) : E ByteArray := do return (← file (← openFile path .read)).data

def createTemp (isDir : Bool) : M FilePath := do
  let n := (← disk).temporary
  modifyDisk fun d => { d with temporary := n + 1 }
  if !(← exists_ "/tmp") then discard (create "/tmp" (isDir := true))
  let path : FilePath := s!"/tmp/tmp.{n}"
  if isDir then discard (create path (isDir := true))
  return path

/-! ## Crashes -/

def syncPath (path : FilePath) : E Unit := do
  checkParent path
  match ← find path with
  | .nothing => throw (Errno.noSuchFile path.toString)
  | .file i => modifyFile i fun f => { f with durable := f.data, pending := [] }
  | .directory =>
    let dir ← key path
    modifyDisk fun d =>
    let (now, later) := d.pendingNames.partition (·.directories.contains dir)
    { d with durableNames := now.foldl NameOp.apply d.durableNames, pendingNames := later }


/-- Lose what is not durable, except for a random part. -/
def powerFailure : M Unit := do
  let d ← disk
  let files ← d.files.mapM fun f => do
    let kept ← Net.random 0 f.pending.length
    let mut data := (f.pending.take kept).foldl FileOp.apply f.durable
    if let some (FileOp.write off b) := f.pending[kept]? then
      data := FileOp.apply data (.write off (b.extract 0 (← Net.random 0 b.size)))
    return { f with data, durable := data, pending := [], locks := [], lockWaiters := [] }
  let kept ← Net.random 0 d.pendingNames.length
  let names := (d.pendingNames.take kept).foldl NameOp.apply d.durableNames
  -- What is in a lost directory is lost.
  let rec reachable (fuel : Nat) (p : String) : Bool := match fuel with
    | 0 => false
    | n + 1 => isRoot p || ((names.lookup p).isSome && reachable n (directory p))
  let names := names.filter fun (p, _) => reachable (p.length + 1) p
  modifyDisk fun d => { d with files, names, durableNames := names, pendingNames := [] }

end Internal.Disk
end IOSim
