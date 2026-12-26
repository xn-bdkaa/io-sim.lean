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

Directories are not modelled: every directory exists.
-/

namespace IOSim
open System (FilePath)

namespace Errno
def noSuchFile (path : String) : IO.Error := .noFileOrDirectory path 2 "no such file or directory"
def fileExists (path : FilePath) : IO.Error :=
  .alreadyExists path.toString 17 "file already exists"
end Errno

namespace Internal

namespace Disk

abbrev M := StateM World

def disk : M Disk := do let w ← get; return w.disks[w.host]!
def modifyDisk (f : Disk → Disk) : M Unit :=
  modify fun w => { w with disks := w.disks.modify w.host f }

def fileOp (file : Nat) (op : FileOp) : M Unit := modifyDisk fun d => { d with
  files := d.files.modify file fun f =>
    { f with data := op.apply f.data, pending := f.pending ++ [op] } }

def nameOp (op : NameOp) : M Unit := modifyDisk fun d => { d with
  names := op.apply d.names, pendingNames := d.pendingNames ++ [op] }

def lookup (path : FilePath) : M (Option Nat) :=
  return (← disk).names.lookup path.normalize.toString

def create (path : FilePath) : M Nat := do
  let f := (← disk).files.size
  modifyDisk fun d => { d with files := d.files.push {} }
  nameOp (.set path.normalize.toString f)
  return f

/-- The file to be used in this mode, created or truncated if necessary. -/
def openFile (path : FilePath) (mode : IO.FS.Mode) : M (Except IO.Error Nat) := do
  match mode, ← lookup path with
  | .writeNew, some _ => return .error (Errno.fileExists path)
  | .write, some f => fileOp f .truncate; return .ok f
  | _, some f => return .ok f
  | .read, none | .readWrite, none => return .error (Errno.noSuchFile path.toString)
  | _, none => return .ok (← create path)

def openHandle (path : FilePath) (mode : IO.FS.Mode) : M (Except IO.Error Nat) := do
  match ← openFile path mode with
  | .error e => return .error e
  | .ok file =>
    let h := (← disk).handles.size
    modifyDisk fun d => { d with handles := d.handles.push { file, mode } }
    return .ok h

def modifyHandle (h : Nat) (f : Handle → Handle) : M Unit :=
  modifyDisk fun d => { d with handles := d.handles.modify h f }

def flush (h : Nat) : M (Except IO.Error Unit) := do
  let d ← disk
  let handle := d.handles[h]!
  if handle.buffer.isEmpty then return .ok ()
  let offset := if handle.mode matches .append then d.files[handle.file]!.data.size else handle.offset
  fileOp handle.file (.write offset handle.buffer)
  modifyHandle h ({ · with buffer := .empty, offset := offset + handle.buffer.size })
  return .ok ()

def write (h : Nat) (data : ByteArray) : M (Except IO.Error Unit) := do
  let handle := (← disk).handles[h]!
  if handle.mode matches .read then return .error Errno.badFileDescriptor
  modifyHandle h fun x => { x with buffer := x.buffer ++ data }
  -- Like the C library, do not let the buffer grow.
  if handle.buffer.size + data.size ≥ 4096 then flush h else return .ok ()

def read (h : Nat) (n : Nat) : M (Except IO.Error ByteArray) := do
  if (← disk).handles[h]!.mode matches .write | .writeNew | .append then
    return .error Errno.badFileDescriptor
  let _ ← flush h
  let d ← disk
  let handle := d.handles[h]!
  let data := d.files[handle.file]!.data.extract handle.offset (handle.offset + n)
  modifyHandle h ({ · with offset := handle.offset + data.size })
  return .ok data

def readFile (path : FilePath) : M (Except IO.Error ByteArray) := do
  match ← openFile path .read with
  | .error e => return .error e
  | .ok f => return .ok (← disk).files[f]!.data

/-- Truncating and writing are two steps. -/
def truncateFile (path : FilePath) : M (Except IO.Error Nat) := openFile path .write

def rename (old new : FilePath) : M (Except IO.Error Unit) := do
  if (← lookup old).isNone then return .error (Errno.noSuchFile s!"{old} and/or {new}")
  nameOp (.rename old.normalize.toString new.normalize.toString)
  return .ok ()

def removeFile (path : FilePath) : M (Except IO.Error Unit) := do
  if (← lookup path).isNone then return .error (Errno.noSuchFile path.toString)
  nameOp (.remove path.normalize.toString)
  return .ok ()

/-- A path that is not a file is taken to be a directory. -/
def syncPath (path : FilePath) : M Unit := do
  match ← lookup path with
  | some f => modifyDisk fun d => { d with
      files := d.files.modify f fun f => { f with durable := f.data, pending := [] } }
  | none =>
    let dir := path.normalize.toString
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
    return ({ data, durable := data } : File)
  let kept ← Net.random 0 d.pendingNames.length
  let names := (d.pendingNames.take kept).foldl NameOp.apply d.durableNames
  modifyDisk fun d => { d with files, names, durableNames := names, pendingNames := [] }

end Disk
end Internal
end IOSim
