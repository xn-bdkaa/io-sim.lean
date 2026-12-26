import IOSim.Classes

/-!
# Files, abstracted over the monad

`MonadFS m` has the basic file operations of `IO.FS`, and `syncPath`, which Lean lacks. How long
written data lasts depends on how far it has got:

| after | survives the end of the process | survives a power failure |
| --- | --- | --- |
| `Handle.write` | no | no |
| `Handle.flush`, `writeFile`, `rename`, `removeFile`, `createDir` | yes | no |
| `syncPath` of the file, and of its directory if its name is new | yes | yes |
-/

open System (FilePath)

class MonadFS (m : Type → Type) [MonadConc m] where
  Handle : Type
  openHandle : FilePath → IO.FS.Mode → m Handle
  handleWrite : Handle → ByteArray → m Unit
  handleFlush : Handle → m Unit
  /-- Up to so many bytes, none at the end of the file. -/
  handleRead : Handle → USize → m ByteArray
  handleGetLine : Handle → m String
  handleRewind : Handle → m Unit
  handleTruncate : Handle → m Unit
  handleLock : Handle → (exclusive : Bool) → m Unit
  handleTryLock : Handle → (exclusive : Bool) → m Bool
  handleUnlock : Handle → m Unit
  readBinFile : FilePath → m ByteArray
  writeBinFile : FilePath → ByteArray → m Unit
  rename : FilePath → FilePath → m Unit
  removeFile : FilePath → m Unit
  pathExists : FilePath → m Bool
  renameIfNew : FilePath → FilePath → m Unit
  hardLink : (orig link : FilePath) → m Unit
  metadata : FilePath → m IO.FS.Metadata
  createDir : FilePath → m Unit
  removeDir : FilePath → m Unit
  readDir : FilePath → m (Array IO.FS.DirEntry)
  createTempFile : m (Handle × FilePath)
  createTempDir : m FilePath
  syncPath : FilePath → m Unit

namespace Conc.FS
variable {m : Type → Type} [MonadConc m] [MonadFS m]

export MonadFS (readBinFile writeBinFile rename removeFile pathExists renameIfNew hardLink metadata
  createDir removeDir readDir createTempDir)

/-- Make the contents of a file, or the names in a directory, survive a power failure. In `IO` this
runs the `sync` program of coreutils, since Lean does not offer `fsync`; that costs about a
millisecond on top of the disk's own time. -/
def syncPath (path : FilePath) : m Unit := MonadFS.syncPath path

/-- Not reducible, so that `h.read` is found for the handles of a child process. -/
def Handle (m : Type → Type) [MonadConc m] [MonadFS m] : Type := MonadFS.Handle m

namespace Handle
def mk (path : FilePath) (mode : IO.FS.Mode) : m (Handle m) := MonadFS.openHandle path mode
def write (h : Handle m) (data : ByteArray) : m Unit := MonadFS.handleWrite h data
def putStr (h : Handle m) (s : String) : m Unit := h.write s.toUTF8
/-- Do not rely on a handle being flushed when it is dropped: a simulation cannot see that. -/
def flush (h : Handle m) : m Unit := MonadFS.handleFlush h
def read (h : Handle m) (bytes : USize) : m ByteArray := MonadFS.handleRead h bytes
def putStrLn (h : Handle m) (s : String) : m Unit := h.putStr (s.push '\n')
/-- Up to and including the next line break, or nothing at the end of the file. -/
def getLine (h : Handle m) : m String := MonadFS.handleGetLine h
def rewind (h : Handle m) : m Unit := MonadFS.handleRewind h
/-- Cut the file off at the cursor. -/
def truncate (h : Handle m) : m Unit := MonadFS.handleTruncate h
/-- Locks are between handles, and a dropped handle keeps its own in a simulation. -/
def lock (h : Handle m) (exclusive := true) : m Unit := MonadFS.handleLock h exclusive
def tryLock (h : Handle m) (exclusive := true) : m Bool := MonadFS.handleTryLock h exclusive
def unlock (h : Handle m) : m Unit := MonadFS.handleUnlock h

def readBinToEnd (h : Handle m) : m ByteArray := do
  let mut all := ByteArray.empty
  while true do
    let some_ ← h.read 4096
    if some_.isEmpty then break
    all := all ++ some_
  return all

def readToEnd (h : Handle m) : m String := do
  match String.fromUTF8? (← h.readBinToEnd) with
  | some s => return s
  | none => throw (.userError "Tried to read from handle containing non UTF-8 data.")
end Handle

/-- A new empty file, open for writing. -/
def createTempFile : m (Handle m × FilePath) := MonadFS.createTempFile

/-- Open a file for the duration of `f`. The handle must not leave `f`. -/
def withFile (path : FilePath) (mode : IO.FS.Mode) (f : Handle m → m α) : m α := do
  let h : Handle m ← Handle.mk path mode
  let a ← f h
  h.flush
  return a

def readFile (path : FilePath) : m String := do
  match String.fromUTF8? (← readBinFile path) with
  | some s => return s
  | none => throw (.userError s!"Tried to read file '{path}' containing non UTF-8 data.")

/-- The lines of a file, without line breaks. -/
def lines (path : FilePath) : m (Array String) := do
  let h : Handle m ← Handle.mk path .read
  let mut out := #[]
  while true do
    let line ← h.getLine
    if line.isEmpty then break
    let line := if line.endsWith "\n" then (line.dropEnd 1).toString else line
    out := out.push (if line.endsWith "\r" then (line.dropEnd 1).toString else line)
  return out

def isDir (path : FilePath) : m Bool := do
  if ← pathExists path then return (← metadata path).type == .dir else return false

partial def createDirAll (path : FilePath) : m Unit := do
  if ← isDir path then return
  if let some parent := path.parent then
    if !parent.toString.isEmpty then createDirAll parent
  try createDir path catch e => if !(← isDir path) then throw e

partial def removeDirAll (path : FilePath) : m Unit := do
  for e in ← readDir path do
    if ← isDir e.path then removeDirAll e.path else removeFile e.path
  removeDir path

def writeFile (path : FilePath) (s : String) : m Unit := writeBinFile path s.toUTF8

end Conc.FS
