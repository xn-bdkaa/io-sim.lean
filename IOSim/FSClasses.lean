import IOSim.Classes

/-!
# Files, abstracted over the monad

`MonadFS m` has the basic file operations of `IO.FS`, and `syncPath`, which Lean lacks. How long
written data lasts depends on how far it has got:

| after | survives the end of the process | survives a power failure |
| --- | --- | --- |
| `Handle.write` | no | no |
| `Handle.flush`, `writeFile`, `rename`, `removeFile` | yes | no |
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
  readBinFile : FilePath → m ByteArray
  writeBinFile : FilePath → ByteArray → m Unit
  rename : FilePath → FilePath → m Unit
  removeFile : FilePath → m Unit
  pathExists : FilePath → m Bool
  syncPath : FilePath → m Unit

namespace Conc.FS
variable {m : Type → Type} [MonadConc m] [MonadFS m]

export MonadFS (readBinFile writeBinFile rename removeFile pathExists)

/-- Make the contents of a file, or the names in a directory, survive a power failure. In `IO` this
runs the `sync` program of coreutils, since Lean does not offer `fsync`; that costs about a
millisecond on top of the disk's own time. -/
def syncPath (path : FilePath) : m Unit := MonadFS.syncPath path

abbrev Handle (m : Type → Type) [MonadConc m] [MonadFS m] : Type := MonadFS.Handle m

namespace Handle
def mk (path : FilePath) (mode : IO.FS.Mode) : m (Handle m) := MonadFS.openHandle path mode
def write (h : Handle m) (data : ByteArray) : m Unit := MonadFS.handleWrite h data
def putStr (h : Handle m) (s : String) : m Unit := h.write s.toUTF8
/-- Do not rely on a handle being flushed when it is dropped: a simulation cannot see that. -/
def flush (h : Handle m) : m Unit := MonadFS.handleFlush h
def read (h : Handle m) (bytes : USize) : m ByteArray := MonadFS.handleRead h bytes
end Handle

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

def writeFile (path : FilePath) (s : String) : m Unit := writeBinFile path s.toUTF8

end Conc.FS
