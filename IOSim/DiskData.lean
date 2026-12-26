/-!
# The state of a disk

See `IOSim.Disk` for what it means.
-/

namespace IOSim.Internal
open System (FilePath)

inductive FileOp where
  | write (offset : Nat) (data : ByteArray)
  | truncate

def FileOp.apply (old : ByteArray) : FileOp → ByteArray
  | .truncate => .empty
  | .write off data =>
    let old := if old.size < off then old ++ .mk (.replicate (off - old.size) 0) else old
    old.extract 0 off ++ data ++ old.extract (off + data.size) old.size

/-- The contents of a file, whatever its name. -/
structure File where
  data : ByteArray := .empty
  /-- What survives for certain. -/
  durable : ByteArray := .empty
  /-- What was done since, oldest first. -/
  pending : List FileOp := []
  deriving Inhabited

inductive NameOp where
  | set (path : String) (file : Nat)
  | rename (old new : String)
  | remove (path : String)

abbrev Names := List (String × Nat)

def NameOp.apply (names : Names) : NameOp → Names
  | .set p f => (p, f) :: names.filter (·.1 != p)
  | .remove p => names.filter (·.1 != p)
  | .rename old new => match names.lookup old with
    | some f => (new, f) :: names.filter fun (p, _) => p != old && p != new
    | none => names

def directory (path : String) : String :=
  let d := (FilePath.mk path).parent.elim "" (·.toString)
  if d.isEmpty then "." else d

/-- The directories in which this changes something. -/
def NameOp.directories : NameOp → List String
  | .set p _ | .remove p => [directory p]
  | .rename old new => [directory old, directory new]

structure Handle where
  file : Nat
  mode : IO.FS.Mode := .read
  offset : Nat := 0
  /-- Written, but not yet passed to the operating system. -/
  buffer : ByteArray := .empty
  deriving Inhabited

structure Disk where
  files : Array File := #[]
  names : Names := []
  durableNames : Names := []
  pendingNames : List NameOp := []
  /-- Handles are numbered per host. They become unusable with the process, which is gone. -/
  handles : Array Handle := #[]
  deriving Inhabited

end IOSim.Internal
