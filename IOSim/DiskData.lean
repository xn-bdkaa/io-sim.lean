/-!
# The state of a disk

See `IOSim.Disk` for what it means.
-/

namespace IOSim.Internal
open System (FilePath)

inductive FileOp where
  | write (offset : Nat) (data : ByteArray)
  | truncate (size : Nat)

def FileOp.apply (old : ByteArray) : FileOp → ByteArray
  | .truncate n => extend n old |>.extract 0 n
  | .write off data => extend off old |>.extract 0 off |> (· ++ data ++ old.extract (off + data.size) old.size)
where
  extend (n : Nat) (b : ByteArray) : ByteArray :=
    if b.size < n then b ++ .mk (.replicate (n - b.size) 0) else b

structure Lock where
  handle : Nat
  exclusive : Bool

/-- A file or directory, whatever its name. -/
structure File where
  isDir : Bool := false
  data : ByteArray := .empty
  /-- What survives for certain. -/
  durable : ByteArray := .empty
  /-- What was done since, oldest first. -/
  pending : List FileOp := []
  /-- Wall clock, in milliseconds. -/
  modified : Int := 0
  locks : List Lock := []
  /-- Cells to be resolved when a lock is released. -/
  lockWaiters : List Nat := []
  deriving Inhabited

inductive NameOp where
  | set (path : String) (file : Nat)
  /-- Moves everything below a directory as well. -/
  | rename (old new : String)
  | remove (path : String)

/-- All paths, including those below directories. -/
abbrev Names := List (String × Nat)

/-- The directory a path is in. The names `.` and `/` stand for themselves. -/
def directory (path : String) : String :=
  let d := (FilePath.mk path).parent.elim "" (·.toString)
  if d.isEmpty then "." else d

def below (dir path : String) : Bool := path.startsWith (dir ++ "/")

def NameOp.apply (names : Names) : NameOp → Names
  | .set p f => (p, f) :: names.filter (·.1 != p)
  | .remove p => names.filter (·.1 != p)
  | .rename old new =>
    if names.lookup old |>.isNone then names else
    (names.filter fun (p, _) => p != new && !below new p).map fun (p, f) =>
      if p == old then (new, f)
      else if below old p then (new ++ (p.drop old.length).toString, f)
      else (p, f)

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
  /-- The process that has opened it. -/
  process : Nat := 0
  /-- One end of a pipe, instead of a file. -/
  pipe : Option Nat := none
  closed : Bool := false
  deriving Inhabited

structure Disk where
  files : Array File := #[]
  names : Names := []
  durableNames : Names := []
  pendingNames : List NameOp := []
  /-- Handles are numbered per host. -/
  handles : Array Handle := #[]
  /-- Whether writing fails for lack of space. -/
  full : Bool := false
  temporary : Nat := 0
  deriving Inhabited

end IOSim.Internal
