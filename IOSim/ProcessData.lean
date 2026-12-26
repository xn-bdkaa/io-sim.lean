/-! # The state of processes and pipes -/

namespace IOSim.Internal

structure Pipe where
  data : ByteArray := .empty
  /-- How many open ends there are. -/
  readers : Nat := 1
  writers : Nat := 1
  /-- Cells to be resolved when something changes. -/
  watchers : List Nat := []
  deriving Inhabited

/-- What a standard stream is connected to. -/
inductive Stream where
  | console
  | pipe (i : Nat)
  | null
  deriving Inhabited

structure Proc where
  host : Nat := 0
  /-- The main thread. When it is done, the process ends as soon as all its tasks have ended. -/
  main : Nat := 0
  mainDone : Bool := false
  ended : Bool := false
  /-- Returned by the main thread. -/
  code : UInt32 := 0
  /-- For the exit code. -/
  cell : Nat := 0
  env : List (String × String) := []
  /-- The working directory, an absolute path. -/
  cwd : String := "/work"
  parent : Option Nat := none
  /-- The process whose signals from `kill` this one gets as well, because it started the group. -/
  group : Option Nat := none
  title : String := "main"
  priority : Int := 0
  stdin : Stream := .console
  stdout : Stream := .console
  stderr : Stream := .console
  /-- Printed, but not yet written to the pipe. -/
  outBuffer : ByteArray := .empty
  errBuffer : ByteArray := .empty
  deriving Inhabited

end IOSim.Internal
