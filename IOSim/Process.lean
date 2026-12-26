import IOSim.Disk

/-!
# A model of processes and pipes

A process has its own threads, workers, sockets, handles, environment and standard streams. As in
reality, what is written to a pipe is buffered: by the process, until it is flushed or 4096 bytes have
come together, and then by the pipe, which holds 65536 bytes. The standard error is not buffered.
-/

namespace IOSim.Internal.Procs

abbrev M := StateM World

def proc (p : Nat) : M Proc := return (← get).procs[p]!
def modifyProc (p : Nat) (f : Proc → Proc) : M Unit :=
  modify fun w => { w with procs := w.procs.modify p f }

/-! ## Pipes -/

def pipe (i : Nat) : M Pipe := return (← get).pipes[i]!

/-- Change a pipe and tell those who wait for that. -/
def modifyPipe (i : Nat) (f : Pipe → Pipe) : M Unit := do
  let watchers := (← pipe i).watchers
  modify fun w => { w with pipes := w.pipes.modify i fun p => { f p with watchers := [] } }
  for c in watchers do Net.resolve c (.ok ())

def newPipe : M Nat := do
  let i := (← get).pipes.size
  modify fun w => { w with pipes := w.pipes.push {} }
  return i

/-- A cell to be resolved when the pipe changes. -/
def watch (i : Nat) : M Nat := do
  let c ← Net.newCell
  modify fun w => { w with pipes := w.pipes.modify i fun p => { p with watchers := c :: p.watchers } }
  return c

inductive ReadResult where
  | data (b : ByteArray)
  | eof
  /-- Try again once this cell is resolved. -/
  | wait (cell : Nat)

/-- Take some of the data in a pipe; `amount` says how much. -/
def readPipe (i : Nat) (amount : ByteArray → Nat) : M ReadResult := do
  let p ← pipe i
  if p.data.isEmpty then
    if p.writers == 0 then return .eof else return .wait (← watch i)
  let n := amount p.data
  modifyPipe i fun p => { p with data := p.data.extract n p.data.size }
  return .data (p.data.extract 0 n)

def pipeSize : Nat := 65536

/-- Write as much as fits. Returns the rest, and a cell to wait for if there is one. -/
def writePipe (i : Nat) (data : ByteArray) : M (Except IO.Error (ByteArray × Option Nat)) := do
  if data.isEmpty then return .ok (.empty, none)
  let p ← pipe i
  if p.readers == 0 then return .error Errno.brokenPipe
  let n := min data.size (pipeSize - p.data.size)
  if n > 0 then modifyPipe i fun p => { p with data := p.data ++ data.extract 0 n }
  if n == data.size then return .ok (.empty, none)
  return .ok (data.extract n data.size, some (← watch i))

def addReader (s : Stream) : M Unit := do
  if let .pipe i := s then modifyPipe i fun p => { p with readers := p.readers + 1 }
def addWriter (s : Stream) : M Unit := do
  if let .pipe i := s then modifyPipe i fun p => { p with writers := p.writers + 1 }
def closeReader (s : Stream) : M Unit := do
  if let .pipe i := s then modifyPipe i fun p => { p with readers := p.readers - 1 }
def closeWriter (s : Stream) : M Unit := do
  if let .pipe i := s then modifyPipe i fun p => { p with writers := p.writers - 1 }

/-! ## Handles for pipes -/

def openPipe (i : Nat) (mode : IO.FS.Mode) : M Nat := do
  let h := (← Disk.disk).handles.size
  let process := (← get).process
  Disk.modifyDisk fun d => { d with handles := d.handles.push { file := 0, mode, process, pipe := some i } }
  return h

/-- Add to the buffer of a handle. Returns whether it should be written now. -/
def bufferPipe (h : Nat) (data : ByteArray) : M (Except IO.Error Bool) := do
  let x ← Disk.handle h
  if x.mode matches .read then return .error Errno.badFileDescriptor
  Disk.modifyHandle h fun x => { x with buffer := x.buffer ++ data }
  return .ok (x.buffer.size + data.size ≥ 4096)

def takeBuffer (h : Nat) : M ByteArray := do
  let x ← Disk.handle h
  Disk.modifyHandle h ({ · with buffer := .empty })
  return x.buffer

def closeHandle (h : Nat) : M Unit := do
  let x ← Disk.handle h
  if x.closed then return
  Disk.modifyHandle h ({ · with closed := true })
  if let some i := x.pipe then
    if x.mode matches .read then closeReader (.pipe i) else closeWriter (.pipe i)

/-! ## Standard streams -/

/-- Take what has been printed but not written, and where it should go. -/
def takeStdio (error : Bool) : M (Option (Nat × ByteArray)) := do
  let p := (← get).process
  let x ← proc p
  let (stream, data) := if error then (x.stderr, x.errBuffer) else (x.stdout, x.outBuffer)
  let .pipe i := stream | return none
  modifyProc p fun x => if error then { x with errBuffer := .empty } else { x with outBuffer := .empty }
  return some (i, data)

/-- A line of the standard input, or the pipe to read it from. -/
def readLine : M (String ⊕ Nat) := do
  match (← proc (← get).process).stdin with
  | .null => return .inl ""
  | .pipe i => return .inr i
  | .console =>
    let w ← get
    match w.env.stdin with
    | [] => return .inl ""
    | line :: stdin => set { w with env := { w.env with stdin } }; return .inl (line ++ "\n")

/-! ## Beginning and end -/

/-- A process on `host`. Its threads are not started here. -/
def create (host : Nat) (x : Proc) : M Nat := do
  let p := (← get).procs.size
  let cell ← Net.newCell
  modify fun w => { w with procs := w.procs.push { x with host, cell } }
  return p

/-- A child of the current process, and the numbers of the parent's handles for its pipes. -/
def spawn (args : IO.Process.SpawnArgs) (cwd : Option String := none) :
    M (Nat × Option Nat × Option Nat × Option Nat) := do
  let w ← get
  let parent ← proc w.process
  -- The parent's end of a stream, and what the child gets.
  let connect (s : IO.Process.Stdio) (inherited : Stream) (input : Bool) :
      M (Stream × Option Nat) := do
    match s with
    | .null => return (.null, none)
    | .inherit => if input then addReader inherited else addWriter inherited
                  return (inherited, none)
    | .piped =>
      let i ← newPipe
      return (.pipe i, some (← openPipe i (if input then .write else .read)))
  let (stdin, i) ← connect args.stdin parent.stdin true
  let (stdout, o) ← connect args.stdout parent.stdout false
  let (stderr, e) ← connect args.stderr parent.stderr false
  let env := args.env.foldl (init := if args.inheritEnv then parent.env else []) fun env (name, v) =>
    (v.map ((name, ·))).toList ++ env.filter (·.1 != name)
  let child : Proc := {
    stdin, stdout, stderr, env, cwd := cwd.getD parent.cwd, parent := w.process, title := args.cmd
    priority := parent.priority, group := if args.setsid then some w.procs.size else parent.group }
  return (← create w.host child, i, o, e)

/-- The process ends, and the operating system cleans up after it. `flush` if it ends by itself. -/
def finish (p : Nat) (code : UInt32) (flush : Bool) : M Unit := do
  let x ← proc p
  if x.ended then return
  modifyProc p ({ · with ended := true, mainDone := true })
  let w ← get
  -- What it has open is on its own host.
  set { w with host := x.host }
  if flush then
    -- This may exceed the size of the pipe, where a real process would still wait.
    if let .pipe i := x.stdout then modifyPipe i fun q => { q with data := q.data ++ x.outBuffer }
  closeReader x.stdin
  closeWriter x.stdout
  closeWriter x.stderr
  for (h, i) in (← Disk.disk).handles.zipIdx do
    if h.process == p then
      Disk.unlock i
      closeHandle i
  Net.endProcess p
  Net.resolve x.cell (.ok (code &&& 255))
  modify ({ · with host := w.host })

/-- Send a signal. Returns the processes that it ends. -/
def signal (p : Nat) (s : Std.Async.Signal) : M (List Nat) := do
  if (← proc p).ended || (← Net.sendSignal p s) then return []
  finish p (128 + (Net.signalNumber s).toNat.toUInt32) (flush := false)
  return [p]

def kill (p : Nat) : M (List Nat) := do
  if (← proc p).ended then return []
  finish p 137 (flush := false)
  return [p]

/-- What `Child.kill` does: if the child has started a group, everyone in it gets the signal. -/
def killChild (p : Nat) (force : Bool) : M (List Nat) := do
  let procs := (← get).procs
  let targets := if (← proc p).group != some p then [p] else
    (List.range procs.size).filter fun q => procs[q]!.group == some p
  let mut ended := []
  for q in targets do ended := ended ++ (← if force then kill q else signal q .sigterm)
  return ended

/-- The host loses its power. Returns all its processes. -/
def powerOff (host : Nat) : M (List Nat) := do
  Net.powerOff host
  let w ← get
  set { w with host }
  Disk.powerFailure
  modify ({ · with host := w.host })
  let ps := (List.range w.procs.size).filter fun p => w.procs[p]!.host == host
  for p in ps do modifyProc p ({ · with ended := true, mainDone := true })
  return ps

end IOSim.Internal.Procs
