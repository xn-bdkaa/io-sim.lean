/-
Adapted from Init/System/IO.lean (`IO.Process.binOutput` and `output`) of Lean 4 (https://github.com/leanprover/lean4),
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Luke Nelson, Jared Roesch, Leonardo de Moura, Sebastian Ullrich, Mac Malone, Henrik Böving

Changed to work over the classes of this library instead of `IO`; the rest is new.
-/

import IOSim.FSClasses
import IOSim.SystemClasses

/-!
# Child processes, abstracted over the monad

A child that is itself written in Lean can be a program `List String → m UInt32` over the classes of
this library: with `m := IO` it is the `main` of an executable, and in a simulation it is run as a
process of its own, see `Config.programs`.
-/

open IO.Process (Stdio StdioConfig SpawnArgs)

class MonadProcess (m : Type → Type) [MonadConc m] [MonadFS m] where
  Process : Type
  /-- Returns handles for those of the standard streams that are piped. -/
  spawn : SpawnArgs →
    m (Process × Option (MonadFS.Handle m) × Option (MonadFS.Handle m) × Option (MonadFS.Handle m))
  /-- The process without its handle for the standard input, which is closed. -/
  closeStdin : Process → m Process
  wait : Process → m UInt32
  tryWait : Process → m (Option UInt32)
  kill : Process → (force : Bool) → m Unit
  pid : Process → UInt32

namespace Conc.Process
variable {m : Type → Type} [MonadConc m] [MonadFS m]

/-- A handle for a stream that is piped, and nothing for others. -/
@[reducible] def HandleType (m : Type → Type) [MonadConc m] [MonadFS m] : Stdio → Type
  | .piped => FS.Handle m
  | .inherit | .null => Unit

private def handleOf : (s : Stdio) → Option (MonadFS.Handle m) → m (HandleType m s)
  | .piped, some h => pure h
  | .piped, none => throw (.userError "no handle for a piped stream")
  | .inherit, _ | .null, _ => pure ()

/-- A child process and the parent's ends of its pipes. -/
structure Child (m : Type → Type) [MonadConc m] [MonadFS m] [MonadProcess m] (cfg : StdioConfig) where
  private mk ::
  stdin : HandleType m cfg.stdin
  stdout : HandleType m cfg.stdout
  stderr : HandleType m cfg.stderr
  private process : MonadProcess.Process m

variable [MonadProcess m]

/-- Start a program, which then runs alongside. -/
def spawn (args : SpawnArgs) : m (Child m args.toStdioConfig) := do
  let (process, stdin, stdout, stderr) ← MonadProcess.spawn args
  return { stdin := ← handleOf _ stdin, stdout := ← handleOf _ stdout
           stderr := ← handleOf _ stderr, process }

namespace Child
variable {cfg : StdioConfig}

/-- Flush and close the child's standard input, so that it sees the end of it. In `IO` this works by
dropping the handle: do not use the old `Child`, nor its `stdin`, afterwards. `takeStdin` of `IO` is not
available, because a simulation cannot see when a handle is dropped. -/
def closeStdin (c : Child m cfg) : m (Child m { cfg with stdin := .null }) := do
  let (stdout, stderr, process) := (c.stdout, c.stderr, c.process)
  return { stdin := (), stdout, stderr, process := ← MonadProcess.closeStdin process }

/-- Block until the child has ended. Returns its exit code, or 128 and the number of the signal
that ended it. -/
def wait (c : Child m cfg) : m UInt32 := MonadProcess.wait c.process
def tryWait (c : Child m cfg) : m (Option UInt32) := MonadProcess.tryWait c.process
/-- Send `SIGKILL`, or `SIGTERM` if not `force`. -/
def kill (c : Child m cfg) (force := true) : m Unit := MonadProcess.kill c.process force
def pid (c : Child m cfg) : UInt32 := MonadProcess.pid c.process
end Child

/-- Run a program to its end with this input. -/
def binOutput (args : SpawnArgs) (input? : Option ByteArray := none) : m IO.Process.BinOutput := do
  let stdin := if input?.isSome then .piped else .null
  let (process, stdin?, stdout?, stderr?) ←
    MonadProcess.spawn { args with stdin, stdout := .piped, stderr := .piped }
  let some stdout := stdout? | throw (.userError "no handle for a piped stream")
  let some stderr := stderr? | throw (.userError "no handle for a piped stream")
  -- Everything at the same time: the child may be blocked on any of its streams.
  let out ← asTask (prio := .dedicated) (FS.Handle.readBinToEnd stdout)
  let err ← asTask (prio := .dedicated) (FS.Handle.readBinToEnd stderr)
  let mut written := Except.ok ()
  if let (some stdin, some input) := (stdin?, input?) then
    written ← try .ok <$> (do FS.Handle.write stdin input; FS.Handle.flush stdin)
      catch
      -- The child need not read everything.
      | .resourceVanished .. => pure (.ok ())
      | e => pure (.error e)
  let process ← MonadProcess.closeStdin process
  let (out, err) := (← wait out, ← wait err)
  let exitCode ← MonadProcess.wait process
  MonadExcept.ofExcept written
  return { exitCode, stdout := ← MonadExcept.ofExcept out, stderr := ← MonadExcept.ofExcept err }

def output (args : SpawnArgs) (input? : Option String := none) : m IO.Process.Output := do
  let out ← binOutput args (input?.map (·.toUTF8))
  let decode (stream : String) (b : ByteArray) : m String := match String.fromUTF8? b with
    | some s => pure s
    | none => throw (.userError s!"process '{args.cmd}' wrote non-UTF-8 data to its {stream}")
  return { exitCode := out.exitCode, stdout := ← decode "standard output" out.stdout
           stderr := ← decode "standard error" out.stderr }

/-- The standard output of a program, which has to succeed. -/
def run (args : SpawnArgs) (input? : Option String := none) : m String := do
  let out ← output args input?
  if out.exitCode != 0 then
    throw (.userError s!"process '{args.cmd}' exited with code {out.exitCode}\nstderr:\n{out.stderr}")
  return out.stdout

end Conc.Process
