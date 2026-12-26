import Std.Time.DateTime.Timestamp
import Std.Async.Signal
import IOSim.Select

/-! # The rest of the system, abstracted over the monad -/

class MonadSystem (m : Type → Type) [MonadConc m] where
  eprintln : String → m Unit
  /-- The next line of the standard input with its line break, or nothing at the end. -/
  readLine : m String
  getEnv : String → m (Option String)
  /-- The wall clock, which can be wrong and can jump. Measure durations with `monoMsNow`. -/
  getTimestamp : m Std.Time.Timestamp
  getRandomBytes : USize → m ByteArray
  /-- End the process at once. -/
  exit : UInt8 → m α
  /-- Run a program and wait for its end. -/
  processOutput : IO.Process.SpawnArgs → m IO.Process.Output
  SignalWaiter : Type
  newSignalWaiter : Std.Async.Signal → (repeating : Bool) → m SignalWaiter
  waitSignal : SignalWaiter → m (MonadConc.Task m (Except IO.Error Int))
  stopSignal : SignalWaiter → m Unit

namespace Conc
variable {m : Type → Type} [MonadConc m] [MonadSystem m]

export MonadSystem (eprintln readLine getEnv getTimestamp getRandomBytes)

namespace Process
def exit (code : UInt8) : m α := MonadSystem.exit code
def output (args : IO.Process.SpawnArgs) : m IO.Process.Output := MonadSystem.processOutput args
/-- The standard output of a program, which has to succeed. -/
def run (args : IO.Process.SpawnArgs) : m String := do
  let out ← output args
  if out.exitCode != 0 then
    throw (.userError s!"process '{args.cmd}' exited with code {out.exitCode}")
  return out.stdout
end Process

namespace Signal

/-- Replaces the default action of a signal from the first `wait` until `stop`. -/
abbrev Waiter (m : Type → Type) [MonadConc m] [MonadSystem m] : Type := MonadSystem.SignalWaiter m

def Waiter.mk (signal : Std.Async.Signal) (repeating : Bool) : m (Waiter m) :=
  MonadSystem.newSignalWaiter signal repeating
def Waiter.waitTask (w : Waiter m) : m (Conc.Task m (Except IO.Error Int)) := MonadSystem.waitSignal w
def Waiter.wait (w : Waiter m) : m Int := do waitOk (← w.waitTask)
def Waiter.stop (w : Waiter m) : m Unit := MonadSystem.stopSignal w
def Waiter.selector (w : Waiter m) : Selector m Unit where
  tryFn := return if ← hasFinished (← w.waitTask) then some () else none
  registerFn waiter := do
    chainTask (← w.waitTask) fun _ => waiter.race (pure ()) (·.resolve (.ok ()))
  unregisterFn := pure ()

end Signal
end Conc
