import Std.Time.DateTime.Timestamp
import Std.Async.Signal
import Std.Async.System
import Std.Async.Process
import IOSim.Select

/-! # The rest of the system, abstracted over the monad -/

open Std.Async.System Std.IO.Process in
/-- Functions of `Std.Async.System` and `Std.IO.Process`, where they are documented. -/
inductive Conc.SystemCall : Type → Type where
  | getSystemInfo : SystemCall OSInfo
  | getCPUInfo : SystemCall (Array CPUInfo)
  | getUpTime : SystemCall Std.Time.Second.Offset
  | getHostName : SystemCall String
  | getHomeDir : SystemCall System.FilePath
  | getTmpDir : SystemCall System.FilePath
  | getCurrentUser : SystemCall SystemUser
  | getGroup (id : GroupId) : SystemCall (Option GroupInfo)
  | getEnvironment : SystemCall (Array (String × String))
  | setEnvVar (name value : String) : SystemCall Unit
  | unsetEnvVar (name : String) : SystemCall Unit
  | getCwd : SystemCall System.FilePath
  | setCwd (path : System.FilePath) : SystemCall Unit
  | getId : SystemCall PId
  | getParentId : SystemCall PId
  | getProcessTitle : SystemCall String
  | setProcessTitle (title : String) : SystemCall Unit
  | getPriority (pid : PId) : SystemCall Int64
  | setPriority (pid : PId) (priority : Int64) : SystemCall Unit
  | getExecutablePath : SystemCall System.FilePath
  | getResourceUsage : SystemCall ResourceUsageStats
  | freeMemory : SystemCall UInt64
  | totalMemory : SystemCall UInt64
  | constrainedMemory : SystemCall UInt64
  | availableMemory : SystemCall UInt64

class MonadSystem (m : Type → Type) [MonadConc m] where
  call : Conc.SystemCall α → m α
  /-- Print without a line break. -/
  print : String → m Unit
  eprint : String → m Unit
  /-- If the standard output is a pipe, what is printed only arrives after this, after some kilobytes, or
  at the end of the process. -/
  flushStdout : m Unit
  /-- The next line of the standard input with its line break, or nothing at the end. -/
  readLine : m String
  getEnv : String → m (Option String)
  /-- The wall clock, which can be wrong and can jump. Measure durations with `monoMsNow`. -/
  getTimestamp : m Std.Time.Timestamp
  getRandomBytes : USize → m ByteArray
  /-- End the process at once. -/
  exit : UInt8 → m α
  SignalWaiter : Type
  newSignalWaiter : Std.Async.Signal → (repeating : Bool) → m SignalWaiter
  waitSignal : SignalWaiter → m (MonadConc.Task m (Except IO.Error Int))
  stopSignal : SignalWaiter → m Unit

namespace Conc
variable {m : Type → Type} [MonadConc m] [MonadSystem m]

export MonadSystem (print eprint flushStdout readLine getEnv getTimestamp getRandomBytes)

/-- Ask or tell the operating system something, as in `call .getHostName`. -/
def call (c : SystemCall α) : m α := MonadSystem.call c

def eprintln (s : String) : m Unit := eprint (s.push '\n')

namespace Process
def exit (code : UInt8) : m α := MonadSystem.exit code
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
