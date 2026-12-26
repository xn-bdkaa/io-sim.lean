import IOSim

/-!
Child processes. `child` and `parent` run for real, where the child is this very executable started
again, and in the simulator. They have to agree.
-/

open Conc IOSim

namespace ProcessTests

section Programs
variable (m : Type → Type) [MonadConc m] [MonadFS m] [MonadSystem m] [MonadProcess m]

/-- The program that is started, with something to do for each argument. -/
def child : List String → m UInt32
  | ["echo"] => do
    while true do
      let line ← readLine
      if line.isEmpty then break
      println s!"<{line.trimAscii}>"
      flushStdout
    return 7
  | ["buffered"] => do println "a"; sleep 200; println "b"; return 0
  | ["sleep"] => do println "a"; eprintln "e"; sleep 3000; return 0
  | ["throw"] => do println "a"; throw (.userError "bad")
  | ["exit"] => do
    let _ ← asTask do sleep 100; println "late"
    println "a"
    Process.exit 5
  | ["code"] => return 300
  | ["tasks"] => do
    let _ ← asTask do sleep 100; println "late"
    println "main"
    return 3
  | ["much"] => do
    for _ in [0:40000] do println "0123456789"
    eprintln "done"
    return 0
  | ["env"] => do println s!"{← getEnv "A"} {← getEnv "B"}"; return 0
  | ["nap"] => do sleep 1000; return 0
  | ["family", cmd] => do
    let c ← Process.spawn { cmd, args := #["child", "nap"] }
    println "ready"; flushStdout
    c.wait
  | ["cwd"] => do println s!"{← call .getCwd}"; return 0
  | ["setenv"] => do
    call (.setEnvVar "A" "5"); call (.setEnvVar "B" "6"); call (.unsetEnvVar "B")
    println s!"{← getEnv "A"} {← getEnv "B"}"
    return 0
  | ["parent"] => do println s!"{(← call .getParentId).toUInt64}"; return 0
  | ["sigterm"] => do
    let w : Signal.Waiter m ← Signal.Waiter.mk .sigterm false
    let t ← w.waitTask
    println "ready"; flushStdout
    let n ← waitOk t
    println s!"signal {n}"
    return 0
  | ["nested", cmd] => do
    let out ← Process.output { cmd, args := #["child", "echo"] } (some "x\ny")
    print s!"{out.exitCode} {out.stdout.quote}"
    return 0
  | ["orphan", cmd] => do
    let c ← Process.spawn { cmd, args := #["child", "buffered"] }
    println s!"{(← c.tryWait).isNone}"
    return 0
  | _ => return 9

/-- One line for each thing tried. `cmd` runs `child` if its first argument is `child`. -/
def parent (cmd : String) : m (List String) := do
  let out : Ref m (List String) ← mkRef []
  let rec show_ {α} [ToString α] (name : String) (x : m α) : m Unit := do
    let r ← try toString <$> x catch e => pure s!"error: {e}"
    out.modify (s!"{name}: {r}" :: ·)
  let args (which : List String) : IO.Process.SpawnArgs :=
    { cmd, args := ("child" :: which).toArray }
  let piped (which : String) : IO.Process.SpawnArgs :=
    { args [which] with stdin := .piped, stdout := .piped, stderr := .piped }
  let quote (x : m String) : m String := String.quote <$> x

  let c ← Process.spawn (piped "echo")
  c.stdin.putStr "one\n"; c.stdin.flush
  show_ "echo" (quote c.stdout.getLine)
  show_ "still running" ((·.isNone) <$> c.tryWait)
  c.stdin.putStr "two\nthree"
  let c ← c.closeStdin
  show_ "the rest" (quote c.stdout.readToEnd)
  show_ "exit code" c.wait
  show_ "  again" c.wait
  show_ "  tryWait" c.tryWait
  show_ "kill a dead one" (do c.kill; return ())

  let c ← Process.spawn (piped "buffered")
  let t ← monoMsNow
  show_ "buffered" (quote c.stdout.getLine)
  show_ "  came late" (do return decide ((← monoMsNow) - t ≥ 150))
  show_ "  exit code" c.wait

  let c ← Process.spawn (piped "sleep")
  show_ "standard error is not buffered" (quote c.stderr.getLine)
  c.kill
  show_ "killed" c.wait
  show_ "  its buffer is lost" (quote c.stdout.readToEnd)
  let c ← Process.spawn (piped "sleep")
  show_ "wait until it runs" (quote c.stderr.getLine)
  c.kill (force := false)
  show_ "terminated" c.wait
  let c ← Process.spawn (piped "sigterm")
  show_ "handles a signal" (quote c.stdout.getLine)
  c.kill (force := false)
  show_ "  output" (quote c.stdout.readToEnd)
  show_ "  exit code" c.wait

  let all (which : List String) (input? : Option String := none) : m String := do
    let out ← Process.output (args which) input?
    return s!"{out.exitCode} {out.stdout.quote} {out.stderr.quote}"
  for which in ["throw", "exit", "code", "tasks"] do show_ which (all [which])
  show_ "input" (all ["echo"] (some "x\ny\n"))
  show_ "input not read" (all ["code"] (some ("".pushn 'x' 1000000)))
  show_ "much output" (do
    let out ← Process.binOutput (args ["much"])
    return (out.exitCode, out.stdout.size, out.stderr.size))
  show_ "environment" (quote (Process.run
    { args ["env"] with env := #[("A", some "1"), ("B", some "2"), ("B", none)] }))
  show_ "  not inherited" (do
    let e := { args ["env"] with env := #[("B", some "2")], inheritEnv := false }
    quote (Process.run e))
  show_ "change the environment" (all ["setenv"])
  show_ "working directory" (Process.run { args ["cwd"] with cwd := some "/" })
  show_ "  missing" (Process.run { args ["cwd"] with cwd := some "/no/such" })
  show_ "parent" (do
    let id ← Process.run (args ["parent"])
    return id.trimAscii.toString == toString (← call .getId).toUInt64)
  -- The grandchild has the pipe as well, so its end tells when both are gone.
  for setsid in [false, true] do
    let c ← Process.spawn { args ["family", cmd] with stdout := .piped, setsid }
    show_ s!"kill a family, setsid {setsid}" (quote c.stdout.getLine)
    let t ← monoMsNow
    c.kill
    show_ "  code" c.wait
    discard c.stdout.readBinToEnd
    show_ "  all gone at once" (do return decide ((← monoMsNow) - t < 500))
  show_ "nested" (all ["nested", cmd])
  show_ "orphan" (all ["orphan", cmd])
  show_ "run, failing" (Process.run (args ["throw"]))
  show_ "no such program" (Process.run { cmd := "no-such-program" })

  let c ← Process.spawn (piped "much")
  show_ "read part" ((·.size) <$> c.stdout.read 5)
  sleep 100
  show_ "  blocked by a full pipe" ((·.isNone) <$> c.tryWait)
  show_ "  rest" ((·.size) <$> c.stdout.readBinToEnd)
  show_ "  exit code" c.wait
  let c ← Process.spawn (piped "code")
  discard c.wait
  show_ "write to a dead one" (do c.stdin.putStr "x"; c.stdin.flush)
  let c ← Process.spawn { args ["echo"] with stdin := .null, stdout := .null }
  show_ "null" c.wait
  return (← out.get).reverse

/-- Give input to a child, and only then read what it says about it. -/
def writeThenRead (cmd : String) (lines : Nat) : m Nat := do
  let c ← Process.spawn { cmd, args := #["child", "echo"], stdin := .piped, stdout := .piped }
  for _ in [0:lines] do c.stdin.putStr "0123456789\n"
  let c ← c.closeStdin
  let out ← c.stdout.readBinToEnd
  discard c.wait
  return out.size

end Programs

/-! ## Simulation -/

def programs : List (String × Program) := [("me", .ofMain fun _ args => child _ (args.drop 1))]
def config : Config := { programs, env := [("PATH", "/bin")] }

def simulated : List String := (runSim (config := config) fun _ => parent _ "me").value?.getD []

#guard !simulated.isEmpty
-- Neither the schedule nor the monad makes a difference.
#guard fuzz (fun _ => parent _ "me") (·.value? == some simulated) config (runs := 10) |>.isPassed
#guard (runSim (config := config) fun σ => (parent (Async (IOSim σ)) "me").block).value? == some simulated

-- With enough data, both sides wait for the other one to read.
#guard (runSim (config := config) fun _ => writeThenRead _ "me" 100).value? == some 1300
#guard (runSim (config := config) fun _ => writeThenRead _ "me" 20000).outcome matches .deadlock _

-- What children print goes to the console if they inherit it. Every process has its own workers.
#guard let config := { config with workers := some 1 }
  let r := runSim (config := config) fun σ => (do
    let start (which : String) :=
      Process.spawn (m := IOSim σ) { cmd := "me", args := #["child", which] }
    let a ← start "tasks"
    let b ← start "tasks"
    discard a.wait; discard b.wait : IOSim σ Unit)
  r.stdout == ["main", "main", "late", "late"]

/-- What a child of a crashed process has printed, and whether a new process can be started. -/
def crash (power : Bool) : IOSim σ (Option String) := do
  let h : Host σ ← Host.new (.v4 (.ofParts 10 0 0 1))
  h.start do
    let c ← Process.spawn { cmd := "saver" }
    discard c.wait
  sleep 50
  if power then h.powerOff else h.kill
  sleep 100
  let found : Promise (IOSim σ) (Option String) ← Promise.new
  h.start do found.resolve (← if ← FS.pathExists "saved" then some <$> FS.readFile "saved" else pure none)
  wait found.result!

/-- Saves something after 100 ms. -/
def saver : Program := .ofMain fun σ _ => do
  sleep (m := IOSim σ) 100
  FS.writeFile "saved" "by the child"
  return 0

-- Children survive `kill -9` of their parent, but not a power failure.
#guard (runSim (config := { programs := [("saver", saver)] }) fun _ => crash false).value?
  == some (some "by the child")
#guard (runSim (config := { programs := [("saver", saver)] }) fun _ => crash true).value? == some none

/-! ## `IO` -/

def main : IO Bool := do
  let me := (← IO.appPath).toString
  let compare (name : String) (real : List String) : IO Bool := do
    let real := real.map (·.replace me "me")
    for (r, s) in real.zip simulated do
      if r != s then IO.println s!"  {name}:       {r}\n  in simulation: {s}"
    let same := ((real.zip simulated).filter fun (r, s) => r == s).length
    let ok := same == real.length && real.length == simulated.length
    IO.println s!"{if ok then "ok  " else "FAIL"} processes in {name}: {same} of {real.length} agree"
    return ok
  let a ← compare "IO" (← parent IO me)
  let b ← compare "Async IO" (← (parent (Async IO) me).block)
  return a && b

end ProcessTests
