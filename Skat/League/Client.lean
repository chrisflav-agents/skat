import Std.Sync.Mutex
import Std.Internal.UV.Timer
import Skat.Protocol
import Skat.League.Sandbox

/-!
# Talking to a submission

A `Client` runs a submission as a child process (`sh -c RUN` in its directory,
in its own session and process group) and exchanges protocol messages with it.
Requests are strictly sequential: the harness sends one request and waits for
the answer with the same `id`.

Every exchange (writing the request and reading the answer) runs in a task of
its own, so a program that neither reads nor writes, or keeps its stdout open
after being killed, cannot block the harness: the harness stops waiting at the
deadline, whatever the task is doing. Answer lines are read byte by byte up to
`maxLineBytes`. A program that misses a deadline, sends a longer line, an answer
that is not JSON or one with the wrong `id` is stopped, so that the next
request starts it again (with a new handshake) in a known state, up to
`maxRestarts` times.

Stopping a program sends `SIGTERM` to its process group, waits a short grace
period and then sends `SIGKILL` to the group and to every process that
descends from it or carries its marker in the environment (which catches
descendants that left the group with `setsid`), and reaps it.

Every answer is timed (wall clock from writing the request to reading the
answer), and the peak resident memory (`VmHWM` on Linux) of the process and
its children is sampled before the process stops. The counters of all
processes of one submission are kept together in `Stats`.

A `Command` with a `container` runs the program in a container instead
(`Skat.League.Sandbox`): the child process is `docker run -i`, stopping it is
`docker kill` of the container, the peak memory is the container's, and a
container that was killed for running out of memory is noted (`Stats.oomKills`)
and in the reason of the failure.
-/

namespace Skat.League

open Lean (Json)
open Protocol

/-- The handshake answer of a submission. -/
structure Hello where
  protocol : Nat
  name : String
  author : String := ""
  capabilities : Array String
  games : Array String
  patterns : Array Pattern
deriving Inhabited

def Hello.has (h : Hello) (cap : String) : Bool := h.capabilities.contains cap

def Hello.supports (h : Hello) (c : Contract) : Bool := Protocol.supports h.patterns c

/-- Validate a `hello` answer; the error says what is wrong. -/
def parseHello (j : Json) : Except String Hello := do
  let some protocol := nat? j "protocol" | throw "hello: missing protocol version"
  if protocol != version then throw s!"hello: protocol {protocol}, the harness speaks {version}"
  let some name := str? j "name" | throw "hello: missing name"
  if name.isEmpty then throw "hello: empty name"
  let strings (k : String) : Except String (Array String) := do
    match field? j k with
    | some (.arr xs) => xs.mapM fun x => match x with
      | .str s => pure s
      | _ => throw s!"hello: {k} must be a list of strings"
    | _ => throw s!"hello: missing {k}"
  let capabilities ← strings "capabilities"
  for c in capabilities do
    if !#["solve", "bidding", "play"].contains c then throw s!"hello: unknown capability {c}"
  if capabilities.isEmpty then throw "hello: no capabilities"
  let games ← strings "games"
  let patterns ← games.mapM fun g => match patternOf? g with
    | some p => pure p
    | none => throw s!"hello: unknown game pattern {g}"
  if games.isEmpty then throw "hello: no game types"
  return { protocol, name, author := (str? j "author").getD "", capabilities, games, patterns }

/-- How a submission is started. -/
structure Command where
  /-- Shell command line. -/
  run : String
  /-- Working directory. -/
  dir : System.FilePath
  /-- Run in a container of this image instead of a local process. -/
  container : Option Container := none
deriving Inhabited

structure Limits where
  /-- Time for the handshake, including the start of the process. -/
  helloMs : Nat := 30000
  /-- Time for any other answer. -/
  requestMs : Nat := 10000
  maxRestarts : Nat := 5
  /-- Longest accepted answer line. -/
  maxLineBytes : Nat := 1024 * 1024
  /-- Time between `SIGTERM` and `SIGKILL` when a program is stopped. -/
  graceMs : Nat := 200
  /-- Pass the submission's stderr through (else discard it). -/
  stderr : Bool := true
deriving Inhabited

private structure Proc where
  stdin : IO.FS.Handle
  stdout : IO.FS.Handle
  pid : UInt32
  /-- Value of `markerVar` in the environment of the process. -/
  marker : String
  /-- Signal the process group: `SIGKILL` if the argument is `true`, else `SIGTERM`. -/
  signal : Bool → IO Unit
  tryWait : IO (Option UInt32)
  wait : IO UInt32
  /-- Peak resident memory (kB) so far. -/
  peakKb : IO Nat
  /-- Clean up after the process ended; whether it was killed for running out of memory. -/
  cleanup : IO Bool

/-- Peak resident memory (kB) of a process and its direct children, if known. -/
def peakMemoryKb (pid : UInt32) : IO Nat := do
  let hwm (p : String) : IO Nat := do
    try
      let s ← IO.FS.readFile s!"/proc/{p}/status"
      for line in s.splitOn "\n" do
        if line.startsWith "VmHWM:" then
          let n := ((line.drop 6).trimAscii.toString.splitOn " ")[0]!
          return n.toNat?.getD 0
      return 0
    catch _ => return 0
  let mut best ← hwm (toString pid)
  try
    for t in ← System.FilePath.readDir s!"/proc/{pid}/task" do
      let kids ← IO.FS.readFile (t.path / "children")
      for k in kids.splitOn " " do
        if !k.trimAscii.isEmpty then best := max best (← hwm k.trimAscii.toString)
  catch _ => pure ()
  return best

/-- The descendants of a process (children, grandchildren, ...), as far as `/proc` shows them. -/
partial def descendants (pid : UInt32) : IO (Array UInt32) := do
  let mut out := #[]
  try
    for t in ← System.FilePath.readDir s!"/proc/{pid}/task" do
      let kids ← IO.FS.readFile (t.path / "children")
      for k in kids.splitOn " " do
        if let some n := k.trimAscii.toString.toNat? then
          out := out.push n.toUInt32
          out := out ++ (← descendants n.toUInt32)
  catch _ => pure ()
  return out

/-- Environment variable that marks a submission's process and everything it starts. -/
def markerVar : String := "SKAT_LEAGUE_PROCESS"

/-- Does a `/proc/PID/environ` dump contain the entry `entry`? -/
def hasEnvEntry (env entry : ByteArray) : Bool := Id.run do
  let mut start := 0
  for i in [0:env.size + 1] do
    if i == env.size || env[i]! == 0 then
      if (env.extract start i).data == entry.data then return true
      start := i + 1
  return false

/-- The processes (of this user) whose environment holds `markerVar=marker`. -/
def markedProcesses (marker : String) : IO (Array UInt32) := do
  let entry := s!"{markerVar}={marker}".toUTF8
  let mut out := #[]
  for e in ← (try System.FilePath.readDir "/proc" catch _ => pure #[]) do
    let some n := e.fileName.toNat? | continue
    let env ← try IO.FS.readBinFile (e.path / "environ") catch _ => pure .empty
    if hasEnvEntry env entry then out := out.push n.toUInt32
  return out

/-- Send `SIGKILL` to some processes; errors (e.g. processes that are gone) are ignored. -/
def killProcesses (pids : Array UInt32) : IO Unit := do
  if pids.isEmpty then return
  try
    let args := #["-c", "kill -KILL \"$@\" 2>/dev/null", "sh"] ++ pids.map toString
    let _ ← IO.Process.output { cmd := "sh", args }
  catch _ => pure ()

/-- A random identifier of 16 hex digits. -/
def randomId : IO String := do
  let bytes ← IO.getRandomBytes 8
  return String.join (bytes.toList.map fun b =>
    let d := Nat.toDigits 16 b.toNat
    String.ofList (if d.length == 1 then '0' :: d else d))

open Std.Internal.UV in
/--
Run `act` in a task of its own and wait for it at most `ms` milliseconds; `none`
if it did not finish in time. The task is left running then; the caller stops
the process it waits for.
-/
def bounded {α : Type} (ms : Nat) (act : IO α) : IO (Option (Except IO.Error α)) := do
  let task ← IO.asTask (prio := .dedicated) act
  let timer ← Timer.mk ms.toUInt64 false
  let fired ← timer.next
  let res ← IO.waitAny [task.map (sync := true) some, fired.result?.map (sync := true) fun _ => none]
  timer.stop
  return res

/--
Read one line of at most `cap` bytes (without the line end). Bytes are read one
at a time: reading more could wait for bytes the program never sends.
-/
def readLineCapped (h : IO.FS.Handle) (cap : Nat) : IO (Except String String) := do
  let mut acc := ByteArray.empty
  repeat
    let b ← h.read 1
    if b.isEmpty then return .error "the submission exited"
    let x := b[0]!
    if x == 10 then
      return match String.fromUTF8? acc with
        | some s => .ok s
        | none => .error "the answer is not UTF-8"
    if acc.size ≥ cap then return .error s!"the answer is longer than {cap} bytes"
    acc := acc.push x
  return .error "the submission exited"

/-- Counters of all the processes of one submission. -/
structure Stats where
  /-- Time of every answer: request type and nanoseconds. -/
  times : IO.Ref (Array (String × Nat))
  /-- Every failed request: type and reason. -/
  failures : IO.Ref (Array (String × String))
  peakKb : IO.Ref Nat
  /-- Processes killed for running out of memory. -/
  oomKills : IO.Ref Nat
  transcript : Option IO.FS.Handle
  transcriptLock : Std.Mutex Unit

def Stats.new (transcript : Option System.FilePath := none) : IO Stats := do
  return { times := ← IO.mkRef #[], failures := ← IO.mkRef #[], peakKb := ← IO.mkRef 0
           oomKills := ← IO.mkRef 0
           transcript := ← transcript.mapM fun f => IO.FS.Handle.mk f .write
           transcriptLock := ← Std.Mutex.new () }

structure Client where
  /-- Names the process in transcripts. -/
  label : String
  cmd : Command
  limits : Limits
  stats : Stats
  proc : IO.Ref (Option Proc)
  hello : IO.Ref (Option Hello)
  nextId : IO.Ref Nat
  restarts : IO.Ref Nat
  /-- Set when the submission failed for good; requests fail at once. -/
  broken : IO.Ref (Option String)
  lock : Std.Mutex Unit
  closed : IO.Ref Bool
  /-- Every process started and not yet reaped, for `abort` (`proc` is only the current one). -/
  live : IO.Ref (Array Proc)

namespace Client

def times (c : Client) : IO.Ref (Array (String × Nat)) := c.stats.times
def failures (c : Client) : IO.Ref (Array (String × String)) := c.stats.failures
def peakKb (c : Client) : IO.Ref Nat := c.stats.peakKb

private def log (c : Client) (dir : String) (req : String) (line : String) : IO Unit := do
  if let some h := c.stats.transcript then
    let msg := match Json.parse line with
      | .ok j => j
      | .error _ => Json.str line
    let entry := Json.mkObj [("process", Json.str c.label), ("dir", Json.str dir),
      ("request", Json.str req), ("message", msg)]
    c.stats.transcriptLock.atomically do
      h.putStrLn entry.compress
      h.flush

/--
Stop a process for good: `SIGTERM` to its group, a short grace period, then
`SIGKILL` to the group, to its descendants and to every process with its
marker, and reap it. Returns whether it was killed for running out of memory.
-/
private def terminate (c : Client) (p : Proc) : IO Bool := do
  let kb ← p.peakKb
  c.peakKb.modify (max · kb)
  let kids ← descendants p.pid
  if (← p.tryWait).isNone then
    try p.signal false catch _ => pure ()
    let _ ← bounded c.limits.graceMs p.wait
  try p.signal true catch _ => pure ()
  killProcesses (kids ++ (← markedProcesses p.marker))
  let _ ← try p.wait catch _ => pure 0
  let oom ← try p.cleanup catch _ => pure false
  c.live.modify (·.filter (·.marker != p.marker))
  if oom then c.stats.oomKills.modify (· + 1)
  return oom

/-- `SIGKILL` to the group of a process, its descendants and every process with its marker. -/
private def kill (p : Proc) : IO Unit := do
  let kids ← descendants p.pid
  try p.signal true catch _ => pure ()
  killProcesses (kids ++ (← markedProcesses p.marker))
  let _ ← try p.cleanup catch _ => pure false

/-- Stop the running process, if any; whether it had been killed for running out of memory. -/
private def stop (c : Client) : IO Bool := do
  let some p ← c.proc.get | return false
  c.proc.set none
  c.terminate p

/-- A failure, with the reason for an out-of-memory kill. -/
private def stopWith (c : Client) (e : String) : IO (Except String Json) := do
  if ← c.stop then
    let mb := (c.cmd.container.map (·.config.memoryMb)).getD 0
    return .error s!"{e} (killed: out of memory, limit {mb} MiB)"
  return .error e

/-- Start the program in a container: `docker run -i`, stopped with `docker kill`. -/
private def spawnContainer (c : Client) (ct : Container) (marker : String) : IO Proc := do
  let name := s!"skat-league-{marker}"
  let tmp := (← IO.getEnv "TMPDIR").getD "/tmp"
  let cidfile : System.FilePath := tmp / s!"{name}.cid"
  let cfg := ct.config
  let child ← IO.Process.spawn
    { cmd := cfg.runtime, args := runArgs ct name cidfile.toString marker c.cmd.run, setsid := true
      stdin := .piped, stdout := .piped, stderr := if c.limits.stderr then .inherit else .null }
  let (stdin, child) ← child.takeStdin
  let signal (force : Bool) : IO Unit := do
    let _ ← runtimeOutput cfg #["kill", "--signal", if force then "KILL" else "TERM", name]
    if force then try child.kill (force := true) catch _ => pure ()
  let cleanup : IO Bool := do
    let oom ← runtimeOutput cfg #["inspect", "--format", "{{.State.OOMKilled}}", name]
    let _ ← runtimeOutput cfg #["rm", "-f", "-v", name]
    try IO.FS.removeFile cidfile catch _ => pure ()
    return oom.any (·.trimAscii.toString == "true")
  return { stdin, stdout := child.stdout, pid := child.pid, marker, signal
           tryWait := child.tryWait, wait := child.wait, peakKb := containerPeakKb cidfile, cleanup }

private def spawnProc (c : Client) : IO Proc := do
  let marker ← randomId
  if let some ct := c.cmd.container then return ← c.spawnContainer ct marker
  let child ← IO.Process.spawn
    { cmd := "sh", args := #["-c", c.cmd.run], cwd := c.cmd.dir, setsid := true
      env := #[(markerVar, some marker)]
      stdin := .piped, stdout := .piped, stderr := if c.limits.stderr then .inherit else .null }
  let (stdin, child) ← child.takeStdin
  return { stdin, stdout := child.stdout, pid := child.pid, marker
           signal := fun force => child.kill force, tryWait := child.tryWait, wait := child.wait
           peakKb := peakMemoryKb child.pid, cleanup := pure false }

/--
Start the program and add it to `live`. A client that was aborted meanwhile
kills it at once (`abort` sets `closed` before it looks at `live`, so one of the
two sees the other).
-/
private def spawn (c : Client) : IO Proc := do
  let p ← c.spawnProc
  c.live.modify (·.push p)
  if ← c.closed.get then kill p
  return p

/--
Write a line and read the answer line, giving up after `ms` milliseconds (the
deadline covers the write too: a program that does not read blocks it).
-/
private def exchange (c : Client) (p : Proc) (req line : String) (ms : Nat) :
    IO (Except String (String × Nat)) := do
  c.log "to" req line
  let cap := c.limits.maxLineBytes
  let start ← IO.monoNanosNow
  let res ← bounded ms do
    try
      p.stdin.putStrLn line
      p.stdin.flush
    catch _ => return .error "the submission is not running"
    readLineCapped p.stdout cap
  let elapsed := (← IO.monoNanosNow) - start
  match res with
  | none => return .error s!"no answer within {ms} ms"
  | some (.error e) => return .error s!"cannot read the answer: {e}"
  | some (.ok (.error e)) => return .error e
  | some (.ok (.ok answer)) =>
    c.log "from" req answer.trimAscii.toString
    return .ok (answer, elapsed)

private def handshake (c : Client) (p : Proc) : IO (Except String Hello) := do
  let line := (Json.mkObj [("type", "hello"), ("id", Lean.toJson (0 : Nat)),
    ("protocol", Lean.toJson version)]).compress
  match ← c.exchange p "hello" line c.limits.helloMs with
  | .error e => return .error s!"hello: {e}"
  | .ok (answer, _) =>
    match Json.parse answer with
    | .error _ => return .error "hello: the answer is not JSON"
    | .ok j => return parseHello j

/-- The running process, started (with a handshake) if needed. -/
private def ensure (c : Client) : IO (Except String Proc) := do
  if let some e ← c.broken.get then return .error e
  if ← c.closed.get then return .error "the submission was closed"
  if let some p ← c.proc.get then return .ok p
  if (← c.hello.get).isSome then
    let n ← c.restarts.get
    if n ≥ c.limits.maxRestarts then
      c.broken.set (some s!"gave up after {n} restarts")
      return .error s!"gave up after {n} restarts"
    c.restarts.set (n + 1)
  let p ← try c.spawn catch e =>
    c.broken.set (some s!"cannot start: {e}")
    return .error s!"cannot start: {e}"
  c.proc.set (some p)
  match ← c.handshake p with
  | .error e =>
    let e := match ← c.stopWith e with
      | .error e => e
      | .ok _ => e
    if (← c.hello.get).isNone then c.broken.set (some e)
    return .error e
  | .ok h =>
    if (← c.hello.get).isNone then c.hello.set (some h)
    return .ok p

/-- A client of a submission that is not started yet; `stats` collects its counters. -/
def new (label : String) (cmd : Command) (limits : Limits) (stats : Stats) : IO Client :=
  return { label, cmd, limits, stats, proc := ← IO.mkRef none, hello := ← IO.mkRef none
           nextId := ← IO.mkRef 1, restarts := ← IO.mkRef 0, broken := ← IO.mkRef none
           lock := ← Std.Mutex.new (), closed := ← IO.mkRef false, live := ← IO.mkRef #[] }

/-- Start the process of a new client and perform the handshake. -/
def connect (c : Client) : IO (Except String Hello) := do
  match ← c.lock.atomically c.ensure with
  | .ok _ => return .ok (← c.hello.get).get!
  | .error e => return .error e

/-- Start a submission and perform the handshake; `stats` collects its counters. -/
def start (label : String) (cmd : Command) (limits : Limits) (stats : Stats) :
    IO (Client × Except String Hello) := do
  let c ← new label cmd limits stats
  return (c, ← c.connect)

/-- Send a notification (no answer expected); a program that does not take it is stopped. -/
def notify (c : Client) (j : Json) : IO Unit := c.lock.atomically do
  let some p ← c.proc.get | return
  let line := j.compress
  c.log "to" ((str? j "type").getD "") line
  let res ← bounded c.limits.requestMs do
    p.stdin.putStrLn line
    p.stdin.flush
  unless res matches some (.ok ()) do
    let _ ← c.stop

/--
Send a request (`type` plus `fields`) and return the answer object. Timeouts, a
dead process, malformed answers and `error` answers are failures; they are
recorded and returned as errors. After a malformed answer (not JSON, wrong `id`)
the process is stopped: it is out of step with the harness, and the next request
starts it again.
-/
def request (c : Client) (ty : String) (fields : List (String × Json)) : IO (Except String Json) :=
  c.lock.atomically do
    let res ← do
      match ← c.ensure with
      | .error e => pure (.error e)
      | .ok p =>
        let id ← c.nextId.modifyGet fun n => (n, n + 1)
        let line := (Json.mkObj ([("type", Json.str ty), ("id", Lean.toJson id)] ++ fields)).compress
        match ← c.exchange p ty line c.limits.requestMs with
        | .error e => c.stopWith e
        | .ok (answer, ns) =>
          c.times.modify (·.push (ty, ns))
          match Json.parse answer with
          | .error _ => c.stopWith "the answer is not JSON"
          | .ok j =>
            if nat? j "id" != some id then c.stopWith s!"the answer has not id {id}"
            else if let some e := str? j "error" then pure (.error s!"error: {e}")
            else pure (.ok j)
    if let .error e := res then c.failures.modify (·.push (ty, e))
    return res

/--
Say goodbye and stop the process (and everything it started); returns whether
it exited by itself within two seconds. Closing twice does nothing.
-/
def close (c : Client) : IO Bool := c.lock.atomically do
  if ← c.closed.get then return true
  c.closed.set true
  let some p ← c.proc.get | return true
  c.proc.set none
  let kb ← p.peakKb
  c.peakKb.modify (max · kb)
  c.log "to" "bye" "{\"type\":\"bye\"}"
  let start ← IO.monoMsNow
  let _ ← bounded 2000 do
    p.stdin.putStrLn "{\"type\":\"bye\"}"
    p.stdin.flush
  let left := 2000 - min 2000 ((← IO.monoMsNow) - start)
  let exited := (← bounded left p.wait) matches some (.ok _)
  let _ ← c.terminate p
  return exited

/--
Kill every process of the client that is not reaped yet at once, without the
lock (a request may hold it while it waits for a hung program, `close` while it
waits for the program to exit): `SIGKILL` to its group, its descendants and
every process with its marker, and the container removed. This covers a
process that is being started, in its handshake or being closed; one that is
started afterwards is killed by `spawn`. For a referee that is interrupted; the
client is closed afterwards.
-/
def abort (c : Client) : IO Unit := do
  c.closed.set true
  for p in ← c.live.get do kill p

end Client

end Skat.League
