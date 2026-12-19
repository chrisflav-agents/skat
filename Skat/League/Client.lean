import Std.Sync.Mutex
import Skat.Protocol

/-!
# Talking to a submission

A `Client` runs a submission as a child process (`sh -c RUN` in its directory,
in its own process group) and exchanges protocol messages with it. Requests are
strictly sequential: the harness sends one request and waits for the answer
with the same `id`. A watchdog thread kills the process group when an answer
takes longer than the timeout; a dead or killed submission is started again
(with a new handshake) for the next request, up to `maxRestarts` times.

Every answer is timed (wall clock from writing the request to reading the
answer), and the peak resident memory (`VmHWM` on Linux) of the process and
its children is sampled before the process stops.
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
deriving Inhabited

structure Limits where
  /-- Time for the handshake, including the start of the process. -/
  helloMs : Nat := 30000
  /-- Time for any other answer. -/
  requestMs : Nat := 10000
  maxRestarts : Nat := 5
  /-- Pass the submission's stderr through (else discard it). -/
  stderr : Bool := true
deriving Inhabited

private structure Proc where
  stdin : IO.FS.Handle
  stdout : IO.FS.Handle
  pid : UInt32
  kill : IO Unit
  wait : IO UInt32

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

structure Client where
  label : String
  cmd : Command
  limits : Limits
  proc : IO.Ref (Option Proc)
  hello : IO.Ref (Option Hello)
  nextId : IO.Ref Nat
  /-- Deadline (monotonic ns) of the pending request, 0 if none. -/
  deadline : IO.Ref Nat
  timedOut : IO.Ref Bool
  restarts : IO.Ref Nat
  /-- Set when the submission failed for good; requests fail at once. -/
  broken : IO.Ref (Option String)
  /-- Time of every answer: request type and nanoseconds. -/
  times : IO.Ref (Array (String × Nat))
  /-- Every failed request: type and reason. -/
  failures : IO.Ref (Array (String × String))
  peakKb : IO.Ref Nat
  transcript : Option IO.FS.Handle
  lock : Std.Mutex Unit
  closed : IO.Ref Bool

namespace Client

private def log (c : Client) (dir : String) (req : String) (line : String) : IO Unit := do
  if let some h := c.transcript then
    let msg := match Json.parse line with
      | .ok j => j
      | .error _ => Json.str line
    h.putStrLn (Json.mkObj [("dir", Json.str dir), ("request", Json.str req), ("message", msg)]).compress
    h.flush

private def stop (c : Client) : IO Unit := do
  if let some p ← c.proc.get then
    c.peakKb.modify (max · 0)
    let kb ← peakMemoryKb p.pid
    c.peakKb.modify (max · kb)
    p.kill
    c.proc.set none

private def spawn (c : Client) : IO Proc := do
  let child ← IO.Process.spawn
    { cmd := "sh", args := #["-c", c.cmd.run], cwd := c.cmd.dir, setsid := true
      stdin := .piped, stdout := .piped, stderr := if c.limits.stderr then .inherit else .null }
  let (stdin, child) ← child.takeStdin
  return { stdin, stdout := child.stdout, pid := child.pid
           kill := child.kill, wait := child.wait }

/-- Write a line and read the answer line, killing the process after `ms`. -/
private def exchange (c : Client) (p : Proc) (req line : String) (ms : Nat) :
    IO (Except String (String × Nat)) := do
  c.log "to" req line
  try
    p.stdin.putStrLn line
    p.stdin.flush
  catch _ => return .error "the submission is not running"
  let start ← IO.monoNanosNow
  c.timedOut.set false
  c.deadline.set (start + ms * 1000000)
  let answer ← try p.stdout.getLine catch _ => pure ""
  c.deadline.set 0
  let elapsed := (← IO.monoNanosNow) - start
  if ← c.timedOut.get then return .error s!"no answer within {ms} ms"
  if answer.isEmpty then return .error "the submission exited"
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
    c.stop
    if (← c.hello.get).isNone then c.broken.set (some e)
    return .error e
  | .ok h =>
    if (← c.hello.get).isNone then c.hello.set (some h)
    return .ok p

private partial def watchdog (c : Client) : IO Unit := do
  while !(← c.closed.get) do
    IO.sleep 20
    let d ← c.deadline.get
    if d != 0 && (← IO.monoNanosNow) > d then
      c.timedOut.set true
      c.deadline.set 0
      if let some p ← c.proc.get then
        let kb ← peakMemoryKb p.pid
        c.peakKb.modify (max · kb)
        p.kill

/-- Start a submission and perform the handshake. -/
def start (label : String) (cmd : Command) (limits : Limits)
    (transcript : Option System.FilePath := none) : IO (Client × Except String Hello) := do
  let transcript ← transcript.mapM fun f => IO.FS.Handle.mk f .write
  let c : Client :=
    { label, cmd, limits, proc := ← IO.mkRef none, hello := ← IO.mkRef none
      nextId := ← IO.mkRef 1, deadline := ← IO.mkRef 0, timedOut := ← IO.mkRef false
      restarts := ← IO.mkRef 0, broken := ← IO.mkRef none, times := ← IO.mkRef #[]
      failures := ← IO.mkRef #[], peakKb := ← IO.mkRef 0, transcript
      lock := ← Std.Mutex.new (), closed := ← IO.mkRef false }
  let _ ← IO.asTask (prio := .dedicated) c.watchdog
  match ← c.ensure with
  | .ok _ => return (c, .ok (← c.hello.get).get!)
  | .error e => return (c, .error e)

/-- Send a notification (no answer expected). -/
def notify (c : Client) (j : Json) : IO Unit := c.lock.atomically do
  let some p ← c.proc.get | return
  let line := j.compress
  c.log "to" ((str? j "type").getD "") line
  try
    p.stdin.putStrLn line
    p.stdin.flush
  catch _ => c.stop

/--
Send a request (`type` plus `fields`) and return the answer object. Timeouts, a
dead process, malformed answers and `error` answers are failures; they are
recorded and returned as errors.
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
        | .error e =>
          c.stop
          pure (.error e)
        | .ok (answer, ns) =>
          c.times.modify (·.push (ty, ns))
          match Json.parse answer with
          | .error _ => pure (.error "the answer is not JSON")
          | .ok j =>
            if nat? j "id" != some id then pure (.error s!"the answer has not id {id}")
            else if let some e := str? j "error" then pure (.error s!"error: {e}")
            else pure (.ok j)
    if let .error e := res then c.failures.modify (·.push (ty, e))
    return res

/-- Say goodbye and stop the process; returns whether it exited by itself in time. -/
def close (c : Client) : IO Bool := c.lock.atomically do
  c.closed.set true
  let some p ← c.proc.get | return true
  let kb ← peakMemoryKb p.pid
  c.peakKb.modify (max · kb)
  c.log "to" "bye" "{\"type\":\"bye\"}"
  try
    p.stdin.putStrLn "{\"type\":\"bye\"}"
    p.stdin.flush
  catch _ => pure ()
  -- give it two seconds to exit
  let waiter ← IO.asTask (prio := .dedicated) p.wait
  let mut exited := false
  for _ in [0:100] do
    if ← IO.hasFinished waiter then
      exited := true
      break
    IO.sleep 20
  p.kill
  c.proc.set none
  if let some h := c.transcript then h.flush
  return exited

end Client

end Skat.League
