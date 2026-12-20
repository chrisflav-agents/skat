import Std.Sync.Mutex
import Std.Internal.UV.Signal
import Skat.Http
import Skat.League.Run

/-!
# Playing against engines in the browser

`skat-league play` seats a person at a table with two engines on their own
machine. The engines are submissions run exactly as in the match leagues
(`seatAgent`: a fresh process for every seat of every deal, time limits, the
house agent's answer for every failed one) or built-in agents. The engine of
this repository referees: `playDeal` for full deals, `playSetup` for the games
of the play league.

The person's seat is one more player of protocol v1 (`linkAgent` over a
`Link`): its messages go to the page in the browser as Server-Sent Events and
the page's answers come back with `POST`. Unlike an engine, a person may answer
again after an invalid answer: the request stays pending until an answer passes
the same check `linkAgent` applies. A few extra fields help the page show the
choices without knowing the rules (see `docs/play.md`).

The page is plain HTML, CSS and JavaScript in `web/play`, read when the
session starts. The HTTP server (`Skat.Http`) listens on `127.0.0.1` only; every request needs
the random token of the run, a `Host` of this server and, if it has an
`Origin`, this server's origin. No request can start a program: the engines
are fixed when the session is created.
-/

namespace Skat.League.Play

open Lean (Json)
open Protocol AI Http

/-- The files of the page, read from `Config.webDir` when the session is created. -/
structure Page where
  html : String
  js : String
  css : String
deriving Inhabited

/-- An engine at the table. -/
inductive Engine where
  /-- An agent of this repository, made from a seed. -/
  | builtin (name : String) (make : Nat → IO Agent)
  /-- A submission whose handshake succeeded. -/
  | submission (name : String) (sub : Submission) (hello : Hello)

instance : Inhabited Engine := ⟨.builtin "house agent" houseAgent⟩

def Engine.name : Engine → String
  | .builtin n _ => n
  | .submission n _ _ => n

/-- Can the engine play in the mode (`full` or `play`)? The error says why not. -/
def Engine.check (e : Engine) (mode : String) : Except String Unit :=
  match e with
  | .builtin .. => .ok ()
  | .submission n _ h =>
    if mode == "play" && !h.has "play" then
      .error s!"{n} does not play cards (capabilities: {", ".intercalate h.capabilities.toList})"
    else if !h.has "play" && !h.has "bidding" then
      .error s!"{n} neither bids nor plays (capabilities: {", ".intercalate h.capabilities.toList})"
    else .ok ()

structure Config where
  /-- `full`: auction, skat and play; `play`: games set up as in the play league. -/
  mode : String := "full"
  /-- Game patterns of the `play` mode, in turn. -/
  games : Array String := #["suit"]
  /-- Deals of the session; 0: until the page quits. -/
  deals : Nat := 0
  seed : Nat := 1
  /-- Time for an answer of the person before the house agent answers; 0: no limit. -/
  humanTimeoutMs : Nat := 0
  port : UInt16 := 0
  /-- Time the server keeps serving after `bye`. -/
  lingerMs : Nat := 2000
  /-- Log the deals on stderr. -/
  verbose : Bool := true
  http : ServerConfig := {}
  /-- The directory of the page (`index.html`, `play.js`, `play.css`). -/
  webDir : System.FilePath := "web/play"
deriving Inhabited

/-- The request the referee waits for. -/
structure Pending where
  id : Nat
  check : Json → Bool
  answer : IO.Promise (Except String Json)

structure State where
  /-- Every message to the page; message `i` has the sequence number `i + 1`. -/
  msgs : Array String := #[]
  /-- The id of every message that is a request. -/
  requestIds : Array (Option Nat) := #[]
  /-- The first message of the current part of the session (handshake or table). -/
  segment : Nat := 0
  pending : Option Pending := none
  /-- `bye` was sent. -/
  over : Bool := false
  quit : Bool := false
  /-- Why the server stopped accepting connections, if it did. -/
  serverError : Option String := none
  /-- `Session.abort` was called: the rest of the deal is not shown. -/
  aborted : Bool := false

structure Session where
  cfg : Config
  engines : Array Engine
  server : Server
  token : String
  page : Page
  state : Std.Mutex State
  nextId : IO.Ref Nat
  /-- Names of the seats of the current table and the number of the deal. -/
  players : IO.Ref (Array String)
  dealNo : IO.Ref Nat
  /-- The person's hand at the start of the current table. -/
  startHand : IO.Ref CardSet

/--
Comparison in constant time: the bytes of every position up to the longer
length are compared (missing ones count as 0), and a difference in length or
in a byte only sets a bit of the accumulator, so the time depends on the
lengths only, not on where the strings differ.
-/
def sameToken (a b : String) : Bool := Id.run do
  let x := a.toUTF8
  let y := b.toUTF8
  let mut diff : UInt8 := if x.size == y.size then 0 else 1
  for i in [0:max x.size y.size] do
    diff := diff ||| (x[i]?.getD 0 ^^^ y[i]?.getD 0)
  return diff == 0

def hexOf (bytes : ByteArray) : String :=
  String.join (bytes.toList.map fun b =>
    let d := Nat.toDigits 16 b.toNat
    String.ofList (if d.length == 1 then '0' :: d else d))

namespace Session

def url (s : Session) : String := s!"http://127.0.0.1:{s.server.port}/?token={s.token}"

private def push (s : Session) (j : Json) (newSegment : Bool := false) : IO Unit :=
  s.state.atomically do
    let st ← get
    set { st with msgs := st.msgs.push j.compress, requestIds := st.requestIds.push none
                  segment := if newSegment then st.msgs.size else st.segment }

/-- A `notice` for the page. -/
def notice (s : Session) (text : String) : IO Unit := do
  if (← s.state.atomically get).aborted then return
  if s.cfg.verbose then IO.eprintln s!"  {text}"
  s.push (Json.mkObj [("type", "notice"), ("text", Json.str text)])

/-- Pass a notification on to the page, with the extra fields of `start` and `end`. -/
def notify (s : Session) (j : Json) : IO Unit := do
  match str? j "type" with
  | some "start" =>
    s.startHand.set ((cards? j "hand").getD ∅)
    let j := j.setObjVal! "players" (Lean.toJson (← s.players.get))
      |>.setObjVal! "deal" (Lean.toJson (← s.dealNo.get))
    s.push j (newSegment := true)
  | some "end" =>
    let points : Array Int := match (field? j "result").bind result? with
      | some r => r.tournamentPoints
      | none => #[0, 0, 0]
    s.push (j.setObjVal! "points" (Lean.toJson points))
  | _ => s.push j

/-- The extra fields of a request, so that the page needs no rules of its own. -/
def extras (s : Session) (hello : Option Hello) (ty : String) (j : Json) : IO (List (String × Json)) := do
  match ty with
  | "bid" =>
    let min := (nat? j "min").getD 18
    return [("values", Lean.toJson (bidValues.filter (· ≥ min)))]
  | "discard" =>
    let twelve := (cards? j "hand").getD ∅
    return [("skat", cardsJson (twelve.diff (← s.startHand.get)))]
  | "declare" =>
    let hand := (bool? j "hand_game").getD false
    let games := allGames.filter fun g => g.hand == hand && hello.all (·.supports g)
    return [("games", Lean.toJson (games.map gameName))]
  | _ => return []

/-- Clear the pending request `id`; whether it was still pending. -/
private def clearPending (s : Session) (id : Nat) : IO Bool :=
  s.state.atomically do
    let st ← get
    match st.pending with
    | some p => if p.id == id then set { st with pending := none }; return true else return false
    | none => return false

/--
Send a request to the page and wait for an answer that passes `check` (a timeout,
if set and `timed`, or the end of the session give an error).
-/
def request (s : Session) (hello : Option Hello) (ty : String) (fields : List (String × Json))
    (check : Json → Bool) (timed : Bool := true) : IO (Except String Json) := do
  let id ← if ty == "hello" then pure 0 else s.nextId.modifyGet fun n => (n, n + 1)
  let base := Json.mkObj ([("type", Json.str ty), ("id", Lean.toJson id)] ++ fields)
  let msg := Json.mkObj ([("type", Json.str ty), ("id", Lean.toJson id)] ++ fields ++
    (← s.extras hello ty base))
  let answer ← IO.Promise.new
  let quit ← s.state.atomically do
    let st ← get
    if st.quit then return true
    set { st with pending := some { id, check, answer }, msgs := st.msgs.push msg.compress
                  requestIds := st.requestIds.push (some id)
                  segment := if ty == "hello" then st.msgs.size else st.segment }
    return false
  if quit then return .error "the session ends"
  let ms := if timed then s.cfg.humanTimeoutMs else 0
  if ms == 0 then
    return (← IO.wait answer.result?).getD (.error "no answer")
  let timer ← Std.Internal.UV.Timer.mk ms.toUInt64 false
  let fired ← timer.next
  let res ← IO.waitAny [answer.result?.map (sync := true) fun r => r,
    fired.result?.map (sync := true) fun _ => none]
  timer.stop
  match res with
  | some r => return r
  | none =>
    if ← s.clearPending id then
      s.notice s!"no answer within {ms / 1000} s: the house agent answered for you"
      return .error "timeout"
    -- answered just now
    return (← IO.wait answer.result?).getD (.error "no answer")

/-- The person's seat as a `Link`. -/
def link (s : Session) (hello : Hello) : Link :=
  { request := fun ty fields check => s.request (some hello) ty fields check
    notify := s.notify }

/-- An answer of the page: status and body of the response. -/
def answer (s : Session) (body : ByteArray) : IO (Nat × Json) := do
  let err (status : Nat) (msg : String) : IO (Nat × Json) :=
    return (status, Json.mkObj [("error", Json.str msg)])
  let some text := String.fromUTF8? body | err 400 "the body is not UTF-8"
  let .ok j := Json.parse text | err 400 "the body is not JSON"
  let some id := nat? j "id" | err 400 "the answer has no id"
  let res ← s.state.atomically do
    let st ← get
    match st.pending with
    | some p =>
      if p.id != id then return Except.error (409, s!"no request {id} is pending")
      -- an error answer gives the decision to the house agent
      if str? j "error" |>.isSome then
        set { st with pending := none }
        return .ok (p, Except.error s!"error: {(str? j "error").get!}")
      if !p.check j then return .error (400, "invalid answer")
      set { st with pending := none }
      return .ok (p, .ok j)
    | none => return .error (409, s!"no request {id} is pending")
  match res with
  | .error (status, msg) => err status msg
  | .ok (p, a) =>
    p.answer.resolve a
    return (204, .null)

/-- End the session after the current deal; a pending request goes to the house agent. -/
def quit (s : Session) : IO Unit := do
  let p ← s.state.atomically do
    let st ← get
    set { st with quit := true, pending := none }
    return st.pending
  if let some p := p then p.answer.resolve (.error "the session ends")

/-- Headers of every response. -/
def securityHeaders : Array (String × String) :=
  #[("Cache-Control", "no-store"), ("Referrer-Policy", "no-referrer"),
    ("X-Content-Type-Options", "nosniff"), ("X-Frame-Options", "DENY"),
    ("Cross-Origin-Resource-Policy", "same-origin"),
    ("Content-Security-Policy", "default-src 'none'; script-src 'self'; style-src 'self'; " ++
      "connect-src 'self'; img-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'")]

private def send (c : Socket) (status : Nat) (contentType : String) (body : String) : IO Unit := do
  let _ ← respond c status (securityHeaders.push ("Content-Type", contentType)) body.toUTF8

private def sendJson (c : Socket) (status : Nat) (j : Json) : IO Unit :=
  if status == 204 then do let _ ← respond c 204 securityHeaders .empty
  else send c status "application/json" j.compress

/-- Why a request is refused (status and reason), if it is. -/
def refusal (s : Session) (r : Request) : Option (Nat × String) := Id.run do
  let port := s.server.port
  let hosts := #[s!"127.0.0.1:{port}", s!"localhost:{port}"]
  match r.header? "host" with
  | some h => if !hosts.contains h then return some (421, "wrong Host")
  | none => return some (421, "no Host")
  if let some o := r.header? "origin" then
    if !hosts.any (s!"http://{·}" == o) then return some (403, "cross-origin request")
  if let some site := r.header? "sec-fetch-site" then
    if site == "cross-site" || site == "same-site" then return some (403, "cross-site request")
  let token := (r.param? "token").orElse fun _ => r.header? "x-skat-token"
  match token with
  | some t => if !sameToken t s.token then return some (403, "wrong token")
  | none => return some (403, "no token")
  return none

/-- The event stream of the page's messages. -/
partial def stream (s : Session) (r : Request) (c : Socket) : IO Unit := do
  let last := ((r.header? "last-event-id").orElse fun _ => r.param? "last").bind String.toNat?
  let start ← match last with
    | some n => pure n
    | none => do pure (← s.state.atomically get).segment
  let head := responseHead 200 (securityHeaders.push ("Content-Type", "text/event-stream")) none
  unless ← sendString c (head ++ "retry: 1000\n\n") do return
  let rec loop (next lastSent : Nat) : IO Unit := do
    if ← s.server.stopped.get then return
    let st ← s.state.atomically get
    let now ← IO.monoMsNow
    if next < st.msgs.size then
      -- requests that are no longer pending (answered, maybe in another tab, or by the
      -- house agent) are left out, so that a reloaded page does not ask them again
      let pendingId := st.pending.map (·.id)
      let text := String.join ((List.range (st.msgs.size - next)).filterMap fun i =>
        let k := next + i
        match st.requestIds[k]! with
        | some id => if some id == pendingId then some s!"id: {k + 1}\ndata: {st.msgs[k]!}\n\n" else none
        | none => some s!"id: {k + 1}\ndata: {st.msgs[k]!}\n\n")
      if text.isEmpty then loop st.msgs.size lastSent else
      unless ← sendString c text do return
      loop st.msgs.size now
    else
      if now - lastSent ≥ 15000 then
        unless ← sendString c ": ping\n\n" do return
        IO.sleep 50
        loop next now
      else
        IO.sleep 50
        loop next lastSent
  loop start (← IO.monoMsNow)

/-- Answer one HTTP request. -/
def handle (s : Session) (r : Request) (c : Socket) : IO Unit := do
  if let some (status, why) := s.refusal r then
    if s.cfg.verbose then IO.eprintln s!"  refused {r.method} {r.path}: {why}"
    return ← sendJson c status (Json.mkObj [("error", Json.str why)])
  let isJson := (r.header? "content-type").any fun t =>
    (t.splitOn ";")[0]!.trimAscii.toString.toLower == "application/json"
  match r.method, r.path with
  | "GET", "/" => send c 200 "text/html; charset=utf-8" (s.page.html.replace "{{TOKEN}}" s.token)
  | "GET", "/play.js" => send c 200 "text/javascript; charset=utf-8" s.page.js
  | "GET", "/play.css" => send c 200 "text/css; charset=utf-8" s.page.css
  | "GET", "/events" => s.stream r c
  | "POST", "/answer" =>
    if !isJson then return ← sendJson c 415 (Json.mkObj [("error", "Content-Type must be application/json")])
    let (status, j) ← s.answer r.body
    sendJson c status j
  | "POST", "/quit" =>
    if !isJson then return ← sendJson c 415 (Json.mkObj [("error", "Content-Type must be application/json")])
    s.quit
    sendJson c 204 .null
  | _, p =>
    if #["/", "/play.js", "/play.css", "/events", "/answer", "/quit"].contains p then
      sendJson c 405 (Json.mkObj [("error", "method not allowed")])
    else sendJson c 404 (Json.mkObj [("error", "not found")])

end Session

/-- Listen on `127.0.0.1` and serve the page; the session starts with `run`. -/
def create (cfg : Config) (engines : Array Engine) : IO Session := do
  if engines.size != 2 then throw (IO.userError "a table needs two engines")
  for e in engines do IO.ofExcept (e.check cfg.mode)
  if cfg.mode != "full" && cfg.mode != "play" then throw (IO.userError s!"unknown mode {cfg.mode}")
  for g in cfg.games do
    if (patternOf? g).isNone then throw (IO.userError s!"unknown game pattern {g}")
  let read (f : String) : IO String := do
    try IO.FS.readFile (cfg.webDir / f)
    catch e => throw (IO.userError s!"the page: {e} (run skat-league in the root of the repository)")
  let page := { html := ← read "index.html", js := ← read "play.js", css := ← read "play.css" }
  let server ← Server.listen cfg.port
  let s : Session :=
    { cfg, engines, server, page, token := hexOf (← IO.getRandomBytes 32)
      state := ← Std.Mutex.new {}, nextId := ← IO.mkRef 1, players := ← IO.mkRef #[]
      dealNo := ← IO.mkRef 0, startHand := ← IO.mkRef ∅ }
  let _ ← IO.asTask (prio := .dedicated) do
    if let some e ← server.serve cfg.http s.handle then
      -- the page cannot reach the referee any more: end the session
      s.state.atomically (modify fun st => { st with serverError := some (toString e) })
      s.quit
  return s

/--
Stop at once: end the session, kill every engine process (with everything it
started, and its container) and stop the server. For an interrupted referee.
-/
def Session.abort (s : Session) : IO Unit := do
  s.state.atomically (modify fun st => { st with aborted := true })
  s.quit
  for e in s.engines do
    if let .submission _ sub _ := e then sub.abortAll
  s.server.stop

/--
What an interrupted referee must stop: the actions of `add` (killing engine
processes, the session), run by `abort`. An action added after `abort` runs at
once; `add` registers before it looks at `aborted` and `abort` sets it before
it looks at the actions, so every action runs (some maybe twice).
-/
structure Aborts where
  aborted : IO.Ref Bool
  actions : IO.Ref (Array (IO Unit))

def Aborts.new : IO Aborts := return { aborted := ← IO.mkRef false, actions := ← IO.mkRef #[] }

def Aborts.add (a : Aborts) (act : IO Unit) : IO Unit := do
  a.actions.modify (·.push act)
  if ← a.aborted.get then try act catch _ => pure ()

def Aborts.abort (a : Aborts) : IO Unit := do
  a.aborted.set true
  for act in ← a.actions.get do try act catch _ => pure ()

/--
On `SIGINT` (Ctrl-C) or `SIGTERM`, `abort` and exit with 128 plus the signal
number. The engines run in sessions of their own, so the terminal's `SIGINT`
reaches the referee only; without this, a hung engine would outlive it. Armed
before the first engine starts, so that an interrupt during a handshake or the
start of a container stops it too. Returns the action that removes the handlers
again (the program cannot exit while they wait).
-/
def Aborts.stopOnSignals (a : Aborts) : IO (IO Unit) := do
  let signals ← [2, 15].mapM fun (n : Int32) => Std.Internal.UV.Signal.mk n false
  let fired : List (Task (Option Nat)) ← signals.mapM fun sig => do
    return (← sig.next).result?.map (sync := true) (·.map Int.toNat)
  let done : IO.Promise Unit ← IO.Promise.new
  let waits := done.result?.map (sync := true) (fun _ => none) :: fired
  let _ ← IO.asTask (prio := .dedicated) do
    let some n ← IO.waitAny waits | return
    IO.eprintln "interrupted: stopping the engines"
    a.abort
    IO.Process.exit (128 + n).toUInt8
  return do
    for sig in signals do sig.stop
    done.resolve ()

/-- The result of a session. -/
structure Summary where
  deals : Nat := 0
  /-- Seeger-Fabian points of you and the two engines. -/
  points : Array Int := #[0, 0, 0]
  /-- Engine answers replaced by the house agent's. -/
  invalid : Nat := 0
  /-- Every deal played. -/
  records : Array DealRecord := #[]
deriving Inhabited

/-- Display names: `you` and the engines' names, made unique. -/
def names (engines : Array Engine) : Array String :=
  let raw := #["you"] ++ engines.map (·.name)
  raw.zipIdx.map fun (n, i) =>
    let before := ((raw.extract 0 i).filter (· == n)).size
    if before > 0 then s!"{n} ({before + 1})" else n

/--
Play the session: the handshake with the page, then deals until `cfg.deals` or
until the page quits, then `bye`; the server stops after `cfg.lingerMs`.
-/
def Session.run (s : Session) : IO Summary := do
  let cfg := s.cfg
  let hello ← do
    match ← s.request none "hello" [("protocol", Lean.toJson version)]
        (fun j => (parseHello j).toOption.isSome) (timed := false) with
    | .ok j => pure (parseHello j).toOption
    | .error _ => pure none
  let names := names s.engines
  let tally ← Tally.new
  let yours ← Tally.new
  let mut summary : Summary := {}
  if let some hello := hello then
    let mut rng := Rng.ofSeed cfg.seed
    let mut k := 0
    while cfg.deals == 0 || k < cfg.deals do
      if (← s.state.atomically get).quit then break
      let (deal, rng') := Deal.random rng
      rng := rng'
      -- your seat moves on by one every deal; player p sits in seat (k + p) % 3
      let playerAt (seat : Nat) : Nat := (seat + 3 - k % 3) % 3
      s.players.set ((Array.range 3).map fun seat => names[playerAt seat]!)
      s.dealNo.set (k + 1)
      let seed := cfg.seed * 1000003 + k
      let bidding (h : Hello) := cfg.mode == "full" && h.has "bidding"
      let agentAt (seat : Nat) : IO Agent := do
        let house ← houseAgent (seed * 3 + seat)
        match playerAt seat with
        | 0 =>
          let table ← randomId
          linkAgent (s.link hello) hello yours table seed house (bidding hello) (hello.has "play")
        | p =>
          match s.engines[p - 1]! with
          | .builtin _ make => make (seed * 3 + seat)
          | .submission n sub h =>
            seatAgent sub h tally (seed * 3 + seat) house (bidding h) (h.has "play")
              (onInvalid := fun ty why => s.notice s!"{n}: {ty}: {why}; the house agent answered")
      let agents : Vector Agent 3 := #v[← agentAt 0, ← agentAt 1, ← agentAt 2]
      let record ← if cfg.mode == "full" then playDeal agents deal else do
        let g := cfg.games[k % cfg.games.size]!
        let mut p := (patternOf? g).get!
        -- a game every player supports, if there is one
        for h in #[hello] ++ s.engines.filterMap (fun | .submission _ _ h => some h | _ => none) do
          if let some q := restrict h p then p := q
        playSetup agents (setupFor p deal)
      for e in s.engines do
        if let .submission _ sub _ := e then sub.closeAll
      let pts := record.tournamentPoints
      summary := { summary with
        deals := summary.deals + 1, records := summary.records.push record
        points := (Array.range 3).map fun p =>
          summary.points[p]! + ((List.range 3).find? (playerAt · == p)).elim 0 (pts[·]!) }
      if cfg.verbose then
        let what := match record.result with
          | some r => r.describe
          | none => "passed in"
        IO.eprintln s!"deal {k + 1} ({", ".intercalate ((Array.range 3).map fun seat =>
          s!"{seat}: {names[playerAt seat]!}").toList}): {what}"
      k := k + 1
  s.push (Json.mkObj [("type", "bye")])
  s.state.atomically (modify fun st => { st with over := true })
  IO.sleep cfg.lingerMs.toUInt32
  s.server.stop
  if let some e := (← s.state.atomically get).serverError then
    throw (IO.userError s!"the server stopped accepting connections: {e}")
  return { summary with invalid := (← tally.invalid.get).size }

end Skat.League.Play
