import Skat.Arena
import Skat.AI.House
import Skat.League.Remote
import Skat.League.Setup
import Skat.League.Manifest
import Skat.League.RuleEntry

/-!
# Leagues

* `open`: open-hand positions (`solve`); every answer is checked against
  `Skat.Solver`. Compared on correctness and speed.
* `play`: hidden-information card play (`play`) of games whose declarer and
  contract the harness sets up (`setupFor`), against house agents.
* `bidding`: the submission bids, takes the skat and declares (`bidding`); the
  house agent plays its cards.
* `full`: the submission bids and plays.

The match leagues are duplicate matches (`runArena`) of the submission
against the house agent: every deal is played six times, the submission in
each seat against two house agents and the house agent in each seat against
two copies of the submission. The score is the difference of Seeger-Fabian
points per seat-game.

In the match leagues every seat of every game is played by a fresh process
(`seatAgent`): two copies of the submission defending together must not see
each other's hands, and a process that saw a deal must not meet it again in
another seating. The open league has no hidden information, so one process
answers all its positions.
-/

namespace Skat.League

open Lean (Json)
open Protocol AI

structure Config where
  leagues : Array String := #["open", "play", "bidding", "full"]
  /-- Game patterns of the open and play league positions and games. -/
  games : Array String := #["suit", "grand", "null"]
  /-- Open-league positions per game pattern. -/
  positions : Nat := 9
  /-- Deals per game pattern in the play league, and in total in the bidding and full leagues. -/
  deals : Nat := 4
  seed : Nat := 1
  /-- Deals played at the same time in the match leagues. -/
  parallel : Nat := 1
  limits : Limits := {}
deriving Inhabited

/-! ## Statistics -/

def msOf (ns : Nat) : Float := ns.toFloat / 1000000.0

/-- The `q`-quantile (nearest rank) of a sorted array. -/
def quantile (xs : Array Nat) (q : Float) : Nat :=
  if xs.isEmpty then 0
  else
    let k := (q * xs.size.toFloat).ceil.toUInt64.toNat
    xs[(max 1 k) - 1]!

def round2 (x : Float) : Float := (x * 100.0).round / 100.0

def timingJson (ns : Array Nat) : Json :=
  let s := ns.qsort (· < ·)
  Json.mkObj [("count", Lean.toJson s.size),
    ("median_ms", Lean.toJson (round2 (msOf (quantile s 0.5)))),
    ("p95_ms", Lean.toJson (round2 (msOf (quantile s 0.95)))),
    ("max_ms", Lean.toJson (round2 (msOf (s.back?.getD 0))))]

/-! ## The open league -/

/-- A position with its exact value. -/
structure Graded where
  game : String
  request : SolveRequest
  value : Nat
deriving Inhabited

/-- Solve the positions, in parallel (each solve runs in a task of its own). -/
def gradePositions (ps : Array (String × SolveRequest)) : Array Graded :=
  let tasks := ps.map fun (g, r) =>
    Task.spawn fun _ => ({ game := g, request := r, value := solveValue r.position } : Graded)
  tasks.map Task.get

structure OpenTally where
  total : Nat := 0
  correct : Nat := 0
  wrong : Nat := 0
  failed : Nat := 0
  times : Array Nat := #[]
deriving Inhabited

def OpenTally.json (t : OpenTally) : Json :=
  Json.mkObj [("positions", Lean.toJson t.total), ("correct", Lean.toJson t.correct),
    ("wrong", Lean.toJson t.wrong), ("failed", Lean.toJson t.failed), ("time", timingJson t.times)]

private def bump (xs : Array (String × OpenTally)) (k : String) (f : OpenTally → OpenTally) :
    Array (String × OpenTally) :=
  match xs.findIdx? (·.1 == k) with
  | some i => xs.modify i fun (k, t) => (k, f t)
  | none => xs.push (k, f {})

/-- Is a `solve` answer right? Checks the value and, if given, that the card is optimal. -/
def checkSolve (g : Graded) (j : Json) : Except String Unit := do
  let some v := nat? j "value" | throw "no value"
  if v != g.value then throw s!"value {v}, expected {g.value}"
  if let some cj := field? j "card" then
    if cj != .null then
      let some c := (match cj with | .str s => cardOf? s | _ => none) | throw "bad card"
      let p := g.request.position
      if !p.legalMoves.contains c then throw s!"card {cardName c} is not legal"
      if solveValue (p.play c) != g.value then throw s!"card {cardName c} is not optimal"

def runOpen (c : Client) (hello : Hello) (positions : Array Graded) : IO Json := do
  let mut groups : Array (String × OpenTally) := #[]
  let mut all : OpenTally := {}
  let mut skipped := 0
  let mut mistakes : Array Json := #[]
  for g in positions do
    let p := g.request.position
    if !hello.supports p.contract then
      skipped := skipped + 1
      continue
    let before := (← c.times.get).size
    let res ← c.request "solve" (solveFields g.request)
    let times := (← c.times.get).extract before
    let time := times.foldl (fun acc (_, ns) => acc + ns) 0
    let outcome : Nat := match res with
      | .error _ => 2
      | .ok j => match checkSolve g j with
        | .ok () => 0
        | .error _ => 1
    if outcome != 0 && mistakes.size < 10 then
      let why := match res with
        | .error e => e
        | .ok j => match checkSolve g j with | .error e => e | .ok () => ""
      mistakes := mistakes.push (Json.mkObj ([("game", Json.str g.game), ("error", Json.str why)]
        ++ solveFields g.request))
    let upd (t : OpenTally) : OpenTally :=
      { t with total := t.total + 1, correct := t.correct + (if outcome == 0 then 1 else 0)
               wrong := t.wrong + (if outcome == 1 then 1 else 0)
               failed := t.failed + (if outcome == 2 then 1 else 0)
               times := if outcome == 2 then t.times else t.times.push time }
    all := upd all
    groups := bump groups (kindGroup p.contract.kind) upd
    if variantName p.contract.normalize != "" then groups := bump groups (gameName p.contract) upd
  return Json.mkObj [("summary", all.json), ("skipped", Lean.toJson skipped),
    ("by_game", Json.mkObj (groups.toList.map fun (k, t) => (k, t.json))),
    ("mistakes", Json.arr mistakes)]

/-! ## Match leagues -/

/-- Mean and standard error. -/
def meanErr (xs : Array Float) : Json :=
  Json.mkObj [("mean", Lean.toJson (round2 (ArenaReport.mean xs))),
    ("stderr", Lean.toJson (round2 (ArenaReport.stdError xs))), ("n", Lean.toJson xs.size)]

def perSeatGame (s : SideStats) : Float := (Float.ofInt s.points) / (max 1 s.seatGames).toFloat

def arenaJson (r : ArenaReport) : List (String × Json) :=
  [("deals", Lean.toJson r.diffs.size), ("games", Lean.toJson (6 * r.diffs.size)),
   ("passed", Lean.toJson r.passed),
   ("points_per_game", Lean.toJson (round2 (perSeatGame r.a))),
   ("house_points_per_game", Lean.toJson (round2 (perSeatGame r.b))),
   ("diff", meanErr r.diffs),
   ("declared", Lean.toJson r.a.declared), ("declared_won", Lean.toJson r.a.declaredWon),
   ("house_declared", Lean.toJson r.b.declared), ("house_declared_won", Lean.toJson r.b.declaredWon)]

/-- Games declared by side A, by game group: count, won, mean score. -/
def declaredByGame (r : ArenaReport) : Json := Id.run do
  let mut groups : Array (String × Nat × Nat × Int) := #[]
  for (rec_, seatsA) in r.games do
    let (some d, some res) := (rec_.declarer, rec_.result) | continue
    if !seatsA.contains d then continue
    let k := kindGroup res.contract.kind
    let won := if res.won then 1 else 0
    groups := match groups.findIdx? (·.1 == k) with
      | some i => groups.modify i fun (k, n, w, s) => (k, n + 1, w + won, s + res.score)
      | none => groups.push (k, 1, won, res.score)
  return Json.mkObj (groups.toList.map fun (k, n, w, s) =>
    (k, Json.mkObj [("declared", Lean.toJson n), ("won", Lean.toJson w),
      ("mean_score", Lean.toJson (round2 ((Float.ofInt s) / n.toFloat)))]))

/-- Pattern `p` restricted to the kinds whose variant the submission supports. -/
def restrict (hello : Hello) (p : Pattern) : Option Pattern :=
  let variant := p.variant.getD ""
  let kinds := p.kinds.filter fun k =>
    match (variantsOf k).find? (variantName · == variant) with
    | some c => hello.supports c
    | none => false
  if kinds.isEmpty then none else some { p with kinds }

/--
Run one match league; `league` is `play`, `bidding` or `full`. The agents of
the entrant come from `entrant` (given the counters of the league, whether it
bids and whether it plays the cards); `stats` has the times of its answers and
`closeAll` stops what is left of it after the match. The opponents come from
`house` (the house agent). The results as JSON, and the report of the arena
(all patterns of the play league together).
-/
def runMatchReport (entrant : Tally → Bool → Bool → AgentFactory) (stats : Stats) (closeAll : IO Unit)
    (hello : Hello) (cfg : Config) (league : String) (house : AgentFactory := houseAgent)
    (quiet : Bool := false) : IO (Json × ArenaReport) := do
  let tally ← Tally.new
  let bidding := league != "play"
  let play := league != "bidding"
  let mkHouse : AgentFactory := house
  let mkSub : AgentFactory := entrant tally bidding play
  let before := (← stats.times.get).size
  let progress (name : String) (done : Nat) (r : ArenaReport) : IO Unit :=
    unless quiet do IO.eprintln s!"  {league} {name}: {done} deals, diff {round2 (ArenaReport.mean r.diffs)}"
  let mut fields : List (String × Json) := []
  let mut report : ArenaReport := {}
  if league == "play" then
    let mut byGame : List (String × Json) := []
    let mut all : ArenaReport := {}
    let mut i := 0
    for g in cfg.games do
      i := i + 1
      let some p := (patternOf? g).bind (restrict hello) | continue
      let r ← runArena mkSub mkHouse cfg.deals (cfg.seed + 1000 * i) cfg.parallel
        (progress g) (run := fun agents deal => playSetup agents (setupFor p deal))
      byGame := byGame ++ [(g, Json.mkObj (arenaJson r))]
      all := { a := { points := all.a.points + r.a.points, seatGames := all.a.seatGames + r.a.seatGames
                      declared := all.a.declared + r.a.declared
                      declaredWon := all.a.declaredWon + r.a.declaredWon }
               b := { points := all.b.points + r.b.points, seatGames := all.b.seatGames + r.b.seatGames
                      declared := all.b.declared + r.b.declared
                      declaredWon := all.b.declaredWon + r.b.declaredWon }
               diffs := all.diffs ++ r.diffs, passed := all.passed + r.passed }
    fields := arenaJson all ++ [("by_game", Json.mkObj byGame)]
    report := all
  else
    let r ← runArena mkSub mkHouse cfg.deals cfg.seed cfg.parallel (progress "deals")
    fields := arenaJson r ++ [("by_game", declaredByGame r)]
    report := r
  closeAll
  let times := (← stats.times.get).extract before
  let bidTimes := times.filterMap fun (ty, ns) => if ty == "play" then none else some ns
  let playTimes := times.filterMap fun (ty, ns) => if ty == "play" then some ns else none
  let invalid ← tally.invalid.get
  return (Json.mkObj (fields ++
    [("invalid", Lean.toJson invalid.size),
     ("invalid_examples", Json.arr ((invalid.extract 0 10).map fun (ty, e) =>
        Json.mkObj [("request", Json.str ty), ("error", Json.str e)])),
     ("delegated", Lean.toJson (← tally.delegated.get)),
     ("time_bidding", timingJson bidTimes), ("time_play", timingJson playTimes)]), report)

/-- Run one match league (`runMatchReport`), its results as JSON. -/
def runMatchWith (entrant : Tally → Bool → Bool → AgentFactory) (stats : Stats) (closeAll : IO Unit)
    (hello : Hello) (cfg : Config) (league : String) : IO Json :=
  (·.1) <$> runMatchReport entrant stats closeAll hello cfg league

/-- Run one match league of a submission. -/
def runMatch (sub : Submission) (hello : Hello) (cfg : Config) (league : String) : IO Json :=
  runMatchWith (fun tally bidding play seed => do
      seatAgent sub hello tally seed (← houseAgent seed) bidding play)
    sub.stats sub.closeAll hello cfg league

/-- Which leagues a submission can enter. -/
def capableOf (hello : Hello) (league : String) : Bool :=
  match league with
  | "open" => hello.has "solve"
  | "play" => hello.has "play"
  | "bidding" => hello.has "bidding"
  | "full" => hello.has "bidding" && hello.has "play"
  | _ => false

end Skat.League
