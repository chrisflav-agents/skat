import Skat.League.Run
import Skat.League.Rating
import Skat.League.Ranking
import Skat.League.Complexity

/-!
# Tournaments

A tournament plays every pair of participants of a match league (`play`,
`bidding`, `full`) against each other: the house agent and every submission
that can enter the league. Each pair plays a duplicate match (`duplicateDeal`:
every deal in all six seatings) on the same deals as every other pair.

* **Deals.** Deal `i` of a stratum (a game pattern of the play league, or
  `deals` in the bidding and full leagues) depends on the seed, the league, the
  stratum and `i` only (`dealSeed`), so every pair meets the same deals and the
  results do not depend on which job or shard plays them.
* **Jobs and shards.** The work is cut into jobs (`Job`): one pair on a range
  of at most `chunk` deals of a stratum, plus one job per submission for the
  open league. The jobs are listed in a fixed order (`jobs`) and job `k` belongs
  to shard `k % shards`. Every shard writes its results (`ShardOut`, per deal
  the points of both sides) and `merge` puts any set of shards that covers every
  job together, in a canonical order: the merged results are the same for any
  number of shards.
* **Games.** A shard also keeps every game (`GameRecord`): deal, seats, declarer,
  bid, contract, result and points per seat, so that other evaluations need no
  replay. `merge` puts them into the merged results on request (`records`).
* **Ratings.** `merge` fits the ratings of every league and game type with
  `Skat.League.Rating.rate` (bootstrap seeded by the tournament seed), and
  reports every pair's mean difference (head to head) and, for every
  submission, the match against the house agent in the shape of the results of
  `skat-league run`. Next to the ratings it reports the ranking of every league
  by Copeland scores and the Nash averages (`Skat.League.Ranking.rank`).
* **How many deals.** `plan` derives the deals per league from the previous
  tournament: enough that the standard error of a pair's mean difference is a
  fixed fraction of the typical gap between neighbouring ratings, clamped, and
  the number of shards from the measured time per deal.
-/

namespace Skat.League.Tournament

open Lean (Json)
open Protocol AI

/-- The name of the house agent among the participants (no submission can have it). -/
def houseName : String := "house agent"

def matchLeagues : Array String := #["play", "bidding", "full"]

/-- Points of a side in one deal: 9 seat-games (one seat in three seatings, two in three). -/
def seatGamesPerDeal : Nat := 9

/-! ## Settings -/

structure Settings where
  leagues : Array String := #["open", "play", "bidding", "full"]
  games : Array String := #["suit", "grand", "null"]
  /-- Deals per stratum, per match league. -/
  deals : Array (String × Nat) := #[]
  /-- Deals per stratum of a league without an entry in `deals`. -/
  defaultDeals : Nat := 100
  seed : Nat := 1
  /-- Most deals per job. -/
  chunk : Nat := 10
  /-- Bootstrap replicates. -/
  boot : Nat := 1000
deriving Inhabited

def Settings.dealsOf (s : Settings) (l : String) : Nat :=
  ((s.deals.find? (·.1 == l)).map (·.2)).getD s.defaultDeals

def Settings.json (s : Settings) : List (String × Json) :=
  [("leagues", Lean.toJson s.leagues), ("games", Lean.toJson s.games),
   ("deals_by_league", Json.mkObj ((matchLeagues.filter s.leagues.contains).toList.map fun l =>
      (l, Lean.toJson (s.dealsOf l)))),
   ("seed", Lean.toJson s.seed), ("chunk", Lean.toJson s.chunk), ("boot", Lean.toJson s.boot)]

/-! ## JSON access -/

def get (j : Json) (path : List String) : Json :=
  path.foldl (fun j k => (j.getObjVal? k).toOption.getD .null) j

def natOf (j : Json) : Nat := (j.getNat?).toOption.getD 0
def intOf (j : Json) : Int := (j.getInt?).toOption.getD 0
def floatOf (j : Json) : Float :=
  match j with
  | .num n => n.toFloat
  | _ => 0.0
def strOf (j : Json) : String := (j.getStr?).toOption.getD ""
def arrOf (j : Json) : Array Json :=
  match j with
  | .arr xs => xs
  | _ => #[]
def fieldsOf (j : Json) : List (String × Json) :=
  match j with
  | .obj kvs => kvs.toList
  | _ => []

def Settings.ofJson (cfg : Json) : Except String Settings := do
  let strs (k : String) : Except String (Array String) :=
    (arrOf (get cfg [k])).mapM fun x => match x with
      | .str s => pure s
      | _ => throw s!"config: {k} must be strings"
  let leagues ← strs "leagues"
  let games ← strs "games"
  let deals := (fieldsOf (get cfg ["deals_by_league"])).toArray.map fun (l, n) => (l, natOf n)
  let some seed := (get cfg ["seed"]).getNat?.toOption | throw "config: no seed"
  let some chunk := (get cfg ["chunk"]).getNat?.toOption | throw "config: no chunk"
  let some boot := (get cfg ["boot"]).getNat?.toOption | throw "config: no boot"
  return { leagues, games, deals, seed, chunk := max 1 chunk, boot }

/-! ## Participants, deals and jobs -/

/-- A participant: the house agent (`hello = none`) or a submission. -/
structure Participant where
  name : String
  hello : Option Hello
deriving Inhabited

/-- The house agent and the submissions that can enter league `l`, in this order. -/
def participants (l : String) (subs : Array (String × Hello)) : Array Participant :=
  #[{ name := houseName, hello := none }] ++
    (subs.filter fun (_, h) => capableOf h l).map fun (n, h) => { name := n, hello := some h }

def strata (s : Settings) (l : String) : Array String :=
  if l == "play" then s.games else #["deals"]

/-- The pattern of a play-league stratum that both sides support, if any. -/
def pairPattern (stratum : String) (a b : Participant) : Option Pattern := do
  let p ← patternOf? stratum
  let p ← match a.hello with | some h => restrict h p | none => some p
  match b.hello with | some h => restrict h p | none => some p

/-- Pairs `(a, b)` of a league: `a` the later participant, so the house agent is always `b`. -/
def pairs (ps : Array Participant) : Array (Participant × Participant) := Id.run do
  let mut out := #[]
  for j in [1:ps.size] do
    for i in [0:j] do
      out := out.push (ps[j]!, ps[i]!)
  return out

/-- A job: the open league of submission `a`, or pair `(a, b)` on deals `[lo, hi)` of a stratum. -/
structure Job where
  league : String
  stratum : String := ""
  a : String
  b : String := ""
  lo : Nat := 0
  hi : Nat := 0
deriving Inhabited, BEq, Repr

def Job.key (j : Job) : String := s!"{j.league}|{j.stratum}|{j.a}|{j.b}|{j.lo}"

def Job.json (j : Job) : List (String × Json) :=
  [("league", Json.str j.league), ("stratum", Json.str j.stratum), ("a", Json.str j.a),
   ("b", Json.str j.b), ("lo", Lean.toJson j.lo), ("hi", Lean.toJson j.hi)]

def Job.ofJson (j : Json) : Job :=
  { league := strOf (get j ["league"]), stratum := strOf (get j ["stratum"]), a := strOf (get j ["a"])
    b := strOf (get j ["b"]), lo := natOf (get j ["lo"]), hi := natOf (get j ["hi"]) }

/-- Every job of a tournament, in the canonical order. -/
def jobs (s : Settings) (subs : Array (String × Hello)) : Array Job := Id.run do
  let mut out := #[]
  if s.leagues.contains "open" then
    for (n, h) in subs do
      if capableOf h "open" then out := out.push { league := "open", a := n }
  for l in matchLeagues do
    if !s.leagues.contains l then continue
    let ps := participants l subs
    let n := s.dealsOf l
    for st in strata s l do
      for (a, b) in pairs ps do
        if l == "play" && (pairPattern st a b).isNone then continue
        let mut lo := 0
        while lo < n do
          let hi := min n (lo + s.chunk)
          out := out.push { league := l, stratum := st, a := a.name, b := b.name, lo, hi }
          lo := hi
  return out

/-- FNV-1a over the UTF-8 bytes. -/
def fnv (s : String) : UInt64 :=
  s.toUTF8.data.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- The shard of `n` that runs a job: from its key alone, so that the shards agree on it
even if a submission failed to start in some of them. -/
def Job.shard (j : Job) (n : Nat) : Nat := (fnv j.key).toNat % max 1 n

/-- The jobs of shard `k` of `n`. -/
def shardJobs (all : Array Job) (k n : Nat) : Array Job :=
  all.filter (·.shard n == k)

/-- The seed of deal `i` of a stratum of a league (below 2^28, so that `7 * seed + 2` is a safe JSON integer anywhere). -/
def dealSeed (seed : Nat) (league stratum : String) (i : Nat) : Nat :=
  let (x, _) := (Rng.ofSeed (fnv s!"{seed}/{league}/{stratum}/{i}").toNat).next
  (x >>> 36).toNat

def dealOf (seed : Nat) (league stratum : String) (i : Nat) : Deal :=
  (Deal.random (Rng.ofSeed (dealSeed seed league stratum i))).1

/-! ## Results of a deal -/

/-- Declared games of a side by game group: count, won, sum of scores. -/
abbrev Declared := Array (String × Nat × Nat × Int)

def Declared.add (d : Declared) (k : String) (n w : Nat) (s : Int) : Declared :=
  match d.findIdx? (·.1 == k) with
  | some i => d.modify i fun (k, n', w', s') => (k, n' + n, w' + w, s' + s)
  | none => d.push (k, n, w, s)

def Declared.merge (d e : Declared) : Declared := e.foldl (fun d (k, n, w, s) => d.add k n w s) d

def Declared.sorted (d : Declared) : Declared := d.qsort (·.1 < ·.1)

def Declared.json (d : Declared) : Json :=
  Json.mkObj (d.sorted.toList.map fun (k, n, w, s) =>
    (k, Json.arr #[Lean.toJson n, Lean.toJson w, Lean.toJson s]))

def Declared.ofJson (j : Json) : Declared :=
  (fieldsOf j).toArray.map fun (k, v) =>
    let xs := arrOf v
    (k, natOf xs[0]!, natOf xs[1]!, intOf xs[2]!)

def Declared.total (d : Declared) : Nat × Nat := d.foldl (fun (n, w) (_, n', w', _) => (n + n', w + w')) (0, 0)

/-- One game of a pair, enough to evaluate it later without playing it again. -/
structure GameRecord where
  deal : Nat
  /-- Per seat (forehand, middlehand, rearhand): does side `a` sit there, else `b`? -/
  seatsA : Array Bool
  /-- Seat of the declarer; `none` for a passed deal. -/
  declarer : Option Nat := none
  bid : Nat := 0
  /-- The declared contract, e.g. `clubs-hand`. -/
  contract : String := ""
  won : Bool := false
  overbid : Bool := false
  /-- Card points of the declarer. -/
  cardPoints : Nat := 0
  /-- Seeger-Fabian points by seat. -/
  points : Array Int := #[0, 0, 0]
deriving Inhabited, BEq, Repr

def GameRecord.ofDeal (deal : Nat) (r : DealRecord) (seatsA : List Seat) : GameRecord :=
  let g : GameRecord := { deal, seatsA := (Array.range 3).map fun k => seatsA.contains (seatOf k)
                          points := r.tournamentPoints }
  match r.declarer, r.contract, r.result with
  | some d, some c, some res =>
    { g with declarer := some d.val, bid := r.bid, contract := gameName c, won := res.won
             overbid := res.overbid, cardPoints := res.declarerPoints }
  | _, _, _ => g

/-- The names of the entries of `GameRecord.row`. -/
def GameRecord.columns : Array String :=
  #["deal", "forehand", "middlehand", "rearhand", "declarer", "bid", "contract", "won", "overbid",
    "card_points", "points_forehand", "points_middlehand", "points_rearhand"]

/-- A game as a row, with `a` and `b` as the names of the sides; a passed deal has no
declarer, contract and result (`null`). -/
def GameRecord.row (g : GameRecord) (a b : String) : Array Json :=
  let played (j : Json) : Json := if g.declarer.isSome then j else .null
  #[Lean.toJson g.deal] ++ g.seatsA.map (fun x => Json.str (if x then a else b)) ++
    #[Lean.toJson g.declarer, Lean.toJson g.bid, played (Json.str g.contract), played (.bool g.won),
      played (.bool g.overbid), played (Lean.toJson g.cardPoints)] ++ g.points.map Lean.toJson

/-- Read a row with the sides named `a` and `b` (as the shards write it). -/
def GameRecord.ofRow (j : Json) : GameRecord :=
  let xs := arrOf j
  let at_ (k : Nat) : Json := xs[k]?.getD .null
  { deal := natOf (at_ 0), seatsA := #[1, 2, 3].map fun k => at_ k == Json.str "a"
    declarer := (at_ 4).getNat?.toOption, bid := natOf (at_ 5), contract := strOf (at_ 6)
    won := at_ 7 == .bool true, overbid := at_ 8 == .bool true, cardPoints := natOf (at_ 9)
    points := #[10, 11, 12].map fun k => intOf (at_ k) }

/-- One deal of a pair in all six seatings. -/
structure DealOut where
  i : Nat
  aPoints : Int
  bPoints : Int
  aSeats : Nat
  bSeats : Nat
  passed : Nat
  aDeclared : Declared := #[]
  bDeclared : Declared := #[]
  /-- The six games. -/
  games : Array GameRecord := #[]
deriving Inhabited

/-- `a` minus `b`, in points per seat-game. -/
def DealOut.diff (d : DealOut) : Float :=
  Float.ofInt d.aPoints / (max 1 d.aSeats).toFloat - Float.ofInt d.bPoints / (max 1 d.bSeats).toFloat

def DealOut.ofArena (i : Nat) (a b : SideStats) (passed : Nat)
    (games : Array (DealRecord × List Seat)) : DealOut := Id.run do
  let mut ad : Declared := #[]
  let mut bd : Declared := #[]
  for (r, seatsA) in games do
    let (some d, some res) := (r.declarer, r.result) | continue
    let k := kindGroup res.contract.kind
    let won := if res.won then 1 else 0
    if seatsA.contains d then ad := ad.add k 1 won res.score else bd := bd.add k 1 won res.score
  return { i, aPoints := a.points, bPoints := b.points, aSeats := a.seatGames, bSeats := b.seatGames
           passed, aDeclared := ad, bDeclared := bd
           games := games.map fun (r, seatsA) => .ofDeal i r seatsA }

/-- The results of a job. -/
structure JobOut where
  job : Job
  deals : Array DealOut := #[]
  /-- The open league (open jobs only). -/
  openResult : Json := .null
  /-- Wall-clock seconds (measured, not part of the results proper). -/
  seconds : Float := 0.0
deriving Inhabited

def JobOut.json (o : JobOut) : Json :=
  let ad : Declared := o.deals.foldl (fun (d : Declared) x => d.merge x.aDeclared) #[]
  let bd : Declared := o.deals.foldl (fun (d : Declared) x => d.merge x.bDeclared) #[]
  Json.mkObj (o.job.json ++
    (if o.job.league == "open" then [("open", o.openResult)] else
      [("deals", Json.arr (o.deals.map fun d => Json.arr #[Lean.toJson d.i, Lean.toJson d.aPoints,
          Lean.toJson d.bPoints, Lean.toJson d.aSeats, Lean.toJson d.bSeats, Lean.toJson d.passed])),
       ("a_declared", ad.json), ("b_declared", bd.json),
       ("games", Json.arr (o.deals.flatMap fun d => d.games.map fun g => Json.arr (g.row "a" "b")))]) ++
    [("seconds", Lean.toJson (round2 o.seconds))])

/-- Read a job's results; the declared games are kept on the first deal. -/
def JobOut.ofJson (j : Json) : JobOut :=
  let games := (arrOf (get j ["games"])).map GameRecord.ofRow
  let deals := (arrOf (get j ["deals"])).map fun d =>
    let xs := arrOf d
    ({ games := games.filter (·.deal == natOf xs[0]!)
       i := natOf xs[0]!, aPoints := intOf xs[1]!, bPoints := intOf xs[2]!, aSeats := natOf xs[3]!
       bSeats := natOf xs[4]!, passed := natOf xs[5]! } : DealOut)
  let deals := if deals.isEmpty then deals else deals.modify 0 fun d =>
    { d with aDeclared := Declared.ofJson (get j ["a_declared"])
             bDeclared := Declared.ofJson (get j ["b_declared"]) }
  { job := Job.ofJson j, deals, openResult := get j ["open"], seconds := floatOf (get j ["seconds"]) }

/-! ## Times -/

/-- Answer times in buckets of 1/40 of a decade (6%), so that shards can be added up. -/
structure Histogram where
  buckets : Array (Nat × Nat) := #[]
  count : Nat := 0
  maxNs : Nat := 0
deriving Inhabited

def bucketOf (ns : Nat) : Nat :=
  if ns ≤ 1 then 0 else (40.0 * Float.log10 ns.toFloat).floor.toUInt64.toNat

def Histogram.add (h : Histogram) (b c : Nat) : Histogram :=
  { h with buckets := match h.buckets.findIdx? (·.1 == b) with
      | some i => h.buckets.modify i fun (b, n) => (b, n + c)
      | none => h.buckets.push (b, c) }

def Histogram.ofTimes (ns : Array Nat) : Histogram :=
  ns.foldl (fun h t => { h.add (bucketOf t) 1 with count := h.count + 1, maxNs := max h.maxNs t }) {}

def Histogram.merge (h g : Histogram) : Histogram :=
  { g.buckets.foldl (fun h (b, c) => h.add b c) h with count := h.count + g.count, maxNs := max h.maxNs g.maxNs }

def Histogram.json (h : Histogram) : Json :=
  Json.mkObj [("buckets", Json.arr ((h.buckets.qsort (·.1 < ·.1)).map fun (b, c) =>
      Json.arr #[Lean.toJson b, Lean.toJson c])),
    ("count", Lean.toJson h.count), ("max_ns", Lean.toJson h.maxNs)]

def Histogram.ofJson (j : Json) : Histogram :=
  { buckets := (arrOf (get j ["buckets"])).map fun x => (natOf (arrOf x)[0]!, natOf (arrOf x)[1]!)
    count := natOf (get j ["count"]), maxNs := natOf (get j ["max_ns"]) }

/-- The middle of a bucket in milliseconds. -/
def bucketMs (b : Nat) : Float := Float.pow 10.0 ((b.toFloat + 0.5) / 40.0) / 1000000.0

/-- The `q`-quantile (nearest rank, to the middle of its bucket). -/
def Histogram.quantile (h : Histogram) (q : Float) : Float := Id.run do
  if h.count == 0 then return 0.0
  let k := max 1 (q * h.count.toFloat).ceil.toUInt64.toNat
  let mut seen := 0
  for (b, c) in h.buckets.qsort (·.1 < ·.1) do
    seen := seen + c
    if seen ≥ k then return bucketMs b
  return msOf h.maxNs

/-- In the shape of `timingJson`: count, median, 95th percentile and maximum. -/
def Histogram.timing (h : Histogram) : Json :=
  Json.mkObj [("count", Lean.toJson h.count), ("median_ms", Lean.toJson (round2 (h.quantile 0.5))),
    ("p95_ms", Lean.toJson (round2 (h.quantile 0.95))), ("max_ms", Lean.toJson (round2 (msOf h.maxNs)))]

/-! ## Counters of a submission in a league -/

structure LeagueCounters where
  invalid : Nat := 0
  invalidExamples : Array Json := #[]
  delegated : Nat := 0
  bidding : Histogram := {}
  play : Histogram := {}
deriving Inhabited

def LeagueCounters.json (c : LeagueCounters) : Json :=
  Json.mkObj [("invalid", Lean.toJson c.invalid), ("invalid_examples", Json.arr c.invalidExamples),
    ("delegated", Lean.toJson c.delegated), ("time_bidding", c.bidding.json), ("time_play", c.play.json)]

def LeagueCounters.ofJson (j : Json) : LeagueCounters :=
  { invalid := natOf (get j ["invalid"]), invalidExamples := arrOf (get j ["invalid_examples"])
    delegated := natOf (get j ["delegated"]), bidding := Histogram.ofJson (get j ["time_bidding"])
    play := Histogram.ofJson (get j ["time_play"]) }

def LeagueCounters.merge (c d : LeagueCounters) : LeagueCounters :=
  { invalid := c.invalid + d.invalid
    invalidExamples := (c.invalidExamples ++ d.invalidExamples).extract 0 10
    delegated := c.delegated + d.delegated, bidding := c.bidding.merge d.bidding
    play := c.play.merge d.play }

/-! ## Merging shards -/

/-- The diffs of a pair in a stratum, in deal order. -/
def pairDiffs (outs : Array JobOut) (l st a b : String) : Array Float :=
  let mine := (outs.filter fun o => o.job.league == l && o.job.stratum == st && o.job.a == a && o.job.b == b)
  ((mine.flatMap (·.deals)).qsort (·.i < ·.i)).map (·.diff)

def meanErrJson (xs : Array Float) : Json :=
  Json.mkObj [("mean", Lean.toJson (round2 (Rating.mean xs))),
    ("stderr", Lean.toJson (round2 (Rating.stdError xs))), ("n", Lean.toJson xs.size)]

def ratedJson (name : String) (r : Rating.Rated) (deals : Nat) : Json :=
  Json.mkObj [("name", Json.str name), ("rating", Lean.toJson (round2 r.rating)),
    ("stderr", Lean.toJson (round2 r.stderr)), ("ci_low", Lean.toJson (round2 r.lo)),
    ("ci_high", Lean.toJson (round2 r.hi)), ("deals", Lean.toJson deals)]

/-- Ratings of the participants from the strata; `none` ratings are left out. -/
def ratingsJson (ps : Array Participant) (strata : Array Rating.Stratum) (boot seed : Nat) : Json :=
  let rated := Rating.rate ps.size strata boot seed
  let deals (k : Nat) : Nat := strata.foldl (fun acc s =>
    acc + s.pairs.foldl (fun acc (i, j, ds) => if i == k || j == k then acc + ds.size else acc) 0) 0
  Json.arr ((ps.zipIdx.filterMap fun (p, k) => rated[k]!.map (p.name, ·, deals k)).map
    fun (n, r, d) => ratedJson n r d)

/-- The ranking, first to last: Copeland score with the results it counts, Nash average
with its interval and the share in the equilibrium mix. -/
def rankingJson (ps : Array Participant) (r : Ranking.Ranking) : Json :=
  Json.arr (r.places.zipIdx.map fun (p, k) =>
    Json.mkObj [("name", Json.str ps[p.who]!.name), ("rank", Lean.toJson (k + 1)),
      ("copeland", Lean.toJson p.copeland), ("wins", Lean.toJson p.wins),
      ("losses", Lean.toJson p.losses), ("equal", Lean.toJson p.equal),
      ("undecided", Lean.toJson p.undecided),
      ("nash", Json.mkObj [("score", Lean.toJson (round2 p.nash.rating)),
        ("stderr", Lean.toJson (round2 p.nash.stderr)), ("ci_low", Lean.toJson (round2 p.nash.lo)),
        ("ci_high", Lean.toJson (round2 p.nash.hi)), ("weight", Lean.toJson (round2 p.weight))])])

/-- The match of a submission against the house agent, in the shape of `runMatch`. -/
def vsHouse (l : String) (strataNames : Array String) (outs : Array JobOut) (name : String)
    (counters : LeagueCounters) : Json := Id.run do
  let mine := outs.filter fun o => o.job.league == l && o.job.a == name && o.job.b == houseName
  let side (ds : Array DealOut) : List (String × Json) :=
    let pa := ds.foldl (fun acc d => acc + d.aPoints) 0
    let pb := ds.foldl (fun acc d => acc + d.bPoints) 0
    let sa := ds.foldl (fun acc d => acc + d.aSeats) 0
    let sb := ds.foldl (fun acc d => acc + d.bSeats) 0
    let ad : Declared := ds.foldl (fun (d : Declared) x => d.merge x.aDeclared) #[]
    let bd : Declared := ds.foldl (fun (d : Declared) x => d.merge x.bDeclared) #[]
    let diffs := (ds.qsort (·.i < ·.i)).map (·.diff)
    [("deals", Lean.toJson ds.size), ("games", Lean.toJson (6 * ds.size)),
     ("passed", Lean.toJson (ds.foldl (fun acc d => acc + d.passed) 0)),
     ("points_per_game", Lean.toJson (round2 (Float.ofInt pa / (max 1 sa).toFloat))),
     ("house_points_per_game", Lean.toJson (round2 (Float.ofInt pb / (max 1 sb).toFloat))),
     ("diff", meanErrJson diffs),
     ("declared", Lean.toJson ad.total.1), ("declared_won", Lean.toJson ad.total.2),
     ("house_declared", Lean.toJson bd.total.1), ("house_declared_won", Lean.toJson bd.total.2)]
  let byStratum := strataNames.filterMap fun st =>
    let ds := (mine.filter (·.job.stratum == st)).flatMap (·.deals)
    if ds.isEmpty then none else some (st, ds)
  -- the diffs of all strata in stratum order, then deal order
  let all := byStratum.flatMap fun (_, ds) => ds.qsort (·.i < ·.i)
  let fields := (side all).map fun (k, v) =>
    if k == "diff" then (k, meanErrJson (all.map (·.diff))) else (k, v)
  let byGame := if l == "play" then
      Json.mkObj (byStratum.toList.map fun (st, ds) => (st, Json.mkObj (side ds)))
    else
      let ad : Declared := all.foldl (fun (d : Declared) x => d.merge x.aDeclared) #[]
      Json.mkObj (ad.sorted.toList.map fun (k, n, w, s) =>
        (k, Json.mkObj [("declared", Lean.toJson n), ("won", Lean.toJson w),
          ("mean_score", Lean.toJson (round2 (Float.ofInt s / (max 1 n).toFloat)))]))
  return Json.mkObj (fields ++ [("by_game", byGame),
    ("invalid", Lean.toJson counters.invalid),
    ("invalid_examples", Json.arr counters.invalidExamples),
    ("delegated", Lean.toJson counters.delegated),
    ("time_bidding", counters.bidding.timing), ("time_play", counters.play.timing)])

/-- Reconstruct the handshake of a submission from its results. -/
def helloOf (s : Json) : Option Hello := do
  let strs (k : String) : Array String := (arrOf (get s [k])).filterMap fun x => (x.getStr?).toOption
  let games := strs "games"
  let patterns ← games.mapM patternOf?
  some { protocol := version, name := strOf (get s ["name"]), capabilities := strs "capabilities"
         games, patterns }

/-- One league of the tournament: ranking, ratings, ratings per stratum, every pair. -/
def leagueJson (s : Settings) (l : String) (ps : Array Participant) (outs : Array JobOut) : Json :=
  let sts := strata s l
  let idx (n : String) : Nat := (ps.findIdx? (·.name == n)).getD 0
  let ps2 := pairs ps
  let stratum (st : String) : Rating.Stratum :=
    let prs := ps2.filterMap fun (a, b) =>
      let ds := pairDiffs outs l st a.name b.name
      if ds.isEmpty then none else some (idx a.name, idx b.name, ds)
    { deals := (prs.map fun (_, _, ds) => ds.size).foldl max 0, pairs := prs }
  let all := sts.map stratum
  let bootSeed := (fnv s!"{s.seed}/{l}/bootstrap").toNat
  -- the seed of the ratings: both use the same resampled deals
  let ranking := Ranking.rank ps.size all s.boot bootSeed
  let pairJson := ps2.filterMap fun (a, b) =>
    let per := sts.filterMap fun st =>
      let ds := pairDiffs outs l st a.name b.name
      if ds.isEmpty then none else some (st, ds)
    if per.isEmpty then none else
    let ds := per.flatMap (·.2)
    let lead := ranking.leads.find? fun x => x.i == idx a.name && x.j == idx b.name
    let ofLead (f : Ranking.Lead → Json) : Json := (lead.map f).getD .null
    some (Json.mkObj [("a", Json.str a.name), ("b", Json.str b.name), ("deals", Lean.toJson ds.size),
      ("mean", Lean.toJson (round2 (Rating.mean ds))), ("stderr", Lean.toJson (round2 (Rating.stdError ds))),
      ("sd", Lean.toJson (round2 (Rating.stdDev ds))),
      ("ci_low", ofLead fun x => Lean.toJson (round2 x.diff.lo)),
      ("ci_high", ofLead fun x => Lean.toJson (round2 x.diff.hi)),
      ("outcome", ofLead fun x => Json.str x.outcome.name),
      ("by_game", Json.mkObj (per.toList.map fun (st, ds) => (st, meanErrJson ds)))])
  let seconds := (outs.filter (·.job.league == l)).foldl (fun acc o => acc + o.seconds) 0.0
  let dealsRun := (outs.filter (·.job.league == l)).foldl (fun acc o => acc + o.deals.size) 0
  Json.mkObj [("participants", Json.arr (ps.map (Json.str ·.name))), ("strata", Lean.toJson sts),
    ("deals_per_stratum", Lean.toJson (s.dealsOf l)),
    ("ranking", rankingJson ps ranking), ("equal_margin", Lean.toJson Ranking.equalMargin),
    ("ratings", ratingsJson ps all s.boot bootSeed),
    ("by_game", if sts.size ≤ 1 then Json.mkObj [] else
      Json.mkObj (sts.toList.zip all.toList |>.map fun (st, x) =>
        (st, ratingsJson ps #[x] s.boot (bootSeed + 1 + (fnv st).toNat % 1000000)))),
    ("pairs", Json.arr pairJson),
    ("deal_seconds", Lean.toJson (round2 (seconds / (max 1 dealsRun).toFloat)))]

/--
Every game of the jobs, in the canonical order of the jobs: league, game type and then the
columns of `GameRecord`, with the names of the participants by seat.
-/
def gameRecords (expected : Array Job) (outs : Array JobOut) : Except String (Array Json) := do
  let byKey : Std.HashMap String JobOut := outs.foldl (fun m o => m.insert o.job.key o) {}
  let mut rows := #[]
  for j in expected do
    if j.league == "open" then continue
    let some o := byKey[j.key]? | throw s!"no results for job {j.key}"
    for d in o.deals do
      if d.games.size != 6 then throw s!"job {j.key} has no records of its games"
      rows := rows ++ d.games.map fun g =>
        Json.arr (#[Json.str j.league, Json.str j.stratum] ++ g.row j.a j.b)
  return rows

/--
Merge the outputs of the shards of one tournament (any order) into results in
the shape of `skat-league run` plus `tournament`, with `records` also every
game, and with `distill` (results of `skat-league distill`) the behavioural complexity
of the engines in the complexity of every league. Fails if the shards do not belong
together or a job is missing.
-/
def merge (shards : Array Json) (records : Bool := false) (distill : Json := .null) : Except String Json := do
  let some first := shards[0]? | throw "no shards"
  let n := natOf (get first ["shards"])
  let cfg := get first ["config"]
  let s ← Settings.ofJson cfg
  for sh in shards do
    if strOf (get sh ["kind"]) != "tournament-shard" then throw "not a tournament shard"
    if natOf (get sh ["shards"]) != n then throw "shards of different splits"
    if get sh ["config"] != cfg then throw "shards with different settings"
    if get sh ["commit"] != get first ["commit"] then throw "shards of different commits"
  let indices := (shards.map fun sh => natOf (get sh ["shard"])).qsort (· < ·)
  if indices != (List.range n).toArray then
    throw s!"expected shards 0 to {n - 1} once each, got {indices.toList}"
  let byIndex := shards.qsort fun x y => natOf (get x ["shard"]) < natOf (get y ["shard"])
  -- submissions in the registry order of shard 0; an error in any shard counts
  let names := (arrOf (get first ["submissions"])).map (fun x => strOf (get x ["name"]))
  let entriesOf (name : String) : Array Json := byIndex.filterMap fun sh =>
    (arrOf (get sh ["submissions"])).find? (fun x => strOf (get x ["name"]) == name)
  let mut subs : Array Json := #[]
  let mut ok : Array (String × Hello) := #[]
  for name in names do
    let es := entriesOf name
    if es.size != n then throw s!"{name} is missing in a shard"
    let failed (e : Json) (err : Option String := none) : Json :=
      let e := match err with | some m => e.setObjVal! "error" (Json.str m) | none => e
      Json.mkObj ((fieldsOf e).filter fun (k, _) => k != "leagues" && k != "open")
    match es.find? (get · ["error"] != .null) with
    | some e => subs := subs.push (failed e)
    | none =>
      let some hello := helloOf es[0]! | throw s!"{name}: unknown game patterns"
      -- the jobs of a shard follow the handshake there: it must be the same in every shard
      let same := es.all fun x => get x ["capabilities"] == get es[0]! ["capabilities"] &&
        get x ["games"] == get es[0]! ["games"]
      if !same then
        subs := subs.push (failed es[0]! (some "different handshakes in different shards"))
        continue
      ok := ok.push (name, hello)
      subs := subs.push es[0]!
  -- every job of the submissions that ran, exactly once
  let expected := jobs s ok
  let mut outs : Array JobOut := #[]
  let mut seen : Std.HashSet String := {}
  for sh in byIndex do
    for j in arrOf (get sh ["jobs"]) do
      let o := JobOut.ofJson j
      if !expected.contains o.job then continue
      if seen.contains o.job.key then throw s!"job {o.job.key} appears twice"
      if o.job.league != "open" && o.deals.size != o.job.hi - o.job.lo then
        throw s!"job {o.job.key} is incomplete"
      seen := seen.insert o.job.key
      outs := outs.push o
  for j in expected do
    if !seen.contains j.key then throw s!"no results for job {j.key}"
  -- the submissions with their leagues: open from its job, the others against the house agent
  let mut merged : Array Json := #[]
  for e in subs do
    let name := strOf (get e ["name"])
    let some hello := (ok.find? (·.1 == name)).map (·.2)
      | merged := merged.push e; continue
    let es := entriesOf name
    let sumNat (k : String) := es.foldl (fun acc x => acc + natOf (get x [k])) 0
    let leagues := s.leagues.toList.filterMap fun l =>
      if !capableOf hello l then none
      else if l == "open" then
        (outs.find? fun o => o.job.league == "open" && o.job.a == name).map (l, ·.openResult)
      else
        let counters := es.foldl (fun c x => c.merge (LeagueCounters.ofJson (get x ["leagues", l]))) {}
        some (l, vsHouse l (strata s l) outs name counters)
    let keep := (fieldsOf e).filter fun (k, _) =>
      !["leagues", "peak_memory_kb", "oom_kills", "failures", "build_seconds"].contains k
    merged := merged.push (Json.mkObj (keep ++
      [("peak_memory_kb", Lean.toJson (es.foldl (fun acc x => max acc (natOf (get x ["peak_memory_kb"]))) 0)),
       ("oom_kills", Lean.toJson (sumNat "oom_kills")), ("failures", Lean.toJson (sumNat "failures")),
       ("build_seconds", Lean.toJson (es.foldl (fun acc x => max acc (natOf (get x ["build_seconds"]))) 0)),
       ("leagues", Json.mkObj leagues)]))
  let leagues := (matchLeagues.filter s.leagues.contains).toList.map fun l =>
    let lg := leagueJson s l (participants l ok) outs
    (l, lg.setObjVal! "complexity" (Complexity.json l lg merged distill))
  let dates := (byIndex.map (fun x => strOf (get x ["date"]))).qsort (· < ·)
  let games ← if records then do
      let rows ← gameRecords expected outs
      pure [("game_columns", Lean.toJson (#["league", "stratum"] ++ GameRecord.columns)),
        ("game_records", Json.arr rows)]
    else pure []
  return Json.mkObj ([("kind", Json.str "tournament"), ("protocol", get first ["protocol"]),
    ("lean", get first ["lean"]), ("date", Json.str (dates.back?.getD "")),
    ("commit", get first ["commit"]),
    ("config", Json.mkObj ((fieldsOf cfg) ++ [("shards", Lean.toJson n),
      ("deals", Lean.toJson (s.dealsOf "play"))])),
    ("submissions", Json.arr merged),
    ("tournament", Json.mkObj [("boot", Lean.toJson s.boot), ("leagues", Json.mkObj leagues),
      ("open_seconds", Lean.toJson (round2 ((outs.filter (·.job.league == "open")).foldl
        (fun acc o => max acc o.seconds) 0.0)))])] ++ games ++
    (if distill == .null then [] else [("distill", Complexity.publishedDistill distill)]))

/-! ## Planning -/

structure PlanOptions where
  /-- Standard error of a pair's mean difference, as a fraction of the typical gap. -/
  seRatio : Float := 0.25
  /-- Never aim for a standard error below this (points per seat-game). -/
  minSe : Float := 1.0
  /-- A fixed target standard error instead of `seRatio` of the gap. -/
  targetSe : Option Float := none
  minDeals : Nat := 30
  maxDeals : Nat := 2000
  /-- Deals per stratum without a previous tournament. -/
  defaultDeals : Nat := 100
  /-- Seconds per deal of one pair (all six seatings), without a previous tournament. -/
  dealSeconds : Float := 30.0
  /-- Deals played at the same time in a shard. -/
  parallel : Nat := 4
  /-- Time budget of a shard, of which the builds and the open league take their part first. -/
  shardHours : Float := 4.0
  /-- Seconds to build and start a submission, without a previous tournament. -/
  buildSeconds : Float := 300.0
  /-- Seconds of the open league of a submission, without a previous tournament. -/
  openSeconds : Float := 120.0
  maxShards : Nat := 32
  chunk : Nat := 10
deriving Inhabited

/-- Pooled standard deviation of the per-deal differences of the pairs of a league. -/
def pooledSd (league : Json) : Option Float :=
  let ps := arrOf (get league ["pairs"])
  let (num, den) := ps.foldl (fun (num, den) p =>
    let n := natOf (get p ["deals"])
    let sd := floatOf (get p ["sd"])
    if n < 2 then (num, den) else (num + (n - 1).toFloat * sd * sd, den + (n - 1))) (0.0, 0)
  if den == 0 then none else some (Float.sqrt (num / den.toFloat))

/--
Deals per league and shards for a tournament of `entries` registry entries, of
which `ruleSets` are rule sets. `previous` is the last tournament's results (or
`null`). Rule sets are participants like any other, so they add pairs to every
match league; they are not built and play no open league, so they add no setup.
-/
def plan (o : PlanOptions) (leagues games : Array String) (entries : Nat) (previous : Json)
    (ruleSets : Nat := 0) : Json := Id.run do
  let mut deals : Array (String × Nat) := #[]
  let mut basis : List (String × Json) := []
  let mut perDeal : Array Float := #[]
  for l in matchLeagues do
    if !leagues.contains l then continue
    let prev := get previous ["tournament", "leagues", l]
    let sd := pooledSd prev
    let ratings := (arrOf (get prev ["ratings"])).map (fun x => floatOf (get x ["rating"]))
    let gap := Rating.typicalGap ratings
    let target := match o.targetSe with
      | some t => t
      | none => max o.minSe (o.seRatio * gap)
    let n := match sd with
      | some sd => Rating.dealsFor sd target o.minDeals o.maxDeals
      | none => o.defaultDeals
    let secs := floatOf (get prev ["deal_seconds"])
    if secs > 0.0 then perDeal := perDeal.push secs
    deals := deals.push (l, n)
    basis := basis ++ [(l, Json.mkObj [("sd", match sd with | some x => Lean.toJson (round2 x) | none => .null),
      ("typical_gap", Lean.toJson (round2 gap)), ("target_se", Lean.toJson (round2 target)),
      ("deals", Lean.toJson n)])]
  -- an upper bound of the work: every pair of the house agent and all entries
  let pairsN := (entries + 1) * entries / 2
  let units (ds : Array (String × Nat)) : Nat := ds.foldl (fun acc (l, n) =>
    acc + pairsN * n * (if l == "play" then games.size else 1)) 0
  let secs := if perDeal.isEmpty then o.dealSeconds else perDeal.foldl max 0.0
  -- every shard builds every submission and plays the open league one after the other first;
  -- the slowest of the last tournament stands for all of them
  let prevSubs := arrOf (get previous ["submissions"])
  let slowest (k : String) (dflt : Float) : Float :=
    let xs := prevSubs.filterMap fun x => match get x [k] with | .null => none | v => some (floatOf v)
    if xs.isEmpty then dflt else xs.foldl max 0.0
  let build := slowest "build_seconds" o.buildSeconds
  let openSecs := if !leagues.contains "open" then 0.0 else
    match get previous ["tournament", "open_seconds"] with
    | .null => o.openSeconds
    | v => floatOf v
  let total := o.shardHours * 3600.0
  let setup := (entries - ruleSets).toFloat * (build + openSecs)
  -- the matches keep at least a quarter of the time, however long the builds take
  let budget := max (total / 4.0) (total - setup) * (max 1 o.parallel).toFloat
  let need := ((units deals).toFloat * secs / budget).ceil.toUInt64.toNat
  -- too much work for the shards: fewer deals everywhere, in proportion
  let mut capped := false
  if need > o.maxShards then
    capped := true
    let scale := o.maxShards.toFloat / need.toFloat
    deals := deals.map fun (l, n) => (l, max 1 (min n ((n.toFloat * scale).floor.toUInt64.toNat)))
  let shards := max 1 (min o.maxShards (((units deals).toFloat * secs / budget).ceil.toUInt64.toNat))
  return Json.mkObj [("deals", Json.mkObj (deals.toList.map fun (l, n) => (l, Lean.toJson n))),
    ("shards", Lean.toJson shards), ("matrix", Lean.toJson ((List.range shards).toArray)),
    ("chunk", Lean.toJson o.chunk), ("deal_seconds", Lean.toJson (round2 secs)),
    ("setup_seconds", Lean.toJson (round2 setup)),
    ("capped", Lean.toJson capped), ("basis", Json.mkObj basis)]

end Skat.League.Tournament

namespace Skat.League.Tournament

open Lean (Json)
open Protocol AI

/-! ## Running a shard -/

/-- A submission that answered the handshake. -/
structure Entrant where
  name : String
  hello : Hello
  sub : Submission
  /-- One counter per match league. -/
  tallies : Array (String × Tally)
  /-- A rule set, interpreted by the referee (`sub` then only keeps the times). -/
  rules : Option RuleSet.RuleSet := none

/-- The agents of an entrant in a league with counters `tally`. -/
def Entrant.factory (e : Entrant) (tally : Tally) (bidding play : Bool) : AgentFactory :=
  match e.rules with
  | some rs => rulesFactory e.name rs e.sub.stats tally bidding play
  | none => fun seed => do seatAgent e.sub e.hello tally seed (← houseAgent seed) bidding play

/-- Run `f` on every item with `parallel` workers; the results in item order. -/
def pool {α β : Type} [Inhabited β] (items : Array α) (parallel : Nat) (f : α → IO β) :
    IO (Array β) := do
  let next ← IO.mkRef 0
  let results ← IO.mkRef (Array.replicate items.size (default : β))
  let worker : IO Unit := do
    repeat
      let k ← next.modifyGet fun k => (k, k + 1)
      if h : k < items.size then
        let r ← f items[k]
        results.modify (·.set! k r)
      else break
  let tasks ← (List.range (max 1 parallel)).mapM fun _ => IO.asTask worker (prio := .dedicated)
  for t in tasks do IO.ofExcept (← IO.wait t)
  results.get

/-- Play the jobs of match league `l`, `parallel` deals at a time (across jobs). -/
def runLeague (s : Settings) (l : String) (js : Array Job) (entrants : Array Entrant)
    (parallel : Nat) : IO (Array JobOut) := do
  let participant (n : String) : Participant :=
    { name := n, hello := (entrants.find? (·.name == n)).map (·.hello) }
  let factory (n : String) : IO AgentFactory := do
    if n == houseName then return houseAgent
    let some e := entrants.find? (·.name == n) | throw (IO.userError s!"unknown participant {n}")
    let some tally := (e.tallies.find? (·.1 == l)).map (·.2) | throw (IO.userError s!"no tally for {l}")
    return e.factory tally (l != "play") (l != "bidding")
  let items := js.zipIdx.flatMap fun (j, k) => ((List.range (j.hi - j.lo)).toArray.map (k, j.lo + ·))
  let done ← IO.mkRef 0
  let res ← pool items parallel fun (k, i) => do
    let j := js[k]!
    let deal := dealOf s.seed l j.stratum i
    let seed := dealSeed s.seed l j.stratum i
    let run : DealRunner ← if l == "play" then
        match pairPattern j.stratum (participant j.a) (participant j.b) with
        | some p => pure fun agents deal => playSetup agents (setupFor p deal)
        | none => throw (IO.userError s!"no common game type in job {j.key}")
      else pure fun agents deal => playDeal agents deal
    let t0 ← IO.monoNanosNow
    let (a, b, passed, games) ← duplicateDeal (← factory j.a) (← factory j.b) deal seed run
    let secs := ((← IO.monoNanosNow) - t0).toFloat / 1.0e9
    let n ← done.modifyGet fun n => (n + 1, n + 1)
    if n % 10 == 0 || n == items.size then
      IO.eprintln s!"  {l}: {n}/{items.size} deals"
    return (DealOut.ofArena i a b passed games, secs)
  return js.zipIdx.map fun (j, k) =>
    let mine := (items.zip res).filter (·.1.1 == k)
    { job := j, deals := mine.map (·.2.1), seconds := mine.foldl (fun acc x => acc + x.2.2) 0.0 }

/-- The counters of a submission in a league since `before` answers. -/
def countersOf (e : Entrant) (l : String) (before : Nat) : IO LeagueCounters := do
  let times := (← e.sub.stats.times.get).extract before
  let some tally := (e.tallies.find? (·.1 == l)).map (·.2) | return {}
  let invalid ← tally.invalid.get
  return { invalid := invalid.size
           invalidExamples := (invalid.extract 0 10).map fun (ty, err) =>
             Json.mkObj [("request", Json.str ty), ("error", Json.str err)]
           delegated := ← tally.delegated.get
           bidding := Histogram.ofTimes (times.filterMap fun (ty, ns) => if ty == "play" then none else some ns)
           play := Histogram.ofTimes (times.filterMap fun (ty, ns) => if ty == "play" then some ns else none) }

end Skat.League.Tournament
