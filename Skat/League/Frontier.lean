import Skat.League.Distill
import Skat.RuleSet.Search

/-!
# The searched frontier: the strongest rule set within a budget of bits

The complexity charts plot the rule sets that were submitted; this searches
the rule language for the frontier itself (`docs/rules.md`, *The searched
frontier*): for a ladder of budgets of bits per league, the strongest rule set
the league charges at most that many bits for (`RuleSet.leagueBits`).

1. **Teachers.** Decisions labelled with a good action: the card play of games
   the house agent plays against itself in the play league's set-ups, every
   decision labelled with the cards of the best value by the open-hand solver
   (`bestCards`); the auction, the hand game, the discard and the declaration
   of the house agent in the bidding league (it is the strongest bidder at
   hand). Those are the teacher deals, of seeds of their own.
2. **Induction.** Decision trees grown on the labelled decisions, as the
   distillation grows them (`Skat.RuleSet.Distill`): every tree a rule list with
   exact bits. For a budget, the seeds of the search are the induced rule lists
   that agree best with the teacher within the budget (the bits shared between
   the sections in a few ways), the classic rule sets that fit it, and the best
   rule set of the budget below.
3. **Search.** From the best seed, a local search of the rule language
   (`Skat.RuleSet.Search.mutant`): every generation several mutants within the
   budget, each scored by its duplicate match against the house agent on the
   training deals; the best mutant replaces the current rule set if it improves
   on it by more than `significance` standard errors of their paired difference
   (`Candidate.improves`), or decides the same on every deal with no more bits.
4. **Selection.** The searches of the budgets are independent local searches, so
   a larger budget may end below a smaller one: the rule set of a budget is the best
   (training score, then fewer bits) of all those found with at most that many bits
   (`selectWithin`), which makes the frontier monotone in the budget.
5. **Evaluation.** The selected rule sets, and the classic rule sets,
   play the league on fresh deals, which play no part in the search: their
   difference to the house agent there is the frontier's strength.

Everything is deterministic given the seed: the deals, the house agent, the
teachers and the mutations are; matches played at the same time do not change
their results. The runtime is bounded by the deals, the generations and the
mutants per generation. Matches meet the same views of the house agent again
and again; `AI.memoHouseAgent` remembers its cards.
-/

namespace Skat.League.Frontier

open Lean (Json)
open Protocol AI
open Skat.RuleSet Skat.RuleSet.Distill Skat.RuleSet.Search

/-- The budgets of bits per league. -/
def defaultBudgets : Array (String × Array Nat) :=
  #[("play", #[8, 16, 32, 64, 128, 256, 512, 1024]), ("bidding", #[8, 16, 32, 64, 128, 256, 512, 1024]),
    ("full", #[16, 32, 64, 128, 256, 512, 1024, 2048])]

structure Settings where
  leagues : Array String := #["play", "bidding", "full"]
  games : Array String := #["suit", "grand", "null"]
  budgets : Array (String × Array Nat) := defaultBudgets
  /-- Training deals per league: per game pattern in the play league, in total in the others. -/
  deals : Array (String × Nat) := #[("play", 24), ("bidding", 128), ("full", 128)]
  /-- Fresh deals of the final evaluation, as `deals`. -/
  freshDeals : Array (String × Nat) := #[("play", 32), ("bidding", 96), ("full", 96)]
  /-- Teacher deals: of the card play per game pattern (`play`), of the bidding in total (`bidding`). -/
  teacherDeals : Array (String × Nat) := #[("play", 16), ("bidding", 48)]
  seed : Nat := 1
  parallel : Nat := 4
  generations : Nat := 24
  children : Nat := 4
  /-- A mutant must be better by more than this many standard errors (`SearchParams.significance`). -/
  significance : Float := 1.0
  /-- Every `heldOut`-th teacher deal validates or tests the induced rule lists (`Distill.heldOutOf`). -/
  heldOut : Nat := 4
  maxPositions : Nat := 4000
  fit : Distill.Config := {}
deriving Inhabited

def lookupD {α : Type} (xs : Array (String × α)) (k : String) (d : α) : α :=
  ((xs.find? (·.1 == k)).map (·.2)).getD d

/-- The seeds of the deals: training, fresh (the final evaluation) and teacher deals do not meet. -/
def Settings.trainSeed (s : Settings) : Nat := s.seed
def Settings.freshSeed (s : Settings) : Nat := s.seed + 500000
def Settings.teacherSeed (s : Settings) : Nat := s.seed + 250000

def Settings.json (s : Settings) : Json :=
  let obj (xs : Array (String × Nat)) : Json := Json.mkObj (xs.toList.map fun (l, n) => (l, Lean.toJson n))
  Json.mkObj [("leagues", Lean.toJson s.leagues), ("games", Lean.toJson s.games),
    ("budgets", Json.mkObj (s.budgets.toList.map fun (l, bs) => (l, Lean.toJson bs))),
    ("deals", obj s.deals), ("fresh_deals", obj s.freshDeals), ("teacher_deals", obj s.teacherDeals),
    ("seed", Lean.toJson s.seed), ("generations", Lean.toJson s.generations),
    ("children", Lean.toJson s.children), ("significance", Lean.toJson s.significance), ("held_out_every", Lean.toJson s.heldOut),
    ("max_positions", Lean.toJson s.maxPositions), ("max_leaves", Lean.toJson s.fit.maxLeaves)]

/-- The configuration of a match of league `l` on `deals` deals of seed `seed`. -/
def Settings.config (s : Settings) (l : String) (deals seed : Nat) : Config :=
  { leagues := #[l], games := s.games, deals, seed, parallel := s.parallel }

/-! ## Matches -/

/-- The duplicate match of a rule set against the house agent in league `l`. -/
def matchOf (memo : HouseMemo) (s : Settings) (l : String) (rs : RuleSet) (deals seed : Nat) : IO ArenaReport := do
  let stats ← Stats.new
  let name := "candidate"
  let house := memoHouseAgent memo
  let (_, r) ← runMatchReport (fun tally b p => rulesFactory name rs stats tally b p house) stats (pure ())
    (rulesHello name rs) (s.config l deals seed) l (house := house) (quiet := true)
  return r

def score (r : ArenaReport) : Float := ArenaReport.mean r.diffs

/-! ## Teachers -/

/-- The cards of the best value for the side of the seat to move, by the open-hand solver: the
declarer's card points with perfect play (the most for the declarer, the fewest for a
defender), or whether the declarer of a null game takes no trick. -/
def bestCards (st : PlayState) : CardSet := Id.run do
  let pos := Solver.Position.ofState st
  let legal := pos.legalMoves
  if legal.size ≤ 1 then return legal
  let vals := legal.toArray.map fun c => (c, solveValue (pos.play c))
  let forDeclarer := pos.toMove == pos.declarer
  let best := vals.foldl (fun b (_, v) => if forDeclarer then max b v else min b v) (if forDeclarer then 0 else 1000)
  return vals.foldl (fun acc (c, v) => if v == best then acc.insert c else acc) ∅

/--
The card play of the teacher deals: the house agent against itself in the play
league's set-ups of every game pattern, every decision with a choice (a good
card that is not every legal one) labelled by `bestCards`, at most
`maxPositions` (the first, in the order of the deals).
-/
def teacherPlays (memo : HouseMemo) (s : Settings) : IO (Array LabelledPlay) := do
  let n := lookupD s.teacherDeals "play" 16
  let mut jobs : Array (Nat × Pattern × Deal) := #[]
  let mut i := 0
  for gname in s.games do
    i := i + 1
    let some p := patternOf? gname | continue
    let base := s.teacherSeed + 1000 * i
    let mut g := Rng.ofSeed base
    for d in [0:n] do
      let (deal, g') := Deal.random g
      g := g'
      jobs := jobs.push (base + d, p, deal)
  let playOne (job : Nat × Pattern × Deal) : IO (Array LabelledPlay) := do
    let (dealSeed, p, deal) := job
    let agents : Vector Agent 3 := #v[← memoHouseAgent memo (dealSeed * 7), ← memoHouseAgent memo (dealSeed * 7 + 1),
      ← memoHouseAgent memo (dealSeed * 7 + 2)]
    let seen ← IO.mkRef (#[] : Array (Ctx × PlayState))
    let _ ← playSetup agents (setupFor p deal) (watch := fun st pv => seen.modify (·.push (playCtx pv, st)))
    let (held, test) := Distill.heldOutOf s.heldOut (dealSeed * 7)
    -- the solver's labels, in a task per decision
    let tasks := (← seen.get).map fun (x, st) => Task.spawn fun _ => (x, bestCards st)
    return tasks.filterMap fun t =>
      let (x, good) := t.get
      if x.legal.size ≤ 1 || good == x.legal then none
      else some { ctx := x, good, heldOut := held, test }
  let mut out := #[]
  for k in [0:(jobs.size + s.parallel - 1) / max 1 s.parallel] do
    let batch := jobs.extract (k * s.parallel) ((k + 1) * s.parallel)
    let tasks ← batch.mapM fun j => IO.asTask (playOne j)
    for t in tasks do out := out ++ (← IO.ofExcept t.get)
  return out.extract 0 s.maxPositions

/-- The decisions of the house agent in the bidding league on the teacher deals. -/
def teacherBidding (memo : HouseMemo) (s : Settings) :
    IO (Array GameSample × Array HandSample × Array DiscardSample) := do
  let log ← Distill.Log.new
  let stats ← Stats.new
  let house := memoHouseAgent memo
  let e ← Distill.houseEngine
  let _ ← runMatchReport (fun _ b p => Distill.record log b p s.heldOut house) stats (pure ()) e.hello
    (s.config "bidding" (lookupD s.teacherDeals "bidding" 48) s.teacherSeed) "bidding" (house := house) (quiet := true)
  let cap := s.maxPositions
  return (Distill.sorted (← log.game.get) cap, Distill.sorted (← log.hand.get) cap,
    Distill.sorted (← log.discard.get) cap)

/-- The induced curves of the teachers. The `hand` and `discard` rules see the game the `game`
rules choose, so they are fitted per `game` rule list (`handFor`, `discardFor`). -/
structure Teacher where
  play : Option (Problem SetE × Array Distill.Point) := none
  game : Option (Problem GameAct × Array Distill.Point) := none
  hands : Array HandSample := #[]
  discards : Array DiscardSample := #[]
  fit : Distill.Config := {}

instance : Inhabited Teacher := ⟨{}⟩

/-- The points a seed is chosen from: the induced curve and every default alone. -/
def seedPoints {α : Type} [Inhabited α] (p : Problem α) (cfg : Distill.Config) (optional : Bool) :
    Problem α × Array Distill.Point :=
  (p, Distill.curve p cfg optional ++ defaultPoints p)

def Teacher.handFor (t : Teacher) (game : Option (RuleList GameAct)) : Problem HandAct × Array Distill.Point :=
  seedPoints (handProblem game t.hands) t.fit true

def Teacher.discardFor (t : Teacher) (game : Option (RuleList GameAct)) : Problem SetE × Array Distill.Point :=
  seedPoints (discardProblem game t.discards) t.fit true

/-- The rule list of a point of a curve (`none`: no rules of the section). -/
def rulesOf {α : Type} [Inhabited α] (p : Problem α) (pt : Distill.Point) : Option (RuleList α) :=
  pt.list.map (·.toRules p)

/-- A curve as JSON: per point its bits and agreement with the teacher on the validation and
test deals. -/
def curveJson {α : Type} (p : Problem α) (pts : Array Distill.Point) : Json :=
  let n := sizes p
  Json.mkObj [("samples", Json.mkObj [("train", Lean.toJson n.total), ("valid", Lean.toJson (n.valid.foldl (· + ·) 0)),
      ("test", Lean.toJson (n.test.foldl (· + ·) 0))]),
    ("curve", Json.arr (pts.map fun pt => Json.mkObj [("leaves", Lean.toJson pt.leaves), ("bits", Lean.toJson pt.bits),
      ("valid", Lean.toJson (League.Distill.round4 (pt.agreement p))), ("test", Lean.toJson (League.Distill.round4 (pt.testAgreement p)))]))]

/-! ## Seeds -/

/-- The bidding sections within `bits` (the bidding league's bits: `game`, `hand`, `discard` and
the 2 bits of whether the last two are there) from the curves: the `game` rules that agree best
with the teacher within `bits / share`, then the best `discard` and `hand` rules within what is
left. -/
def biddingSeed (t : Teacher) (bits share : Nat) : Option RuleSet := do
  let (gp, gc) ← t.game
  if bits < 2 then none
  let gpt ← bestWithin gp gc ((bits - 2) / max 1 share)
  let game := rulesOf gp gpt
  let left := bits - 2 - gpt.bits
  let (dp, dc) := t.discardFor game
  let dpt ← bestWithin dp dc left
  let left := left - dpt.bits
  let (hp, hc) := t.handFor game
  let hpt ← bestWithin hp hc left
  return { game, hand := rulesOf hp hpt, discard := rulesOf dp dpt }

/-- The play section within `bits` that agrees best with the solver. -/
def playSeed (t : Teacher) (bits : Nat) : Option (RuleList SetE) := do
  let (pp, pc) ← t.play
  let pt ← bestWithin pp pc bits
  rulesOf pp pt

/-- The induced seeds of budget `bits` in league `l`, with where they come from. -/
def inducedSeeds (t : Teacher) (l : String) (bits : Nat) : Array (String × RuleSet) := Id.run do
  let mut out : Array (String × RuleSet) := #[]
  match l with
  | "play" =>
    if let some play := playSeed t bits then out := out.push ("induced", { play := some play })
  | "bidding" =>
    for share in [1, 2] do
      if let some rs := biddingSeed t bits share then out := out.push (s!"induced (game rules within 1/{share})", rs)
  | _ =>
    -- the full league: 4 bits of the sections, the play section within a share of the rest
    for (num, den) in [(1, 4), (1, 2), (3, 4)] do
      if bits < 4 then continue
      let some play := playSeed t ((bits - 4) * num / den) | continue
      let used := ({ play := some play } : RuleSet).leagueBits "play"
      -- full = play + bidding + 2
      if bits < used + 2 then continue
      if let some rs := biddingSeed t (bits - used - 2) 1 then
        out := out.push (s!"induced (play rules within {num}/{den})", { rs with play := some play })
  return out.filter fun (_, rs) => fits rs l bits

/-! ## The search of one budget -/

structure Candidate where
  rs : RuleSet
  bits : Nat
  /-- The difference to the house agent per seat-game on every training deal. -/
  diffs : Array Float
  origin : String
deriving Inhabited

/-- The mean difference to the house agent per seat-game on the training deals. -/
def Candidate.score (c : Candidate) : Float := ArenaReport.mean c.diffs

/-- The mean of the differences `a − b` deal by deal, and its standard error (0 for fewer than
two deals): the paired comparison of two rule sets on the same deals, where only the deals on
which they decide differently count. -/
def pairedGain (a b : Array Float) : Float × Float :=
  let d := (a.zip b).map fun (x, y) => x - y
  (ArenaReport.mean d, if d.size < 2 then 0.0 else ArenaReport.stdError d)

/-- Does `a` improve on `b` by more than `z` standard errors of their paired difference? -/
def Candidate.improves (a b : Candidate) (z : Float) : Bool :=
  let (m, se) := pairedGain a.diffs b.diffs
  m > z * se + 1.0e-9

/-- Is `a` better than `b`: a higher score, or as high with fewer bits. -/
def Candidate.better (a b : Candidate) : Bool :=
  a.score > b.score + 1.0e-9 || ((a.score - b.score).abs ≤ 1.0e-9 && a.bits < b.bits)

structure SearchParams where
  generations : Nat := 24
  children : Nat := 4
  seed : Nat := 1
  /-- A mutant replaces the current rule set only if it is better by more than this many
  standard errors of their paired difference on the training deals (`Candidate.improves`). -/
  significance : Float := 1.0
deriving Inhabited

/-- The outcome of the search of a budget: the best rule set, its evaluations and the steps that
improved it (generation, score, bits). -/
structure SearchResult where
  best : Candidate
  evaluations : Nat
  steps : Array (Nat × Float × Nat)
deriving Inhabited

/-- A score that remembers the rule sets it has seen (by their canonical text). -/
def cachedScore (score : RuleSet → IO (Array Float)) : IO (RuleSet → IO (Array Float × Bool)) := do
  let cache ← IO.mkRef (Std.HashMap.emptyWithCapacity : Std.HashMap String (Array Float))
  return fun rs => do
    let k := rs.render
    if let some x := (← cache.get)[k]? then return (x, false)
    let x ← score rs
    cache.modify (·.insert k x)
    return (x, true)

/-- `xs` without repeats (by their canonical text), in order of first appearance: what is scored at
the same time must not contain a rule set twice, or whether its match is played or remembered
(`cachedScore`) would depend on the scheduling and `evaluations` would not be deterministic. -/
def dedupe (xs : Array RuleSet) : Array RuleSet := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for rs in xs do
    if !seen.contains rs.render then
      seen := seen.insert rs.render
      out := out.push rs
  return out

/-- The rule set of every budget: for each `(budget, candidate)` of the searches (in the order of
`budgets`), the index of the best candidate (`Candidate.better`: score, then fewer bits, then the
first) of all those with at most `budget` bits, so no budget's rule set is beaten by one that fits
it. -/
def selectWithin (found : Array (Nat × Candidate)) : Array Nat :=
  found.map fun (budget, _) => Id.run do
    let mut best : Option Nat := none
    for j in [0:found.size] do
      let c := found[j]!.2
      if c.bits ≤ budget && best.all fun i => c.better found[i]!.2 then best := some j
    return best.getD 0

/-- Score rule sets at the same time (each match is parallel over its deals as well). -/
def scoreAll (score : RuleSet → IO (Array Float × Bool)) (xs : Array RuleSet) : IO (Array (Array Float × Bool)) := do
  let tasks ← xs.mapM fun rs => IO.asTask (score rs)
  tasks.mapM fun t => IO.ofExcept t.get

/--
Search budget `bits` of league `l`: score the seeds that fit (at the same time),
start from the best (ties: fewer bits, then the first), then for every generation
score `children` mutants and keep the best of them if it improves on the current
rule set by more than `significance` standard errors of their paired difference
(`Candidate.improves`: the search does not chase the luck of a few deals), or
decides the same on every deal with no more bits; at last drop what does not
lower the score (`shrinks`). `score` must remember what it scored (`cachedScore`): its
second component says whether it played a match.
-/
def searchBudget (score : RuleSet → IO (Array Float × Bool)) (v : Vocab) (l : String) (bits : Nat)
    (seeds : Array (String × RuleSet)) (p : SearchParams) : IO (Option SearchResult) := do
  let seeds := seeds.filter fun (_, rs) => fits rs l bits
  if seeds.isEmpty then return none
  let scored ← scoreAll score (seeds.map (·.2))
  let mut evals := (scored.filter (·.2)).size
  let mut first : Option Candidate := none
  for ((origin, rs), (x, _)) in seeds.zip scored do
    let c := { rs, bits := rs.leagueBits l, diffs := x, origin }
    if first.all (c.better ·) then first := some c
  let some start := first | return none
  let mut cur := start
  let mut steps : Array (Nat × Float × Nat) := #[(0, cur.score, cur.bits)]
  let leagueIx := ((#["play", "bidding", "full"].findIdx? (· == l)).getD 3)
  let mut g := Rng.ofSeed (p.seed * 1000003 + bits * 7919 + leagueIx)
  for gen in [1:p.generations + 1] do
    let mut kids : Array RuleSet := #[]
    for _ in [0:p.children] do
      let (m, g') := mutant v l bits cur.rs g
      g := g'
      if let some m := m then kids := kids.push m
    kids := dedupe kids
    if kids.isEmpty then continue
    let xs ← scoreAll score kids
    evals := evals + (xs.filter (·.2)).size
    let mut best : Option Candidate := none
    for (rs, (x, _)) in kids.zip xs do
      let c := { rs, bits := rs.leagueBits l, diffs := x, origin := cur.origin }
      if best.all (c.better ·) then best := some c
    if let some b := best then
      if b.improves cur p.significance then
        steps := steps.push (gen, b.score, b.bits)
        cur := b
      -- the same decisions on every training deal (a rule that never fires) with no more bits
      else if b.diffs == cur.diffs && b.bits ≤ cur.bits then cur := b
  -- drop what does not help: rules, parts of conditions and optional sections, as long as the
  -- score does not go down (every round the best such shrink, ties: fewer bits, then the first).
  -- Not the significance test of the loop: that one guards against taking a change for luck, but
  -- a shrink is taken for free, and "not significantly worse" would let the score drift down by
  -- a standard error with every round; the score on the training deals must not fall at all.
  for _ in [0:cur.rs.nodes + 1] do
    let smaller := dedupe (shrinks l cur.rs)
    if smaller.isEmpty then break
    let xs ← scoreAll score smaller
    evals := evals + (xs.filter (·.2)).size
    let mut best : Option Candidate := none
    for (rs, (x, _)) in smaller.zip xs do
      let c := { rs, bits := rs.leagueBits l, diffs := x, origin := cur.origin }
      if c.score + 1.0e-9 ≥ cur.score && best.all (c.better ·) then best := some c
    let some b := best | break
    if b.better cur then steps := steps.push (p.generations + 1, b.score, b.bits)
    cur := b
  return some { best := cur, evaluations := evals, steps }

/-! ## A league -/

def meanErr (r : ArenaReport) : Json := League.meanErr r.diffs

/-- The text of a rule set of the frontier, with a header saying where it comes from. -/
def skrText (l : String) (budget : Nat) (s : Settings) (c : Candidate) (fresh : ArenaReport) : String :=
  let num (x : Float) : String := (Lean.toJson (round2 x)).compress
  s!"; author: skat-league frontier\n" ++
  s!"; source: the strongest rule set found within {budget} bits of the {l} league (seed {s.seed}, from the " ++
  s!"{c.origin} seed): {num (score fresh)} ± {num (ArenaReport.stdError fresh.diffs)} per seat-game " ++
  s!"against the house agent on {fresh.diffs.size} fresh deals\n" ++ c.rs.render

/-- The file of the rule set of budget `bits` of league `l`. -/
def fileName (l : String) (bits : Nat) : String := s!"{l}-{bits}.skr"

/--
Search the frontier of league `l`: the teachers, then every budget in turn
(each seeded with the best of the budget below), then the final evaluation on
fresh deals of every budget's rule set and of the landmarks (the classic rule
sets). `write` gets the file name and text of every rule set found, `progress`
the results of the league so far (after every budget).
-/
def searchLeague (memo : HouseMemo) (s : Settings) (l : String) (landmarks : Array (String × RuleSet))
    (write : String → String → IO Unit := fun _ _ => pure ()) (progress : Json → IO Unit := fun _ => pure ()) :
    IO Json := do
  let t0 ← IO.monoMsNow
  let needPlay := l != "bidding"
  let needBids := l != "play"
  let plays ← if needPlay then teacherPlays memo s else pure #[]
  let (games, hands, discards) ← if needBids then teacherBidding memo s else pure (#[], #[], #[])
  let playFit := if needPlay then some (seedPoints (labelledPlayProblem plays) s.fit false) else none
  let gameFit := if needBids then some (seedPoints (gameProblem games) s.fit false) else none
  let teacher : Teacher := { play := playFit, game := gameFit, hands, discards, fit := s.fit }
  let t1 ← IO.monoMsNow
  IO.eprintln s!"  {l} league: teachers ready ({plays.size} card decisions, {games.size} bidding decisions)"
  -- the induced curves (without the defaults alone)
  let induced {α : Type} (x : Option (Problem α × Array Distill.Point)) : List Json :=
    match x with
    | some (p, c) => [curveJson p (c.extract 0 (c.size - p.actions.size))]
    | none => []
  let teacherJson := Json.mkObj ((induced playFit).map ("play", ·) ++ (induced gameFit).map ("game", ·))
  let trainDeals := lookupD s.deals l 8
  let freshDeals := lookupD s.freshDeals l 24
  let sc ← cachedScore fun rs => do return (← matchOf memo s l rs trainDeals s.trainSeed).diffs
  -- the rules of the induced rule lists, to insert whole
  let listsOf {α : Type} [Inhabited α] (x : Option (Problem α × Array Distill.Point)) : Array (RuleList α) :=
    match x with
    | some (p, pts) => pts.filterMap (rulesOf p)
    | none => #[]
  let vocab : Vocab := { playRules := rulesOfLists SetE.render (listsOf playFit)
                         gameRules := rulesOfLists (nameOf gameActs) (listsOf gameFit) }
  let marks := landmarks.filterMap fun (n, rs) =>
    let rs := restrictTo rs l
    if entersLeague rs l then some (n, rs) else none
  let mut found : Array (Nat × SearchResult) := #[]
  let mut prev : Option Candidate := none
  let mut out : Array Json := #[]
  let budgets := lookupD s.budgets l #[]
  for bits in budgets do
    let seeds := inducedSeeds teacher l bits ++ (marks.map fun (n, rs) => (n, rs)) ++
      (match prev with | some c => #[(c.origin, c.rs)] | none => #[])
    let some r ← searchBudget sc vocab l bits seeds
        { generations := s.generations, children := s.children, seed := s.seed, significance := s.significance }
      | IO.eprintln s!"  {l} league, {bits} bits: no rule set fits"; continue
    IO.eprintln s!"  {l} league, {bits} bits: {r.best.bits} bits, {(Lean.toJson (round2 r.best.score)).compress} on the training deals \
      ({r.evaluations} matches, from {r.best.origin})"
    found := found.push (bits, r)
    prev := some r.best
    out := out.push (Json.mkObj [("budget", Lean.toJson bits), ("bits", Lean.toJson r.best.bits),
      ("rules", Lean.toJson r.best.rs.ruleCount), ("origin", Json.str r.best.origin),
      ("train", Lean.toJson (round2 r.best.score)), ("evaluations", Lean.toJson r.evaluations),
      ("steps", Json.arr (r.steps.map fun (gen, x, b) => Json.arr #[Lean.toJson gen, Lean.toJson (round2 x), Lean.toJson b]))])
    progress (Json.mkObj [("budgets", Json.arr out)])
  let t2 ← IO.monoMsNow
  -- the rule set of every budget: the best found within it, by any budget's search
  let pick := selectWithin (found.map fun (b, r) => (b, r.best))
  let chosen := pick.map fun j => found[j]!.2.best
  -- the final evaluation on fresh deals, every distinct rule set at the same time
  let evalFresh (rs : RuleSet) : IO ArenaReport := matchOf memo s l rs freshDeals s.freshSeed
  let distinct := dedupe (chosen.map (·.rs) ++ marks.map (·.2))
  let tasks ← distinct.mapM fun rs => IO.asTask (evalFresh rs)
  let reports ← tasks.mapM fun t => IO.ofExcept t.get
  let freshOf (rs : RuleSet) : ArenaReport := reports[(distinct.findIdx? (·.render == rs.render)).getD 0]!
  let mut budgetsJson : Array Json := #[]
  for i in [0:found.size] do
    let (bits, _) := found[i]!
    let c := chosen[i]!
    let fresh := freshOf c.rs
    let text := skrText l bits s c fresh
    let file := fileName l bits
    write file text
    -- the search of the budget (evaluations, steps), the rule set selected for it
    let entry := out[i]!.setObjVal! "bits" (Lean.toJson c.bits) |>.setObjVal! "rules" (Lean.toJson c.rs.ruleCount)
      |>.setObjVal! "origin" (Json.str c.origin) |>.setObjVal! "train" (Lean.toJson (round2 c.score))
      |>.setObjVal! "found_at" (Lean.toJson found[pick[i]!]!.1)
    budgetsJson := budgetsJson.push ((entry.setObjVal! "fresh" (meanErr fresh)).setObjVal! "file" (Json.str file)
      |>.setObjVal! "text" (Json.str text))
  let trainOf (rs : RuleSet) : IO Float := do return ArenaReport.mean (← sc rs).1
  let mut marksJson : Array Json := #[]
  for k in [0:marks.size] do
    let (n, rs) := marks[k]!
    marksJson := marksJson.push (Json.mkObj [("name", Json.str n), ("bits", Lean.toJson (rs.leagueBits l)),
      ("rules", Lean.toJson rs.ruleCount), ("train", Lean.toJson (round2 (← trainOf rs))),
      ("fresh", meanErr (freshOf rs))])
  let t3 ← IO.monoMsNow
  return Json.mkObj [("teacher", teacherJson), ("budgets", Json.arr budgetsJson), ("landmarks", Json.arr marksJson),
    ("seconds", Json.mkObj [("teacher", Lean.toJson ((t1 - t0) / 1000)), ("search", Lean.toJson ((t2 - t1) / 1000)),
      ("fresh", Lean.toJson ((t3 - t2) / 1000))])]

/-! ## Markdown -/

private def fmtJ (j : Json) : String :=
  match j with
  | .null => "–"
  | .str s => s
  | .num n => toString n
  | j => j.compress

private def diffMd (j : Json) : String :=
  if j == .null then "–" else s!"{fmtJ (j.getObjValD "mean")} ± {fmtJ (j.getObjValD "stderr")}"

/-- The results of `frontier` as Markdown: per league every budget's rule set and the landmarks,
with their differences to the house agent on the training and the fresh deals; every cell
as text (`Distill.mdEsc`). -/
def markdown (res : Json) : String := Id.run do
  let mut out := "## The searched frontier\n"
  let leagues := match res.getObjValD "leagues" with | .obj kvs => kvs.toList | _ => []
  for (l, lg) in leagues do
    let mut rows : Array (List String) := #[]
    for b in match lg.getObjValD "budgets" with | .arr xs => xs | _ => #[] do
      rows := rows.push [s!"≤ {fmtJ (b.getObjValD "budget")}", fmtJ (b.getObjValD "bits"), fmtJ (b.getObjValD "rules"),
        fmtJ (b.getObjValD "origin"), fmtJ (b.getObjValD "train"), diffMd (b.getObjValD "fresh")]
    for m in match lg.getObjValD "landmarks" with | .arr xs => xs | _ => #[] do
      rows := rows.push [fmtJ (m.getObjValD "name"), fmtJ (m.getObjValD "bits"), fmtJ (m.getObjValD "rules"),
        "landmark", fmtJ (m.getObjValD "train"), diffMd (m.getObjValD "fresh")]
    let header := ["Budget", "Bits", "Rules", "From", "Δ/game, training deals", "Δ/game, fresh deals"]
    let row (cells : List String) : String := "| " ++ " | ".intercalate cells ++ " |"
    out := out ++ s!"\n### {Distill.mdEsc l} league\n\n" ++
      "\n".intercalate ([row header, row (header.map fun _ => "---")] ++
        rows.toList.map fun r => row (r.map Distill.mdEsc)) ++ "\n"
  return out

/-! ## Checking results

The site takes a frontier only after checking it: every rule set must parse
within the bounds of a rule file, enter its league and have the bits the
results say, within its budget; the numbers must be numbers. What fails is
left out.
-/

private def get (j : Json) (path : List String) : Json :=
  path.foldl (fun j k => (j.getObjVal? k).toOption.getD .null) j

private def arrOf (j : Json) : Array Json := match j with | .arr xs => xs | _ => #[]

private def num? (j : Json) : Option Float := match j with
  | .num n => some n.toFloat
  | _ => none

private def nat? (j : Json) : Option Nat := match j with
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
  | _ => none

/-- A difference to the house agent as the results give it, if it is one. -/
private def checkedDiff (j : Json) : Option Json := do
  let m ← num? (get j ["mean"])
  let se ← num? (get j ["stderr"])
  let n ← nat? (get j ["n"])
  return Json.mkObj [("mean", Lean.toJson m), ("stderr", Lean.toJson se), ("n", Lean.toJson n)]

/-- A budget of the results, checked: its text parses, enters the league, has the bits it says
and fits its budget. Only what the site shows is kept. -/
def checkedBudget (l : String) (b : Json) : Option Json := do
  let budget ← nat? (get b ["budget"])
  let bits ← nat? (get b ["bits"])
  let .str text := get b ["text"] | none
  let rs ← (RuleSet.parse text).toOption
  if !(entersLeague rs l) || rs.leagueBits l != bits || bits > budget then none
  let fresh ← checkedDiff (get b ["fresh"])
  let train := (num? (get b ["train"])).map Lean.toJson |>.getD .null
  let file := match get b ["file"] with
    | .str f => if f == fileName l budget then Json.str f else .null
    | _ => .null
  return Json.mkObj [("budget", Lean.toJson budget), ("bits", Lean.toJson bits), ("rules", Lean.toJson rs.ruleCount),
    ("train", train), ("fresh", fresh), ("file", file), ("text", Json.str text),
    ("found_at", (nat? (get b ["found_at"])).map Lean.toJson |>.getD .null)]

def checkedLandmark (j : Json) : Option Json := do
  let .str name := get j ["name"] | none
  let bits ← nat? (get j ["bits"])
  let fresh ← checkedDiff (get j ["fresh"])
  return Json.mkObj [("name", Json.str name), ("bits", Lean.toJson bits), ("fresh", fresh),
    ("train", (num? (get j ["train"])).map Lean.toJson |>.getD .null)]

/-- A UTC time as `skat-league` writes it (`2026-12-31T12:57:00Z`), else `null`. -/
def checkedDate (j : Json) : Json :=
  match j with
  | .str d =>
    let ok := d.length == 20 && (d.toList.zipIdx.all fun (c, i) =>
      if i == 4 || i == 7 then c == '-' else if i == 10 then c == 'T' else if i == 13 || i == 16 then c == ':'
      else if i == 19 then c == 'Z' else c.isDigit)
    if ok then j else .null
  | _ => .null

/-- A commit as a hexadecimal hash of at most 64 digits (empty if unknown), else `null`. -/
def checkedCommit (j : Json) : Json :=
  match j with
  | .str c => if c.length ≤ 64 && c.all (fun x => x.isDigit || ('a' ≤ x && x ≤ 'f')) then j else .null
  | _ => .null

/-- A count per league as the configuration gives it: of the leagues of the site, natural numbers. -/
def checkedPerLeague (j : Json) : Json :=
  Json.mkObj (["play", "bidding", "full"].filterMap fun l => (nat? (get j [l])).map fun n => (l, Lean.toJson n))

/-- The configuration of the results, of what the site shows: natural numbers only. -/
def checkedConfig (cfg : Json) : Json :=
  let n (k : String) : Json := (nat? (get cfg [k])).map Lean.toJson |>.getD .null
  Json.mkObj [("seed", n "seed"), ("deals", checkedPerLeague (get cfg ["deals"])),
    ("fresh_deals", checkedPerLeague (get cfg ["fresh_deals"])), ("generations", n "generations"),
    ("children", n "children")]

/-- The results of `skat-league frontier` as the published results keep them: checked
(`checkedBudget`), and only what the site shows. `none` if they are not results of
`frontier`. -/
def checked (j : Json) : Option Json := do
  if get j ["kind"] != .str "frontier" then none
  let leagues := ["play", "bidding", "full"].filterMap fun l =>
    let lg := get j ["leagues", l]
    if lg == .null then none else
    some (l, Json.mkObj [("budgets", Json.arr ((arrOf (get lg ["budgets"])).filterMap (checkedBudget l))),
      ("landmarks", Json.arr ((arrOf (get lg ["landmarks"])).filterMap checkedLandmark))])
  return Json.mkObj [("kind", Json.str "frontier"), ("date", checkedDate (get j ["date"])),
    ("commit", checkedCommit (get j ["commit"])), ("config", checkedConfig (get j ["config"])),
    ("leagues", Json.mkObj leagues)]

end Skat.League.Frontier
