import Skat.League.Tournament
import Skat.RuleSet.Distill

/-!
# Behavioural complexity of any engine

An engine is a black box that speaks protocol v1, so its complexity cannot be
read off its code. Instead it is measured by how large a rule set must be to
imitate it (`docs/rules.md`, *Behavioural complexity*):

1. **Collect** its decisions: the engine plays a match league against the house
   agent on fixed duplicate deals (the deals of `runMatchWith` for the seed),
   and every decision the league asks of it is recorded with what its seat
   could see: bids and holds and the declaration (`game` rules), the hand game
   (`hand`), the discard (`discard`) and the card play (`play`). Every fourth
   deal is held out: every other of those validates, the rest test.
2. **Fit** decision trees of growing size over conditions and actions of the
   rule language to the decisions of the other deals, per section
   (`Skat.RuleSet.Distill`); every tree is a rule list with exact bits.
3. **Measure**: the engine's complexity at agreement level `q` is the number of
   bits the league charges (`RuleSet.leagueBits`) for the rule set made of, per
   section, the rule list with the fewest bits that agrees with the engine on at
   least the share `q` of the decisions of the validation deals; its agreement
   on the test deals, which play no part in the choice, is reported with a 95%
   interval.
4. **Play** the distilled rule set at the primary level in the same league on
   the same deals: its difference to the house agent next to the engine's says
   how much of the engine's strength the imitation keeps.

The measure is behavioural (what the engine does on the positions it meets,
within the vocabulary), not a property of its code; for a rule set whose rules
the vocabulary of the imitation can express it comes close to its exact bits.
-/

namespace Skat.League.Distill

open Lean (Json)
open Skat.RuleSet Skat.RuleSet.Distill

/-- Agreement levels; the first is the primary one (the charts and the distilled rule set's
games). -/
def levels : Array Float := #[0.9, 0.95]

/-- The most leaves of a tree `--max-leaves` takes: the bound of rules of a rule list
(`RuleSet.Limits`). -/
def maxLeavesBound : Nat := ({} : Skat.RuleSet.Limits).maxRules

def levelKey (q : Float) : String := toString (q * 100.0).round.toUInt64

structure Settings where
  leagues : Array String := #["play", "bidding", "full"]
  games : Array String := #["suit", "grand", "null"]
  /-- Deals per league: per game pattern in the play league, in total in the others. The bidding
  and full leagues have one hand game and discard decision per game won in the auction, so they
  get more deals: 48 cost an engine about as long as the play league's 8 per pattern take with
  its many card decisions (a few minutes with 4 deals at a time); twice the 24 of before narrow
  the intervals of those sections by about √2. -/
  deals : Array (String × Nat) := #[("play", 8), ("bidding", 48), ("full", 48)]
  seed : Nat := 1
  parallel : Nat := 1
  /-- Every `heldOut`-th deal is held out; of those, every other is of the test, the rest
  validate. -/
  heldOut : Nat := 4
  /-- The most decisions per section and league (the first, in the order of the deals). -/
  maxPositions : Nat := 4000
  fit : Distill.Config := {}
  /-- Play the distilled rule sets (their difference to the house agent). -/
  play : Bool := true
deriving Inhabited

def Settings.json (s : Settings) : Json :=
  Json.mkObj [("leagues", Lean.toJson s.leagues), ("games", Lean.toJson s.games),
    ("deals", Json.mkObj (s.deals.toList.map fun (l, n) => (l, Lean.toJson n))),
    ("seed", Lean.toJson s.seed), ("held_out_every", Lean.toJson s.heldOut),
    ("held_out", Json.str "every other held-out deal is of the test, the rest validate"),
    ("max_positions", Lean.toJson s.maxPositions), ("max_leaves", Lean.toJson s.fit.maxLeaves),
    ("min_rows", Lean.toJson s.fit.minRows),
    ("levels", Lean.toJson (levels.map levelKey)), ("primary", Json.str (levelKey levels[0]!))]

def Settings.config (s : Settings) (league : String) : Config :=
  { leagues := #[league], games := s.games, deals := ((s.deals.find? (·.1 == league)).map (·.2)).getD 8, seed := s.seed
    parallel := s.parallel }

/-! ## Collecting decisions -/

/-- The seat's seed in a duplicate deal, the agent made with it (several per seed), the decision. -/
abbrev Key := Nat × Nat × Nat

def keyLt (a b : Key) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

/-- The decisions of an engine in a match league. -/
structure Log where
  game : IO.Ref (Array (Key × GameSample))
  hand : IO.Ref (Array (Key × HandSample))
  discard : IO.Ref (Array (Key × DiscardSample))
  play : IO.Ref (Array (Key × PlaySample))
  /-- Agents made so far per seed. -/
  made : IO.Ref (Std.HashMap Nat Nat)

def Log.new : IO Log := do
  return { game := ← IO.mkRef #[], hand := ← IO.mkRef #[], discard := ← IO.mkRef #[],
           play := ← IO.mkRef #[], made := ← IO.mkRef {} }

/-- Is the deal of a seat's seed held out, and for the test (the other held-out deals validate)? -/
def heldOutOf (heldOut seed : Nat) : Bool × Bool :=
  let d := seed / 7
  let held := heldOut > 0 && d % heldOut == heldOut - 1
  (held, held && (d / heldOut) % 2 == 1)

/--
Agents of `f` whose decisions go to `log`: those of the auction, the skat and
the declaration with `bidding`, the card play with `play` (the decisions the
league asks of the engine; the others are the house agent's). The deal of a
seat's seed `s` is `s / 7` (`duplicateDeal`); every `heldOut`-th is held out, every other of
those for the test (`heldOutOf`).
-/
def record (log : Log) (bidding play : Bool) (heldOut : Nat) (f : AgentFactory) : AgentFactory := fun seed => do
  let a ← f seed
  let made ← log.made.modifyGet fun m => let k := m.getD seed 0; (k, m.insert seed (k + 1))
  let counter ← IO.mkRef 0
  let next : IO Key := do return (seed, made, ← counter.modifyGet fun n => (n, n + 1))
  let (held, test) := heldOutOf heldOut seed
  let dealt ← IO.mkRef (∅ : CardSet)
  let pendingHand ← IO.mkRef (none : Option (Key × CardSet × Nat × Bool × Bool))
  let pendingDiscard ← IO.mkRef (none : Option (Key × CardSet × Nat × Bool × CardSet × CardSet))
  let fh (v : AuctionView) : Bool := v.seat == 0
  return { a with
    newDeal := fun s h => do
      dealt.set h
      pendingHand.set none
      pendingDiscard.set none
      a.newDeal s h
    bid := fun v m => do
      let r ← a.bid v m
      if bidding then
        let k ← next
        log.game.modify (·.push (k, { cards := v.hand, bid := m, forehand := fh v, auction := true
                                      bids := r.isSome, heldOut := held, test }))
      return r
    hold := fun v m => do
      let r ← a.hold v m
      if bidding then
        let k ← next
        log.game.modify (·.push (k, { cards := v.hand, bid := m, forehand := fh v, auction := true
                                      bids := r, heldOut := held, test }))
      return r
    playHand := fun v b => do
      let r ← a.playHand v b
      if bidding then pendingHand.set (some (← next, v.hand, b, fh v, r))
      return r
    discard := fun v twelve b => do
      let d ← a.discard v twelve b
      if bidding then pendingDiscard.set (some (← next, twelve, b, fh v, twelve.diff (← dealt.get), d))
      return d
    declare := fun v b hand => do
      let c ← a.declare v b hand
      if bidding then
        let k ← next
        let decl : GameSample := match ← pendingDiscard.get with
          | some (_, twelve, _, _, skat, _) =>
            { cards := twelve, bid := b, forehand := fh v, skat, auction := false, kind := c.kind, heldOut := held, test }
          | none => { cards := v.hand, bid := b, forehand := fh v, auction := false, hand := true
                      kind := c.kind, heldOut := held, test }
        log.game.modify (·.push (k, decl))
        if let some (k, cards, bid, forehand, plays) := ← pendingHand.get then
          log.hand.modify (·.push (k, { cards, bid, forehand, plays, heldOut := held, test }))
        if let some (k, twelve, bid, forehand, skat, away) := ← pendingDiscard.get then
          if away.size == 2 && away.subset twelve then
            log.discard.modify (·.push (k, { contract := { c with hand := false }, twelve, bid, forehand, skat
                                             away, heldOut := held, test }))
        pendingHand.set none
        pendingDiscard.set none
      return c
    play := fun v => do
      let c ← a.play v
      if play then
        let k ← next
        log.play.modify (·.push (k, { ctx := playCtx v, card := c, heldOut := held, test }))
      return c }

/-- The samples of a log in the order of their keys, at most `cap`. -/
def sorted {α : Type} (xs : Array (Key × α)) (cap : Nat) : Array α :=
  ((xs.qsort fun a b => keyLt a.1 b.1).extract 0 cap).map (·.2)

/-! ## Fitting -/

def round4 (x : Float) : Float := (x * 10000.0).round / 10000.0

/-- The fit of one section: the curve, and per level the point chosen. -/
structure Fit (α : Type) where
  problem : Problem α
  curve : Array Distill.Point
  chosen : Array (Option (Distill.Point × Bool))

instance {α : Type} [Inhabited α] : Inhabited (Fit α) := ⟨{ problem := default, curve := #[], chosen := #[] }⟩

def fitSection {α : Type} [Inhabited α] (p : Problem α) (cfg : Distill.Config) (optional : Bool) : Fit α :=
  let curve := Distill.curve p cfg optional
  { problem := p, curve, chosen := levels.map (atLevel p curve) }

/-- The rule list chosen at level `k` (`none`: no rules of the section). -/
def Fit.rules {α : Type} [Inhabited α] (f : Fit α) (k : Nat) : Option (RuleList α) :=
  (f.chosen[k]!).bind fun (pt, _) => pt.list.map (·.toRules f.problem)

def Fit.reached {α : Type} (f : Fit α) (k : Nat) : Bool := (f.chosen[k]!).any (·.2)

/-- A point: its size, and its agreement on the training deals (`train`), on the validation
deals that choose the point of a level (`valid`) and on the test deals (`test`, with its 95%
interval `test_ci`, `null` for a section without decisions; by kind of decision in `by_kind`). -/
def pointJson {α : Type} (p : Problem α) (pt : Distill.Point) : Json :=
  let byKind : List (String × Json) := if p.kinds.size ≤ 1 then [] else
    [("by_kind", Json.mkObj ((p.kinds.zip (shares p pt.agreeing .test)).toList.map fun (k, x) =>
      (k, match x with | some a => Lean.toJson (round4 a) | none => .null)))]
  let ci : Json := match intervalOf p pt.agreeing .test with
    | some (lo, hi) => Lean.toJson #[round4 lo, round4 hi]
    | none => .null
  Json.mkObj ([("leaves", Lean.toJson pt.leaves), ("rules", Lean.toJson pt.rules), ("bits", Lean.toJson pt.bits),
    ("train", Lean.toJson (round4 (pt.trainShare p))), ("valid", Lean.toJson (round4 (pt.agreement p))),
    ("test", Lean.toJson (round4 (pt.testAgreement p))),
    ("test_ci", ci)] ++ byKind)

/-- The fit as JSON; the point of level `k` from `byLevel[k]` if given (a section fitted once
per level: the curve is that of the primary level). -/
def Fit.json {α : Type} (f : Fit α) (byLevel : Array (Fit α) := #[]) : Json :=
  let n := sizes f.problem
  let samples := if f.problem.kinds.size ≤ 1 then
      Json.mkObj [("train", Lean.toJson n.total), ("valid", Lean.toJson (n.valid.foldl (· + ·) 0)),
        ("test", Lean.toJson (n.test.foldl (· + ·) 0))]
    else Json.mkObj ((f.problem.kinds.zipIdx.toList.map fun (k, i) =>
      (k, Json.mkObj [("train", Lean.toJson n.train[i]!), ("valid", Lean.toJson n.valid[i]!),
        ("test", Lean.toJson n.test[i]!)])))
  Json.mkObj [("samples", samples),
    ("curve", Json.arr (f.curve.map (pointJson f.problem))),
    ("levels", Json.mkObj ((List.range levels.size).map fun k =>
      let g := byLevel[k]?.getD f
      (levelKey levels[k]!, match g.chosen[k]! with
        | some (pt, ok) => (pointJson g.problem pt).setObjVal! "reached" (Json.bool ok)
        | none => .null)))]

/-- The sections a league asks for. -/
def sectionsOf (league : String) : Array String :=
  match league with
  | "play" => #["play"]
  | "bidding" => #["game", "hand", "discard"]
  | _ => #["game", "hand", "discard", "play"]

/-- The fits of the sections of a league, and the rule set of every level. -/
structure LeagueFit where
  sections : List (String × Json)
  ruleSets : Array RuleSet
  reached : Array Bool

def fitLeague (league : String) (log : Log) (s : Settings) : IO LeagueFit := do
  let secs := sectionsOf league
  let cap := s.maxPositions
  let game := fitSection (gameProblem (sorted (← log.game.get) cap)) s.fit false
  -- the hand and discard rules see the game the game rules declare (on the ten cards, on the
  -- twelve): fitted for those of every level
  let hands := sorted (← log.hand.get) cap
  let handAt := (List.range levels.size).toArray.map fun k => fitSection (handProblem (game.rules k) hands) s.fit true
  let hand := handAt[0]!
  let discards := sorted (← log.discard.get) cap
  let discardAt := (List.range levels.size).toArray.map fun k =>
    fitSection (discardProblem (game.rules k) discards) s.fit true
  let discard := discardAt[0]!
  let play := fitSection (playProblem (sorted (← log.play.get) cap)) s.fit false
  let bids := secs.contains "game"
  let plays := secs.contains "play"
  let ruleSets := (List.range levels.size).toArray.map fun k =>
    ({ game := if bids then game.rules k else none, hand := if bids then handAt[k]!.rules k else none
       discard := if bids then discardAt[k]!.rules k else none, play := if plays then play.rules k else none } : RuleSet)
  let reached := (List.range levels.size).toArray.map fun k =>
    (!bids || (game.reached k && handAt[k]!.reached k && discardAt[k]!.reached k)) && (!plays || play.reached k)
  let sections := (if bids then [("game", game.json), ("hand", hand.json handAt), ("discard", discard.json discardAt)] else []) ++
    (if plays then [("play", play.json)] else [])
  return { sections, ruleSets, reached }

/-! ## An engine -/

/-- What `distill` needs of an engine: its handshake and its agents in a league. -/
structure Engine where
  name : String
  /-- `program`, `rules` or `house`. -/
  kind : String
  hello : Hello
  stats : Stats
  /-- Its agents, given the counters of the league, whether it bids and whether it plays. -/
  factory : Tally → Bool → Bool → AgentFactory
  /-- Stop what is left of it after a league. -/
  closeAll : IO Unit := pure ()

/-- A file name for the rule set distilled from `name`. -/
def fileStem (name : String) : String :=
  String.map (fun c => if c.isAlphanum || c == '-' || c == '_' || c == '.' then c else '-') name

/-- The text of a distilled rule set, with a header saying where it comes from. -/
def skrText (name league : String) (q : Float) (s : Settings) (rs : RuleSet) (reached : Bool) : String :=
  s!"; author: distilled from {name}\n" ++
  s!"; source: skat-league distill, {league} league, seed {s.seed}, " ++
  (if reached then s!"agreement at least {levelKey q}% on held-out deals\n"
   else s!"agreement {levelKey q}% not reached: the best within {s.fit.maxLeaves} rules per section\n") ++
  rs.render

/-- Text as a cell of a Markdown table that shows it as it is: no markup, no HTML, no line break,
no end of the cell (for strings of the results, which engines and rule files make). -/
def mdEsc (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '<' => "&lt;" | '>' => "&gt;" | '&' => "&amp;" | '\n' | '\r' => " "
    | '|' | '\\' | '`' | '*' | '_' | '[' | ']' | '#' | '!' | '~' => "\\" ++ c.toString
    | c => c.toString) ""

def diffJson (res : Json) : Json := (res.getObjValD "diff")

/--
Distill an engine in every league of `s` it can enter: collect, fit, and (with
`s.play`) play the rule set of the primary level. `skr` gets the rule sets
(name, league, level, text).
-/
def distill (e : Engine) (s : Settings) (skr : String → String → String → String → IO Unit := fun _ _ _ _ => pure ()) :
    IO Json := do
  let mut leagues : List (String × Json) := []
  for l in s.leagues do
    if !capableOf e.hello l then continue
    IO.eprintln s!"  {l} league: collecting the decisions of {e.name}"
    let cfg := s.config l
    let log ← Log.new
    let t0 ← IO.monoMsNow
    let res ← runMatchWith (fun tally b p => record log b p s.heldOut (e.factory tally b p)) e.stats e.closeAll
      e.hello cfg l
    let t1 ← IO.monoMsNow
    let fit ← fitLeague l log s
    let t2 ← IO.monoMsNow
    let mut lv : List (String × Json) := []
    for k in [0:levels.size] do
      let q := levels[k]!
      let rs := fit.ruleSets[k]!
      let text := skrText e.name l q s rs fit.reached[k]!
      skr e.name l (levelKey q) text
      let mut fields : List (String × Json) := [("bits", Lean.toJson (rs.leagueBits l)),
        ("reached", Json.bool fit.reached[k]!), ("rules", Lean.toJson rs.ruleCount), ("text", Json.str text)]
      if k == 0 && s.play then
        let name := s!"{e.name} (distilled)"
        let stats ← Stats.new
        IO.eprintln s!"  {l} league: playing the rule set distilled from {e.name}"
        let r ← runMatchWith (fun tally b p => rulesFactory name rs stats tally b p) stats (pure ()) e.hello cfg l
        fields := fields ++ [("diff", diffJson r)]
      lv := lv ++ [(levelKey q, Json.mkObj fields)]
    let t3 ← IO.monoMsNow
    leagues := leagues ++ [(l, Json.mkObj [
      ("engine", Json.mkObj [("diff", diffJson res), ("invalid", res.getObjValD "invalid")]),
      ("sections", Json.mkObj fit.sections), ("levels", Json.mkObj lv),
      ("seconds", Json.mkObj [("collect", Lean.toJson ((t1 - t0) / 1000)), ("fit", Lean.toJson ((t2 - t1) / 1000)),
        ("play", Lean.toJson ((t3 - t2) / 1000))])])]
  return Json.mkObj [("name", Json.str e.name), ("kind", Json.str e.kind), ("leagues", Json.mkObj leagues)]

/-- The house agent as an engine: every capability and game type. -/
def houseEngine : IO Engine := do
  let games := #["suit", "grand", "null"]
  return { name := Tournament.houseName, kind := "house", stats := ← Stats.new
           hello := { protocol := Protocol.version, name := Tournament.houseName, capabilities := #["bidding", "play"]
                      games, patterns := games.filterMap Protocol.patternOf? }
           factory := fun _ _ _ => AI.houseAgent }

end Skat.League.Distill
