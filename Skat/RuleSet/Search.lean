import Std.Data.HashSet
import Skat.RuleSet.Distill
import Skat.RuleSet.Parse

/-!
# Searching the rule language: mutations within a budget of bits

The frontier of "complexity of the rule of thumb against strength"
(`docs/rules.md`, *The searched frontier*) is searched for: for a budget of
bits, the strongest rule set the league charges at most that many bits for.
This file is the pure part of the search: the mutations of a rule set, which
draw conditions and actions from the vocabulary of the imitation
(`Skat.RuleSet.Distill`), the check of a budget, and the choice of the points
of an induced curve that fit one. The scoring (duplicate matches against the
house agent) and the loop are in `Skat.League.Frontier`.

A mutation changes one section the league asks for:

* add a rule (a condition and an action of the vocabulary) anywhere, or remove one;
* swap two neighbouring rules;
* replace a rule's condition, add a condition to it (`and`), drop one of its
  conditions, or negate it;
* replace a rule's action, or the default;
* change a constant of a condition (a literal, by 1 or 2);
* insert a whole rule of the rule lists induced from the teacher;
* add or drop the optional `hand` and `discard` sections.

Everything is deterministic: the mutations draw from a seeded generator.
-/

namespace Skat.RuleSet.Search

open Skat.RuleSet.Distill

/-! ## Budgets -/

/-- The sections a league asks a rule set for. -/
def sectionsOf (league : String) : Array String :=
  match league with
  | "play" => #["play"]
  | "bidding" => #["game", "hand", "discard"]
  | _ => #["game", "hand", "discard", "play"]

/-- The rule set with only the sections league `l` asks for. -/
def restrictTo (rs : RuleSet) (league : String) : RuleSet :=
  let s := sectionsOf league
  { game := if s.contains "game" then rs.game else none
    hand := if s.contains "hand" then rs.hand else none
    discard := if s.contains "discard" then rs.discard else none
    play := if s.contains "play" then rs.play else none }

/-- Can the rule set enter league `l` (it has the sections the league needs)? -/
def entersLeague (rs : RuleSet) (league : String) : Bool :=
  match league with
  | "play" => rs.play.isSome
  | "bidding" => rs.game.isSome
  | _ => rs.game.isSome && rs.play.isSome

/-- Does the rule set fit budget `bits` in league `l`, within the bounds of a rule file? -/
def fits (rs : RuleSet) (league : String) (bits : Nat) (lim : Limits := {}) : Bool :=
  entersLeague rs league && rs.leagueBits league ≤ bits && rs.ruleCount ≤ lim.maxRules &&
    rs.nodes ≤ lim.maxNodes

/-! ## Constants of conditions -/

partial def _root_.Skat.RuleSet.NumE.lits : NumE → Nat
  | .lit _ => 1
  | .atom _ => 0
  | .count _ | .points _ => 0
  | .add a b | .sub a b => a.lits + b.lits

partial def _root_.Skat.RuleSet.Cond.lits : Cond → Nat
  | .atom _ | .any _ => 0
  | .and xs | .or xs => (xs.map Cond.lits).sum
  | .not c => c.lits
  | .cmp _ a b => a.lits + b.lits

/-- Change the literal `k` places on (in the order of the text) by `f`; what is left of `k`
(`none` once changed). -/
partial def _root_.Skat.RuleSet.NumE.mapLitAux (f : Nat → Nat) : Option Nat → NumE → NumE × Option Nat
  | some 0, .lit n => (.lit (f n), none)
  | some (k + 1), .lit n => (.lit n, some k)
  | k, .add a b =>
    let (a, k) := a.mapLitAux f k
    let (b, k) := b.mapLitAux f k
    (.add a b, k)
  | k, .sub a b =>
    let (a, k) := a.mapLitAux f k
    let (b, k) := b.mapLitAux f k
    (.sub a b, k)
  | k, e => (e, k)

partial def _root_.Skat.RuleSet.Cond.mapLitAux (f : Nat → Nat) : Option Nat → Cond → Cond × Option Nat
  | k, .and xs =>
    let (ys, k) := xs.foldl (fun (acc, k) x => let (y, k) := x.mapLitAux f k; (acc ++ [y], k)) ([], k)
    (.and ys, k)
  | k, .or xs =>
    let (ys, k) := xs.foldl (fun (acc, k) x => let (y, k) := x.mapLitAux f k; (acc ++ [y], k)) ([], k)
    (.or ys, k)
  | k, .not c => let (c, k) := c.mapLitAux f k; (.not c, k)
  | k, .cmp op a b =>
    let (a, k) := a.mapLitAux f k
    let (b, k) := b.mapLitAux f k
    (.cmp op a b, k)
  | k, c => (c, k)

/-- Change the `k`-th literal of a condition (in the order of the text) by `f`. -/
def _root_.Skat.RuleSet.Cond.mapLit (f : Nat → Nat) (k : Nat) (c : Cond) : Cond := (c.mapLitAux f (some k)).1

/-! ## Mutations -/

/-- The conditions and actions mutations draw from, per section: those of the imitation. -/
structure Vocab where
  playConds : Array Cond := Distill.playConds
  playActs : Array SetE := Distill.playActions
  gameConds : Array Cond := Distill.gameConds
  gameActs : Array GameAct := Distill.gameActions
  handConds : Array Cond := Distill.handConds
  handActs : Array HandAct := Distill.handActions
  discardConds : Array Cond := Distill.discardConds
  discardActs : Array SetE := Distill.discardActions
  /-- Whole rules to insert: those of the induced rule lists (`withRules`). -/
  playRules : Array (Cond × SetE) := #[]
  gameRules : Array (Cond × GameAct) := #[]
deriving Inhabited

/-- The distinct rules of rule lists, in order. -/
def rulesOfLists {α : Type} (act : α → String) (ls : Array (RuleList α)) : Array (Cond × α) := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for l in ls do
    for (c, a) in l.rules do
      let k := c.render ++ " " ++ act a
      if !seen.contains k then
        seen := seen.insert k
        out := out.push (c, a)
  return out

private def pick {α : Type} [Inhabited α] (xs : Array α) (g : Rng) : α × Rng :=
  if xs.isEmpty then (default, g) else
  let (i, g) := g.below xs.size
  (xs[i]!, g)

/-- The conditions of a rule as a list of conjuncts. -/
def conjuncts : Cond → List Cond
  | .and xs => xs
  | c => [c]

def ofConjuncts : List Cond → Cond
  | [c] => c
  | cs => .and cs

/-- The kinds of mutation of a rule list (`mutateList`). -/
def listMutations : Nat := 11

/--
Mutate a rule list with conditions from `conds` and actions from `acts`: one of
`listMutations` kinds, drawn at random; a kind that does not apply (no rule to
remove, no literal to change) adds a rule instead. The last kind inserts one of
`whole`, rules of induced rule lists, anywhere.
-/
def mutateList {α : Type} [Inhabited α] (conds : Array Cond) (acts : Array α) (l : RuleList α) (g : Rng)
    (whole : Array (Cond × α) := #[]) : RuleList α × Rng := Id.run do
  let n := l.rules.size
  let (kind, g) := g.below listMutations
  let (i, g) := g.below (max 1 n)
  let (c, g) := pick conds g
  let (a, g) := pick acts g
  let add (g : Rng) : RuleList α × Rng :=
    let (j, g) := g.below (n + 1)
    ({ l with rules := l.rules.insertIdx! j (c, a) }, g)
  if kind == 10 && !whole.isEmpty then
    let (r, g) := pick whole g
    let (j, g) := g.below (n + 1)
    return ({ l with rules := l.rules.insertIdx! j r }, g)
  if n == 0 && kind != 0 && kind != 8 then return add g
  match kind with
  | 0 => return add g
  | 1 => return ({ l with rules := l.rules.eraseIdx! i }, g)
  | 2 =>
    if n < 2 then return add g
    let j := if i + 1 < n then i else i - 1
    return ({ l with rules := l.rules.swapIfInBounds j (j + 1) }, g)
  | 3 => return ({ l with rules := l.rules.modify i fun (_, b) => (c, b) }, g)
  | 4 =>
    let cs := conjuncts l.rules[i]!.1
    if cs.length ≥ 4 then return add g
    return ({ l with rules := l.rules.modify i fun (x, b) => (ofConjuncts (conjuncts x ++ [c]), b) }, g)
  | 5 =>
    let cs := conjuncts l.rules[i]!.1
    if cs.length < 2 then return ({ l with rules := l.rules.modify i fun (_, b) => (c, b) }, g)
    let (j, g) := g.below cs.length
    return ({ l with rules := l.rules.modify i fun (_, b) => (ofConjuncts (cs.eraseIdx j), b) }, g)
  | 6 =>
    let neg := match l.rules[i]!.1 with
      | .not x => x
      | x => .not x
    return ({ l with rules := l.rules.modify i fun (_, b) => (neg, b) }, g)
  | 7 => return ({ l with rules := l.rules.modify i fun (x, _) => (x, a) }, g)
  | 8 => return ({ l with default := a }, g)
  | 9 =>
    let cond := l.rules[i]!.1
    if cond.lits == 0 then return ({ l with rules := l.rules.modify i fun (x, _) => (x, a) }, g)
    let (k, g) := g.below cond.lits
    let (d, g) := g.below 4
    let f : Nat → Nat := fun x => match d with
      | 0 => x + 1 | 1 => x + 2 | 2 => x - 1 | _ => x - 2
    return ({ l with rules := l.rules.modify i fun (x, b) => (x.mapLit f k, b) }, g)
  | _ => return add g

/-- A rule list of the default alone, drawn from `acts`. -/
private def freshList {α : Type} [Inhabited α] (acts : Array α) (g : Rng) : RuleList α × Rng :=
  let (a, g) := pick acts g
  ({ default := a }, g)

/--
Mutate the sections league `l` asks for: one section at random; an optional
section (`hand`, `discard`) that is missing is added (its default drawn), and
one that is there is dropped one time in eight.
-/
def mutate (v : Vocab) (league : String) (rs : RuleSet) (g : Rng) : RuleSet × Rng := Id.run do
  let secs := sectionsOf league
  let (s, g) := pick secs g
  let (drop, g) := g.below 8
  match s with
  | "game" =>
    let l := rs.game.getD { default := .pass }
    let (l, g) := mutateList v.gameConds v.gameActs l g v.gameRules
    return ({ rs with game := some l }, g)
  | "hand" =>
    match rs.hand with
    | none => let (l, g) := freshList v.handActs g; return ({ rs with hand := some l }, g)
    | some l =>
      if drop == 0 then return ({ rs with hand := none }, g)
      let (l, g) := mutateList v.handConds v.handActs l g
      return ({ rs with hand := some l }, g)
  | "discard" =>
    match rs.discard with
    | none => let (l, g) := freshList v.discardActs g; return ({ rs with discard := some l }, g)
    | some l =>
      if drop == 0 then return ({ rs with discard := none }, g)
      let (l, g) := mutateList v.discardConds v.discardActs l g
      return ({ rs with discard := some l }, g)
  | _ =>
    let l := rs.play.getD { default := .atom .legal }
    let (l, g) := mutateList v.playConds v.playActs l g v.playRules
    return ({ rs with play := some l }, g)

/--
A mutant of `rs` that fits budget `bits` in league `l`: one mutation, then with
probability 1/2 another, and so on (at most four); `none` if `tries` attempts
all exceed the budget or change nothing.
-/
def mutant (v : Vocab) (league : String) (bits : Nat) (rs : RuleSet) (g : Rng) (tries : Nat := 256) :
    Option RuleSet × Rng := Id.run do
  let mut g := g
  for _ in [0:tries] do
    let mut cand := rs
    for k in [0:4] do
      let (c, g') := mutate v league cand g
      cand := c
      g := g'
      let (more, g') := g.below 2
      g := g'
      if more == 0 || k == 3 then break
    if fits cand league bits && cand.render != rs.render then return (some cand, g)
  return (none, g)

/-- The rule lists one smaller than `l`: without one of its rules, or one of the conditions of
a rule's `and`. -/
def shrinksOf {α : Type} [Inhabited α] (l : RuleList α) : Array (RuleList α) := Id.run do
  let mut out := #[]
  for i in [0:l.rules.size] do
    out := out.push { l with rules := l.rules.eraseIdx! i }
  for i in [0:l.rules.size] do
    let cs := conjuncts l.rules[i]!.1
    if cs.length < 2 then continue
    for j in [0:cs.length] do
      out := out.push { l with rules := l.rules.modify i fun (_, a) => (ofConjuncts (cs.eraseIdx j), a) }
  return out

/-- The rule sets one smaller than `rs` in the sections league `l` asks for: a rule or a
condition less (`shrinksOf`), or without the optional `hand` or `discard` rules. -/
def shrinks (l : String) (rs : RuleSet) : Array RuleSet := Id.run do
  let secs := sectionsOf l
  let mut out : Array RuleSet := #[]
  if secs.contains "game" then
    if let some g := rs.game then out := out ++ (shrinksOf g).map fun g => { rs with game := some g }
  if secs.contains "hand" then
    if let some h := rs.hand then
      out := out.push { rs with hand := none } ++ (shrinksOf h).map fun h => { rs with hand := some h }
  if secs.contains "discard" then
    if let some d := rs.discard then
      out := out.push { rs with discard := none } ++ (shrinksOf d).map fun d => { rs with discard := some d }
  if secs.contains "play" then
    if let some p := rs.play then out := out ++ (shrinksOf p).map fun p => { rs with play := some p }
  return out

/-! ## Labelled card play

The teacher of the card play is the open-hand solver: for a decision of the
card play it knows every hand, and the cards of the best value for the seat's
side (the declarer's card points with perfect play, or whether the null game
is won) are those a rule should play. A row agrees if the rules play one of
them.
-/

/-- A decision of the card play with the cards of the best value for the seat's side. -/
structure LabelledPlay where
  ctx : Ctx
  good : CardSet
  heldOut : Bool := false
  /-- Held out for the test, not the validation. -/
  test : Bool := false
deriving Inhabited

/-- The problem of the card play against labels (`Distill.playProblem` with a set of good
cards instead of the engine's one). -/
def labelledPlayProblem (samples : Array LabelledPlay) : Problem SetE :=
  let n := samples.size
  let acts := Distill.playActions
  let run (x : Ctx) (e : SetE) : Option Card :=
    match (x.cardOf x.legal e).run 100000 with
    | .ok c _ => c
    | .error _ _ => none
  let cards : Array (Array (Option Card)) := samples.map fun s => acts.map (run s.ctx)
  let lowestOf : Array Card := samples.map fun s => (s.ctx.lowest s.ctx.legal).getD s.ctx.legal.min
  let holdsAt (x : Ctx) (c : Cond) : Bool :=
    match (x.cond c).run 100000 with
    | .ok b _ => b
    | .error _ _ => false
  { rows := n, conds := Distill.playConds, actions := acts, actionBits := SetE.bits
    holds := Distill.playConds.map fun c => Rows.ofFn n fun i => holdsAt samples[i]!.ctx c
    legal := (List.range acts.size).toArray.map fun a => Rows.ofFn n fun i => cards[i]![a]!.isSome
    ok := (List.range acts.size).toArray.map fun a =>
      Rows.ofFn n fun i => !samples[i]!.heldOut && (cards[i]![a]!).any samples[i]!.good.contains
    okLast := Rows.ofFn n fun i => !samples[i]!.heldOut && samples[i]!.good.contains lowestOf[i]!
    learn := Rows.ofFn n fun i => !samples[i]!.heldOut
    samples := n, heldOut := samples.map (·.heldOut), test := samples.map (·.test)
    agree := fun d i =>
      let c := match d[i]! with
        | some a => (cards[i]![a]!).getD lowestOf[i]!
        | none => lowestOf[i]!
      samples[i]!.good.contains c }

/-- The share of the samples where `l`, run by the interpreter, plays a good card. -/
def playAgreement (samples : Array LabelledPlay) (l : RuleList SetE) : Float :=
  if samples.isEmpty then 1.0 else
  let ok := samples.foldl (fun n s =>
    let x := s.ctx
    let card := (l.decide x (x.cardOf x.legal)).getD ((x.lowest x.legal).getD x.legal.min) |>.1
    if s.good.contains card then n + 1 else n) 0
  ok.toFloat / samples.size.toFloat

/-! ## Seeds from an induced curve -/

/-- The rule lists of a default alone, one for every action, as points of a curve: the
smallest rule lists there are, cheaper than the tree of one leaf (which takes the action that
agrees best, whatever its bits). -/
def defaultPoints {α : Type} [Inhabited α] (p : Problem α) : Array Distill.Point :=
  (List.range p.actions.size).toArray.map fun a =>
    let l : DList := { default := a }
    { leaves := 1, list := some l, rules := 1, bits := l.bits p, agreeing := score p (decisions p l) }

/-- The point of a curve with the highest agreement on the validation deals among those of at
most `bits` bits (ties: fewer bits, then the first). -/
def bestWithin {α : Type} (p : Problem α) (pts : Array Distill.Point) (bits : Nat) : Option Distill.Point :=
  pts.foldl (fun best pt =>
    if pt.bits > bits then best else
    match best with
    | none => some pt
    | some b =>
      let (x, y) := (pt.agreement p, b.agreement p)
      if x > y + 1.0e-9 || ((x - y).abs ≤ 1.0e-9 && pt.bits < b.bits) then some pt else best) none

end Skat.RuleSet.Search
