import Skat.AI.Heuristics
import Skat.AI.Pimc

/-!
# Bidding, skat and game choice

A hand is judged by playing candidate contracts out in sampled deals with the
open-hand solver. Heuristics preselect the game kinds and skat discards worth
trying. From the sampled outcomes we get the expected tournament score of each
contract at any bid, hence the highest bid worth making, whether to play hand,
and which cards to put away.
-/

namespace Skat.AI

open Solver

structure BidConfig where
  /-- Sampled deals per evaluation. -/
  samples : Nat := 24
  /-- Game kinds evaluated per hand. -/
  kinds : Nat := 3
  /-- Discards evaluated per game kind after picking up the skat. -/
  discards : Nat := 3
  /-- Minimum expected score for bidding on. -/
  threshold : Float := 0.0
  tasks : Nat := 16
deriving Inhabited, Repr

/-- One sampled outcome of a contract. -/
structure Trial where
  outcome : Outcome
  matadors : Nat
deriving Inhabited

structure OptionEval where
  contract : Contract
  /-- Cards put away (for options evaluated after picking up the skat). -/
  discard : CardSet := ∅
  trials : Array Trial
deriving Inhabited

namespace OptionEval

def winRate (o : OptionEval) : Float :=
  let w := o.trials.filter fun t => t.outcome == .won || t.outcome == .wonSchneider
  w.size.toFloat / (max 1 o.trials.size).toFloat

/-- Expected tournament score when playing this option at bid `bid`. -/
def ev (o : OptionEval) (bid : Nat) : Float :=
  let c := o.contract
  let base := c.baseValue
  let total := o.trials.foldl (init := 0.0) fun acc t =>
    let value := match c.kind with
      | .null => base
      | _ => base * (t.matadors + 1 + (if c.hand then 1 else 0) + (if c.ouvert then 5 else 0))
    if value < bid then
      acc - (2 * base * ((bid + base - 1) / base)).toFloat - 90.0
    else acc + outcomeScore c t.matadors t.outcome
  total / (max 1 o.trials.size).toFloat

end OptionEval

/-- Play a contract out in a fully known deal (forehand leads). -/
def trial (contract : Contract) (declarer : Seat) (hands : Vector CardSet 3) (skat : CardSet)
    (matCards : CardSet) : Trial :=
  let pos : Position :=
    { hands, leader := 0, table := #[], declarer, contract
      declarerPoints := if contract.kind == .null then 0 else skat.points
      declarerTricks := 0, defenderTricks := 0 }
  { outcome := (runFresh (outcome pos)).1, matadors := matadors contract.kind matCards }

/-- Split `cards` randomly into the hands of the two seats other than `seat`, plus a rest. -/
private def dealOthers (g : Rng) (seat : Seat) (mine : CardSet) (cards : Array Card) :
    Vector CardSet 3 × CardSet × Rng :=
  let (deck, g) := g.shuffle cards
  let a := CardSet.ofArray (deck.extract 0 10)
  let b := CardSet.ofArray (deck.extract 10 20)
  let rest := CardSet.ofArray (deck.extract 20 deck.size)
  let s1 : Seat := seat + 1
  let s2 : Seat := seat + 2
  let hands : Vector CardSet 3 := (#v[∅, ∅, ∅] : Vector CardSet 3).set seat mine
    |>.set s1 a |>.set s2 b
  (hands, rest, g)

/-- Run independent sample computations in parallel tasks. -/
private def parallelSamples {α : Type} (n tasks : Nat) (g : Rng) (f : Rng → α) : Array α × Rng :=
  Id.run do
    let mut g := g
    let mut gens := #[]
    for _ in [0:n] do
      let (h, g') := g.split
      g := g'
      gens := gens.push h
    let chunk := (n + tasks - 1) / max 1 tasks
    let ts := (Array.range (max 1 tasks)).filterMap fun t =>
      let part := gens.extract (t * chunk) ((t + 1) * chunk)
      if part.isEmpty then none else some (Task.spawn fun _ => part.map f)
    return (ts.flatMap Task.get, g)

/--
Evaluate a ten card hand before the auction: hand and skat-pickup variants of
the promising game kinds.
-/
def evaluateHand (cfg : BidConfig) (seat : Seat) (hand : CardSet) (g : Rng) :
    Array OptionEval × Rng := Id.run do
  let kinds := promisingKinds hand cfg.kinds
  let others := (CardSet.full.diff hand).toArray
  let (rows, g) := parallelSamples cfg.samples cfg.tasks g fun g =>
    let (hands, skat, _) := dealOthers g seat hand others
    kinds.flatMap fun kind =>
      let twelve := hand ∪ skat
      let d := (bestDiscards kind twelve 1)[0]?.getD skat
      #[trial { kind, hand := true } seat hands skat twelve,
        trial { kind } seat (hands.set seat (twelve.diff d)) d twelve]
  let mut options := #[]
  for i in [0:kinds.size] do
    let kind := kinds[i]!
    let handTrials := rows.map (·[2 * i]!)
    let pickTrials := rows.map (·[2 * i + 1]!)
    options := options.push { contract := { kind, hand := true }, trials := handTrials }
    options := options.push { contract := { kind }, trials := pickTrials }
    if kind == .null then
      options := options.push
        { contract := { kind, hand := true, ouvert := true }, trials := handTrials }
  return (options, g)

/-- Null ouvert is only worth it when nearly certain; the solver is optimistic for it. -/
private def admissible (o : OptionEval) : Bool :=
  !(o.contract.kind == .null && o.contract.ouvert) || o.winRate ≥ 0.95

/-- The best option at a bid. -/
def bestOption (options : Array OptionEval) (bid : Nat) : Option OptionEval :=
  (options.filter admissible).foldl (init := none) fun best o =>
    match best with
    | some b => if o.ev bid > b.ev bid then some o else some b
    | none => some o

/-- Highest bid at which some option still has positive expected score. -/
def maxBid (cfg : BidConfig) (options : Array OptionEval) : Nat :=
  bidValues.foldl (init := 0) fun acc b =>
    match bestOption options b with
    | some o => if o.ev b > cfg.threshold then b else acc
    | none => acc

/-- After picking up the skat: evaluate kinds and discards of the twelve cards. -/
def evaluateSkat (cfg : BidConfig) (seat : Seat) (twelve : CardSet) (g : Rng) :
    Array OptionEval × Rng :=
  let kinds := promisingKinds twelve cfg.kinds
  let combos := kinds.flatMap fun kind => (bestDiscards kind twelve cfg.discards).map (kind, ·)
  let others := (CardSet.full.diff twelve).toArray
  let (rows, g) := parallelSamples cfg.samples cfg.tasks g fun g =>
    let (hands, _, _) := dealOthers g seat ∅ others
    combos.map fun (kind, d) =>
      trial { kind } seat (hands.set seat (twelve.diff d)) d twelve
  let options := (Array.range combos.size).map fun i =>
    let (kind, d) := combos[i]!
    { contract := { kind }, discard := d, trials := rows.map (·[i]!) : OptionEval }
  (options, g)

end Skat.AI