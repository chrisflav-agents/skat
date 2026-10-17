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
  /-- Learned hand evaluation replacing the sampled one (see `ValueModel`). -/
  value : Option Network := none
  /-- Weights file of `value`, loaded by `BidConfig.load`. -/
  valuePath : String := ""
  /-- Learned card locations from the auction weighting the sampled deals (`AuctionModel`). -/
  auction : Option Network := none
  /-- Weights file of `auction`. -/
  auctionPath : String := ""
  /-- With the auction model, draw this many candidates per evaluated deal. -/
  oversample : Nat := 4
  /-- Temperature of the auction model's deal weights. -/
  alpha : Float := 0.6
deriving Inhabited, Repr

/-- Load the models named by `valuePath` and `auctionPath`. -/
def BidConfig.load (cfg : BidConfig) : IO BidConfig := do
  let cfg ← if cfg.valuePath.isEmpty || cfg.value.isSome then pure cfg
    else pure { cfg with value := some (← Network.load cfg.valuePath) }
  if cfg.auctionPath.isEmpty || cfg.auction.isSome then return cfg
  return { cfg with auction := some (← Network.load cfg.auctionPath) }

/-- One sampled (or predicted, with a probability as weight) outcome of a contract. -/
structure Trial where
  outcome : Outcome
  matadors : Nat
  weight : Float := 1.0
deriving Inhabited

structure OptionEval where
  contract : Contract
  /-- Cards put away (for options evaluated after picking up the skat). -/
  discard : CardSet := ∅
  trials : Array Trial
deriving Inhabited

namespace OptionEval

def totalWeight (o : OptionEval) : Float := o.trials.foldl (· + ·.weight) 0.0

def winRate (o : OptionEval) : Float :=
  let w := o.trials.filter fun t => t.outcome == .won || t.outcome == .wonSchneider
  if o.trials.isEmpty then 0.0 else w.foldl (· + ·.weight) 0.0 / o.totalWeight

/-- Expected tournament score when playing this option at bid `bid`. -/
def ev (o : OptionEval) (bid : Nat) : Float :=
  let c := o.contract
  let base := c.baseValue
  let total := o.trials.foldl (init := 0.0) fun acc t =>
    let value := match c.kind with
      | .null => base
      | _ => base * (t.matadors + c.declaredLevel)
    if value < bid then
      acc - t.weight * ((2 * base * ((bid + base - 1) / base)).toFloat + 90.0)
    else acc + t.weight * outcomeScore c t.matadors t.outcome
  if o.trials.isEmpty then 0.0 else total / o.totalWeight

end OptionEval

/-- Play a contract out in a fully known deal (forehand leads), reusing a solver table. -/
def trial (contract : Contract) (declarer : Seat) (hands : Vector CardSet 3) (skat : CardSet)
    (matCards : CardSet) (tt : TT) : Trial × TT :=
  let pos : Position :=
    { hands, leader := 0, table := #[], declarer, contract
      declarerPoints := if contract.kind == .null then 0 else skat.points
      declarerTricks := 0, defenderTricks := 0 }
  let (o, tt) := runReusing tt (outcome pos)
  ({ outcome := o, matadors := matadors contract.kind matCards }, tt)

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

/--
Deals of the cards other than `mine`: the hands of the other seats and the rest (the skat, or
nothing when the seat holds twelve cards). With the auction model and the seat's view of the
auction, candidates are resampled by how well they explain the auction.
-/
def drawDeals (cfg : BidConfig) (seat : Seat) (mine : CardSet) (view : Option AuctionView)
    (over : Bool) (g : Rng) : Array (Vector CardSet 3 × CardSet) × Rng := Id.run do
  let others := (CardSet.full.diff mine).toArray
  let weighted := cfg.auction.isSome && view.isSome
  let n := if weighted then cfg.samples * cfg.oversample else cfg.samples
  let mut g := g
  let mut deals := #[]
  for _ in [0:n] do
    let (hands, rest, g') := dealOthers g seat mine others
    g := g'
    deals := deals.push (hands, rest)
  let (some m, some v) := (cfg.auction, view) | return (deals, g)
  let probs := auctionProbs m v over
  let skatKnown := mine.size == 12
  let logs := deals.map fun (hands, rest) =>
    auctionLogWeight probs seat hands rest skatKnown cfg.alpha
  let top := logs.foldl max (-1.0e30)
  let weights := logs.map fun l => Float.exp (l - top)
  let total := weights.foldl (· + ·) 0.0
  -- systematic resampling by weight
  let (u, g') := g.unit
  g := g'
  let step := total / cfg.samples.toFloat
  let mut target := u * step
  let mut acc := 0.0
  let mut out := #[]
  for i in [0:deals.size] do
    acc := acc + weights[i]!
    while out.size < cfg.samples && target < acc do
      out := out.push deals[i]!
      target := target + step
  return (out, g)

/-- Map over items in parallel tasks, one solver table per task. -/
private def parallelMap {α β : Type} [Inhabited α] (xs : Array β) (tasks : Nat)
    (f : β → TT → α × TT) : Array α :=
  let chunk := (xs.size + tasks - 1) / max 1 tasks
  let ts := (Array.range (max 1 tasks)).filterMap fun t =>
    let part := xs.extract (t * chunk) ((t + 1) * chunk)
    if part.isEmpty then none
    else some <| Task.spawn fun _ =>
      (part.foldl (init := (#[], emptyTable 30)) fun (acc, tt) x =>
        let (a, tt) := f x tt
        (acc.push a, tt)).1
  ts.flatMap Task.get

/--
Evaluate a ten card hand: hand and skat-pickup variants of the promising game kinds. With the
auction model, `view` is what the seat has seen of the auction.
-/
def evaluateHand (cfg : BidConfig) (seat : Seat) (hand : CardSet) (g : Rng)
    (view : Option AuctionView := none) : Array OptionEval × Rng := Id.run do
  let kinds := promisingKinds hand cfg.kinds
  let (deals, g) := drawDeals cfg seat hand view false g
  let rows := parallelMap deals cfg.tasks fun (hands, skat) tt => Id.run do
    let twelve := hand ∪ skat
    let mut row := #[]
    let mut tt := tt
    for kind in kinds do
      let d := (bestDiscards kind twelve 1)[0]?.getD skat
      let (a, tt') := trial { kind, hand := true } seat hands skat twelve tt
      let (b, tt') := trial { kind } seat (hands.set seat (twelve.diff d)) d twelve tt'
      tt := tt'
      row := (row.push a).push b
    return (row, tt)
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
    else
      -- schneider announced wins exactly when the hand game reaches 90 points
      let announced := handTrials.map fun t =>
        { t with outcome := if t.outcome == .lostSchneider then .lostSchneider
                            else if t.outcome == .wonSchneider then .wonSchneider else .lost }
      options := options.push
        { contract := { kind, hand := true, schneiderAnnounced := true }, trials := announced }
  -- schwarz announced and ouvert need their own solves (every trick); only try them
  -- where the hand game often wins with schneider, on the same sampled deals
  let schwarzKinds := (Array.range kinds.size).filter fun i =>
    kinds[i]! != .null && Id.run do
      let ts := rows.map (·[2 * i]!)
      let n := (ts.filter (·.outcome == .wonSchneider)).size
      return n.toFloat ≥ 0.5 * (max 1 ts.size).toFloat
  if schwarzKinds.isEmpty then return (options, g)
  let rows2 := parallelMap deals cfg.tasks fun (hands, skat) tt => Id.run do
    let mut row := #[]
    let mut tt := tt
    for i in schwarzKinds do
      let c := Contract.normalize { kind := kinds[i]!, hand := true, schwarzAnnounced := true }
      let (a, tt') := trial c seat hands skat (hand ∪ skat) tt
      tt := tt'
      row := row.push a
    return (row, tt)
  for j in [0:schwarzKinds.size] do
    let kind := kinds[schwarzKinds[j]!]!
    let trials := rows2.map (·[j]!)
    for ouvert in [false, true] do
      options := options.push
        { contract := Contract.normalize { kind, hand := true, schwarzAnnounced := true, ouvert }
          trials }
  return (options, g)

/--
Announcements and open games are only worth it when nearly certain: the
solver sees all cards and is optimistic for them.
-/
private def admissible (o : OptionEval) : Bool :=
  let c := o.contract
  let needed := if c.ouvert then 0.95 else if c.schwarzAnnounced then 0.9
    else if c.schneiderAnnounced then 0.75 else 0.0
  o.winRate ≥ needed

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
def evaluateSkat (cfg : BidConfig) (seat : Seat) (twelve : CardSet) (g : Rng)
    (view : Option AuctionView := none) : Array OptionEval × Rng :=
  let kinds := promisingKinds twelve cfg.kinds
  let combos := kinds.flatMap fun kind => (bestDiscards kind twelve cfg.discards).map (kind, ·)
  let (deals, g) := drawDeals cfg seat twelve view true g
  let rows := parallelMap deals cfg.tasks fun (hands, _) tt => Id.run do
    let mut row := #[]
    let mut tt := tt
    for (kind, d) in combos do
      let (a, tt') := trial { kind } seat (hands.set seat (twelve.diff d)) d twelve tt
      tt := tt'
      row := row.push a
    return (row, tt)
  let options := (Array.range combos.size).map fun i =>
    let (kind, d) := combos[i]!
    { contract := { kind }, discard := d, trials := rows.map (·[i]!) : OptionEval }
  (options, g)

end Skat.AI