import Skat.Solver
import Skat.AI.Joint
import Skat.Agent

/-!
# Perfect information Monte Carlo card play

For every decision: sample worlds consistent with what the player has seen
(optionally reweighted by inference from the auction and the declarer's game
choice), solve every candidate card in every world with the open-hand solver,
and play the card with the best average tournament score. Worlds are solved
in parallel tasks.
-/

namespace Skat.AI

open Solver

structure PimcConfig where
  /-- Worlds evaluated per decision. -/
  worlds : Nat := 32
  /-- With inference, draw this many candidates per evaluated world and resample by weight. -/
  oversample : Nat := 4
  inference : Bool := true
  /-- Learned location model replacing the hand-written inference (see `LocationModel`). -/
  model : Option LocationModel := none
  /-- Weights file of `model`, loaded by `PimcConfig.load`. -/
  modelPath : String := ""
  /-- Temperature of the model's world weights. -/
  alpha : Float := 1.0
  /-- Joint model of the hidden cards: draw the worlds from it (see `JointModel`). -/
  joint : Option JointModel := none
  /-- Weights file of `joint`. -/
  jointPath : String := ""
  /-- Parallel tasks per decision. -/
  tasks : Nat := 16
deriving Inhabited, Repr

/-- Load the models named by `modelPath` and `jointPath`. -/
def PimcConfig.load (cfg : PimcConfig) : IO PimcConfig := do
  let cfg ← if cfg.jointPath.isEmpty || cfg.joint.isSome then pure cfg
    else pure { cfg with joint := some (← Network.load cfg.jointPath) }
  if cfg.modelPath.isEmpty || cfg.model.isSome then return cfg
  return { cfg with model := some (← Network.load cfg.modelPath) }

/--
Seeger-Fabian score of a game outcome for the declarer. A loss also counts the
40 points one defender gains, which the declarer's opponents get relative to him.
-/
def outcomeScore (c : Contract) (mats : Nat) (o : Outcome) : Float :=
  let base := c.baseValue
  match c.kind with
  | .null =>
    let v := base.toFloat
    if o == .won || o == .wonSchneider then v + 50.0 else -(2.0 * v + 90.0)
  | _ =>
    let v := (base * (mats + c.declaredLevel)).toFloat
    let b := base.toFloat
    match o with
    | .won => v + 50.0
    | .wonSchneider => (if c.schneiderAnnounced then v else v + b) + 50.0
    | .lost => -(2.0 * v + 90.0)
    | .lostSchneider => -(2.0 * (v + b) + 90.0)

/-- One card of every run of cards that are equivalent for all hidden distributions. -/
def representatives (r : Rules) (legal relevant : CardSet) (isNull : Bool) : Array Card := Id.run do
  let mut reps := #[]
  for g in [0:5] do
    if (legal ∩ r.groupMask[g]!).isEmpty then continue
    let mut prevMine := false
    let mut prevPts := 0
    for card in r.groupOrder[g]! do
      if relevant.contains card then
        if legal.contains card then
          if !(prevMine && (isNull || card.points == prevPts)) then reps := reps.push card
          prevMine := true
          prevPts := card.points
        else prevMine := false
  return reps

/-- The solver position of a world. -/
def positionOf (v : PlayView) (w : World) : Position :=
  let (pts, dt, ft) := v.declarerScore
  let skatPts := if v.contract.kind == .null then 0 else w.skat.points
  { hands := w.hands, leader := v.trick.leader, table := v.trick.cards, declarer := v.declarer
    contract := v.contract, declarerPoints := pts + skatPts, declarerTricks := dt
    defenderTricks := ft }

/-- Score of each move in one world, from the declarer's point of view. -/
def evalWorld (v : PlayView) (moves : Array Card) (w : World) (tt : TT) : Array Float × TT :=
  let pos := positionOf v w
  let playedBy := v.playedBy
  let mats := matadors v.contract.kind (w.hands[v.declarer] ∪ playedBy[v.declarer] ∪ w.skat)
  runReusing tt (moves.mapM fun m => do
    let o ← outcome (pos.play m)
    pure (outcomeScore v.contract mats o))

/-- Evaluate worlds in sequence, reusing one transposition table. -/
def evalWorlds (v : PlayView) (moves : Array Card) (ws : Array World) : Array (Array Float) :=
  let cards := (v.hand.size * 3) + v.trick.cards.size
  (ws.foldl (init := (#[], emptyTable cards)) fun (acc, tt) w =>
    let (row, tt) := evalWorld v moves w tt
    (acc.push row, tt)).1

/-- Draw worlds for a decision, resampled by inference weight if enabled. -/
def drawWorlds (cfg : PimcConfig) (v : PlayView) (g : Rng) : Array World × Rng := Id.run do
  let sampler := Sampler.ofView v
  if !sampler.consistent then return (#[], g)
  if let some m := cfg.joint then
    let (u, g) := g.next
    return (jointWorlds m v cfg.worlds u.toNat cfg.tasks, g)
  let mut g := g
  let n := if cfg.inference then cfg.worlds * cfg.oversample else cfg.worlds
  let mut cands : Array World := #[]
  for _ in [0:n] do
    let (w, g') := sampler.sample g
    g := g'
    cands := cands.push w
  if !cfg.inference then return (cands, g)
  -- systematic resampling by weight
  let weights := match cfg.model with
    | none => cands.map (worldWeight v)
    | some m =>
      let probs := locationProbs m v
      let logs := cands.map (modelLogWeight v probs cfg.alpha)
      let top := logs.foldl max (-1.0e30)
      logs.map fun l => Float.exp (l - top)
  let total := weights.foldl (· + ·) 0.0
  if total ≤ 0.0 then return (cands.take cfg.worlds, g)
  let (u, g') := g.unit
  g := g'
  let step := total / cfg.worlds.toFloat
  let mut target := u * step
  let mut acc := 0.0
  let mut out := #[]
  for i in [0:cands.size] do
    acc := acc + weights[i]!
    while out.size < cfg.worlds && target < acc do
      out := out.push cands[i]!
      target := target + step
  return (out, g)

/-- Choose a card by PIMC. Also returns the per-move average scores for display. -/
def pimcChoose (cfg : PimcConfig) (v : PlayView) (g : Rng) :
    Card × Array (Card × Float) × Rng := Id.run do
  let r := v.rules
  let legal := v.legalMoves
  if legal.size == 1 then return (legal.min, #[], g)
  let doneCards := v.tricks.foldl (fun acc t => acc ∪ CardSet.ofArray t.cards) ∅
  let moves := representatives r legal (CardSet.full.diff doneCards) (v.contract.kind == .null)
  if moves.size == 1 then return (moves[0]!, #[], g)
  let (worlds, g) := drawWorlds cfg v g
  if worlds.isEmpty then return (legal.min, #[], g)
  -- solve worlds in parallel
  let chunk := (worlds.size + cfg.tasks - 1) / max 1 cfg.tasks
  let tasks := (Array.range (max 1 cfg.tasks)).filterMap fun t =>
    let part := worlds.extract (t * chunk) ((t + 1) * chunk)
    if part.isEmpty then none
    else some <| Task.spawn fun _ => evalWorlds v moves part
  let results := tasks.flatMap Task.get
  let sign : Float := if v.seat == v.declarer then 1.0 else -1.0
  let avg := (Array.range moves.size).map fun i =>
    sign * (results.foldl (fun acc row => acc + row[i]!) 0.0) / results.size.toFloat
  let mut best := 0
  for i in [1:moves.size] do
    if avg[i]! > avg[best]! then best := i
  return (moves[best]!, moves.zip avg, g)

/-- How a card does in sampled worlds, for the player to move. -/
structure MoveValue where
  card : Card
  /-- Share of the worlds in which the player's side wins the game with this card. -/
  win : Float
  /-- Average tournament score of the player's side (the declarer's, or minus it). -/
  score : Float
deriving Inhabited

/-- Solve every legal card in the given worlds, the best first. -/
def valueMoves (v : PlayView) (worlds : Array World) (tasks : Nat := 16) :
    Array MoveValue := Id.run do
  let moves := v.legalMoves.toArray
  if worlds.isEmpty then return #[]
  let chunk := (worlds.size + tasks - 1) / max 1 tasks
  let parts := (Array.range (max 1 tasks)).filterMap fun t =>
    let part := worlds.extract (t * chunk) ((t + 1) * chunk)
    if part.isEmpty then none
    else some <| Task.spawn fun _ => evalWorlds v moves part
  let rows := parts.flatMap Task.get
  let sign : Float := if v.seat == v.declarer then 1.0 else -1.0
  let n := rows.size.toFloat
  let values := (Array.range moves.size).map fun i =>
    let scores := rows.map fun row => sign * row[i]!
    { card := moves[i]!, win := (scores.filter (· > 0.0)).size.toFloat / n
      score := scores.foldl (· + ·) 0.0 / n : MoveValue }
  return values.qsort fun a b => a.score > b.score || (a.score == b.score && a.win > b.win)

end Skat.AI