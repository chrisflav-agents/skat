import Skat.AI.Pimc

/-!
# Exact endgames with hidden cards

PIMC solves every sampled world with all cards open, as if the player could
choose a different line in each world. The exact solution of an endgame
gives the player one strategy for all worlds it cannot tell apart: it only
sees its own hand and the cards played. The other players are assumed to know
all cards (the usual worst case of the αμ search): opponents play against the
player in every world, the player's partner for it.

The value of a strategy is a vector of scores, one per world. At the player's
turns any strategy can be chosen; at the others' turns they pick, world by
world, among the cards they can play there. Keeping all vectors not dominated
by another one (the Pareto front) gives the exact optimum for any weighting
of the worlds.
-/

namespace Skat.AI

open Solver

/-- A world of an endgame: its solver position and the declarer's matadors. -/
structure EndWorld where
  pos : Position
  mats : Nat
deriving Inhabited

/-- Score of a world with all cards open, for the observer. -/
def EndWorld.solved (w : EndWorld) (sign : Float) : Float :=
  let cards := (w.pos.hands[0] ∪ w.pos.hands[1] ∪ w.pos.hands[2]).size + w.pos.table.size
  sign * outcomeScore w.pos.contract w.mats (runFresh (outcome w.pos) cards).1

/-- Does `a` give the observer at least as much as `b` in every world? -/
def dominates (a b : Array Float) : Bool := Id.run do
  for i in [0:a.size] do
    if a[i]! < b[i]! then return false
  return true

/-- The vectors not dominated by another one (one of each set of equal ones). -/
def paretoFront (vs : Array (Array Float)) : Array (Array Float) := Id.run do
  let mut out : Array (Array Float) := #[]
  for v in vs do
    if out.any (dominates · v) then continue
    out := (out.filter fun u => !dominates v u).push v
  return out

/--
The Pareto front of the observer's strategies in the worlds `ws`, which share everything the
observer sees. `sign` turns declarer scores into the observer's.
-/
partial def endFront (obs : Seat) (sign : Float) (ws : Array EndWorld) : Array (Array Float) :=
  let p := ws[0]!.pos
  let mover := p.toMove
  -- without choices left for the observer every world is solved on its own
  if ws.size == 1 || p.hands[obs].size ≤ 1 || p.isOver then #[ws.map (·.solved sign)]
  else if mover == obs then
    let moves := p.legalMoves.toArray
    paretoFront <| moves.flatMap fun c =>
      endFront obs sign (ws.map fun w => { w with pos := w.pos.play c })
  else Id.run do
    let partner := obs != p.declarer && mover != p.declarer
    let pick (a b : Float) : Float := if partner then max a b else min a b
    let none : Float := if partner then -1.0e30 else 1.0e30
    let cards := ws.foldl (fun acc w => acc ∪ w.pos.legalMoves) ∅
    let mut acc : Array (Array Float) := #[Array.replicate ws.size none]
    for c in cards do
      let idx := (Array.range ws.size).filter fun i => ws[i]!.pos.legalMoves.contains c
      let child := endFront obs sign (idx.map fun i => { ws[i]! with pos := ws[i]!.pos.play c })
      let mut next := #[]
      for a in acc do
        for f in child do
          let mut v := a
          for j in [0:idx.size] do
            v := v.modify idx[j]! (pick · f[j]!)
          next := next.push v
      acc := paretoFront next
    return acc

/-- The hidden cards of a view dealt in every possible way, with the joint model's probability. -/
def allWorlds (v : PlayView) (model : Option JointModel) : Array (World × Float) := Id.run do
  let h := Hidden.ofView v
  let flat := FloatArray.mk (Array.replicate 96 0.0)
  let order := h.cards
  let rec go (k : Nat) (placed : Vector CardSet 3) (prob : Float) (fuel : Nat) :
      Array (Vector CardSet 3 × Float) :=
    match fuel with
    | 0 => #[(placed, prob)]
    | fuel + 1 =>
      if k ≥ order.size then #[(placed, prob)]
      else
        let c := order[k]!
        let z := match model with
          | some m => m.forward (jointInputs h placed)
          | none => flat
        let q := h.distribution z placed c
        (Array.range 3).flatMap fun p =>
          if q[p]! > 0.0 then
            go (k + 1) (placed.set! p (placed[p]!.insert c))
              (if model.isSome then prob * q[p]! else prob) fuel
          else #[]
  let deals := go 0 #v[∅, ∅, ∅] 1.0 (order.size + 1)
  let total := deals.foldl (· + ·.2) 0.0
  return deals.map fun (placed, p) => (Hidden.world v placed, p / total)

/-- Exact and open-hand values of the observer's legal cards in an endgame. -/
structure EndValue where
  card : Card
  /-- Expected score of the best strategy that starts with the card. -/
  exact : Float
  /-- Expected score with all cards open after the card (what PIMC estimates). -/
  opened : Float
deriving Inhabited

/-- Solve the endgame of a view exactly, for every legal card. -/
def solveEndgame (v : PlayView) (model : Option JointModel) : Array EndValue := Id.run do
  let worlds := allWorlds v model
  let sign : Float := if v.seat == v.declarer then 1.0 else -1.0
  let ews := worlds.map fun (w, _) =>
    let hand := w.hands[v.declarer] ∪ v.playedBy[v.declarer] ∪ w.skat
    { pos := positionOf v w, mats := matadors v.contract.kind hand : EndWorld }
  let weights := worlds.map (·.2)
  let expect (f : Array Float) := (f.zip weights).foldl (fun acc (x, p) => acc + x * p) 0.0
  let moves := v.legalMoves.toArray
  let parts := moves.map fun c => Task.spawn fun _ =>
    let after := ews.map fun w => { w with pos := w.pos.play c }
    let front := endFront v.seat sign after
    let exact := front.foldl (fun acc f => max acc (expect f)) (-1.0e30)
    let opened := expect (after.map (·.solved sign))
    { card := c, exact, opened : EndValue }
  return parts.map Task.get

end Skat.AI