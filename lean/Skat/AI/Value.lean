import Skat.AI.Bidding
import Skat.AI.Network

/-!
# Learned evaluation of hands for bidding

A network, trained on open-hand outcomes in recorded deals, predicts from a
seat's ten cards, its position and the auction so far how each game kind
would end with this seat declaring, played hand or after picking up the skat.
The deals are real, so the predictions account for what the other players'
bids say about their cards. Outputs: for every kind of `GameKind.all`, four
logits for the hand game and four after picking up the skat, over the
outcomes lost schneider, lost, won, won schneider.

Open-hand play underrates the declarer. A last layer with twelve outputs, if
present, calibrates the predictions to real results: its weight `(k, i)` is
how often declarers won real games of option `i` (2 * kind + 1 after picking
up) that open-hand play ends with outcome `k`. The win probability of an
option becomes the sum over `k` of these rates times the predicted
probabilities of the outcomes.
-/

namespace Skat.AI

open Solver

/-- A network mapping `bidInputs` of an encoded `AuctionView` to outcome logits. -/
abbrev ValueModel := Network

private def outcomes : Array Outcome := #[.lostSchneider, .lost, .won, .wonSchneider]

/-- How many of the possible skats give each number of matadors. -/
private def matadorCounts (kind : GameKind) (hand : CardSet) : Array (Nat × Nat) := Id.run do
  let rest := (CardSet.full.diff hand).toArray
  let mut counts : Array (Nat × Nat) := #[]
  for i in [0:rest.size] do
    for j in [i + 1:rest.size] do
      let m := matadors kind ((hand.insert rest[i]!).insert rest[j]!)
      counts := match counts.findIdx? (·.1 == m) with
        | some k => counts.modify k fun (m, n) => (m, n + 1)
        | none => counts.push (m, 1)
  return counts

/-- Predicted options of a seat at a point of the auction (`over`: the auction is over). -/
def valueOptions (m : ValueModel) (v : AuctionView) (over : Bool) : Array OptionEval :=
  Id.run do
  let calibration := m.layers.back?.filter (·.outputs == 12)
  let net := if calibration.isSome then { layers := m.layers.pop } else m
  let z := net.forward (bidInputs (encodeBid v over))
  let mut options := #[]
  for i in [0:GameKind.all.size] do
    let kind := GameKind.all[i]!
    let mats := if kind == .null then #[(0, 1)] else matadorCounts kind v.hand
    let skats := mats.foldl (· + ·.2) 0
    let trials (o : Nat) : Array Trial := Id.run do
      let top := (Array.range 4).foldl (fun t k => max t z[8 * i + o + k]!) (-1.0e30)
      let es := (Array.range 4).map fun k => Float.exp (z[8 * i + o + k]! - top)
      let total := es.foldl (· + ·) 0.0
      let mut ps := es.map (· / total)
      if let some c := calibration then
        let j := 2 * i + o / 4
        let p := min (1.0 - 1.0e-6) (max 1.0e-6 (ps[2]! + ps[3]!))
        let q := min (1.0 - 1.0e-6) (max 1.0e-6
          ((Array.range 4).foldl (fun q k => q + ps[k]! * c.weights[12 * k + j]!) 0.0))
        ps := (Array.range 4).map fun k => ps[k]! * (if k ≥ 2 then q / p else (1.0 - q) / (1.0 - p))
      let mut ts := #[]
      for k in [0:4] do
        for (mt, n) in mats do
          ts := ts.push { outcome := outcomes[k]!, matadors := mt
                          weight := ps[k]! * n.toFloat / skats.toFloat }
      return ts
    let handTrials := trials 0
    options := options.push { contract := { kind, hand := true }, trials := handTrials }
    options := options.push { contract := { kind }, trials := trials 4 }
    if kind == .null then
      options := options.push
        { contract := { kind, hand := true, ouvert := true }, trials := handTrials }
    else
      let announced := handTrials.map fun t =>
        { t with outcome := if t.outcome == .lostSchneider then .lostSchneider
                            else if t.outcome == .wonSchneider then .wonSchneider else .lost }
      options := options.push
        { contract := { kind, hand := true, schneiderAnnounced := true }, trials := announced }
  return options

end Skat.AI