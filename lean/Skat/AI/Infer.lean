import Skat.AI.Features
import Skat.AI.Network

/-!
# Learned inference of hidden card locations

A small network, trained on recorded games, predicts for every card the
observer cannot see whether it is in the next seat's hand, the hand after
that, or the skat. Sampled worlds are weighted by the product of the predicted
probabilities of their card locations (raised to a temperature `alpha`).
-/

namespace Skat.AI

/-- A network mapping `modelInputs` of an encoded `PlayView` to location logits. -/
abbrev LocationModel := Network

/-- Network inputs of an encoded view (see `encodeView`). -/
def modelInputs (w : Array UInt32) : FloatArray := Id.run do
  let mut x := FloatArray.emptyWithCapacity 479
  for k in [0:13] do
    for i in [0:32] do
      x := x.push (if (w[k]! >>> i.toUInt32) &&& 1 != 0 then 1.0 else 0.0)
  let info := w[13]!.toNat
  x := pushOneHot x (info &&& 7) 6
  for i in [3:7] do x := x.push (if (info >>> i) &&& 1 != 0 then 1.0 else 0.0)
  x := pushOneHot x ((info >>> 8) &&& 3) 3
  x := pushOneHot x ((info >>> 10) &&& 3) 3
  x := pushOneHot x ((info >>> 12) &&& 15) 11
  x := pushOneHot x ((info >>> 16) &&& 3) 3
  let bids := w[14]!.toNat
  for k in [0:3] do x := pushBid x ((bids >>> (9 * k)) &&& 511)
  return x

/--
Predicted probabilities that each card is in relative place 0 (next seat), 1 (the seat after
that) or 2 (skat), indexed by place * 32 + canonical card; zero where a card cannot be.
-/
def locationProbs (m : LocationModel) (v : PlayView) : FloatArray := Id.run do
  let w := encodeView v
  let z := m.forward (modelInputs w)
  let decl := (w[13]!.toNat >>> 8) &&& 3
  let allowed (p c : Nat) : Bool :=
    if p == 2 then w[10]! == 0
    else
      let bit (x : UInt32) := (x >>> c.toUInt32) &&& 1 != 0
      !bit w[8 + p]! && CardSet.size ⟨w[2 + p]!⟩ < 10 && !(w[11]! != 0 && decl == p + 1)
  let mut probs := FloatArray.mk (Array.replicate 96 0.0)
  for c in [0:32] do
    let mut top := -1.0e30
    for p in [0:3] do
      if allowed p c then top := max top z[p * 32 + c]!
    let mut total := 0.0
    for p in [0:3] do
      if allowed p c then
        let e := Float.exp (z[p * 32 + c]! - top)
        probs := probs.set! (p * 32 + c) e
        total := total + e
    if total > 0.0 then
      for p in [0:3] do probs := probs.set! (p * 32 + c) (probs[p * 32 + c]! / total)
  return probs

/-- Log weight of a world: sum over the hidden cards of the log probability of their place. -/
def modelLogWeight (v : PlayView) (probs : FloatArray) (alpha : Float) (w : World) : Float :=
  Id.run do
  let canon := canonical v.contract.kind
  let places := #[w.hands[v.seat + 1], w.hands[v.seat + 2], w.skat]
  let known := (v.skat.getD ∅) ∪ (if v.seat == v.declarer then ∅ else v.openHand.getD ∅)
  let mut total := 0.0
  for p in [0:3] do
    for c in canon (places[p]!.diff known) do
      total := total + Float.log (max 1.0e-6 probs[p * 32 + c.idx.toNat]!)
  return alpha * total

/-- Network inputs of an encoded auction view (see `encodeBid`). -/
def bidInputs (w : Array UInt32) : FloatArray := Id.run do
  let mut x := FloatArray.emptyWithCapacity 72
  for i in [0:32] do
    x := x.push (if (w[0]! >>> i.toUInt32) &&& 1 != 0 then 1.0 else 0.0)
  let info := w[1]!.toNat
  x := pushOneHot x (info &&& 3) 3
  for i in [2:6] do x := x.push (if (info >>> i) &&& 1 != 0 then 1.0 else 0.0)
  for k in [0:3] do x := pushBid x ((w[2]!.toNat >>> (9 * k)) &&& 511)
  return x

/-- A network mapping `bidInputs` of an encoded `AuctionView` to location logits. -/
abbrev AuctionModel := Network

/--
Predicted probabilities that each card the seat does not hold is in the next seat's hand
(place 0), the hand after that (1) or the skat (2), indexed by place * 32 + card.
-/
def auctionProbs (m : AuctionModel) (v : AuctionView) (over : Bool) : FloatArray := Id.run do
  let z := m.forward (bidInputs (encodeBid v over))
  let mut probs := FloatArray.mk (Array.replicate 96 0.0)
  for c in [0:32] do
    let top := max z[c]! (max z[32 + c]! z[64 + c]!)
    let es := #[Float.exp (z[c]! - top), Float.exp (z[32 + c]! - top), Float.exp (z[64 + c]! - top)]
    let total := es[0]! + es[1]! + es[2]!
    for p in [0:3] do probs := probs.set! (p * 32 + c) (es[p]! / total)
  return probs

/--
Log weight of a deal of the cards `seat` does not know: the log probabilities of the places of
the cards in the two other hands, and of the skat unless it is known.
-/
def auctionLogWeight (probs : FloatArray) (seat : Seat) (hands : Vector CardSet 3) (skat : CardSet)
    (skatKnown : Bool) (alpha : Float) : Float := Id.run do
  let mut total := 0.0
  for p in [0:2] do
    for c in hands[seat + seatOf (p + 1)] do
      let i := c.idx.toNat
      let q := if skatKnown then probs[p * 32 + i]! / (probs[i]! + probs[32 + i]!)
        else probs[p * 32 + i]!
      total := total + Float.log (max 1.0e-6 q)
  if !skatKnown then
    for c in skat do total := total + Float.log (max 1.0e-6 probs[64 + c.idx.toNat]!)
  return alpha * total

end Skat.AI