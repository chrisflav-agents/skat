import Skat.Knowledge

/-!
# Hand heuristics

Cheap rules of thumb used to preselect game kinds and skat discards before
the expensive solver-based evaluation, and by the simple baseline bots.
-/

namespace Skat.AI

/-- Strength above which a game kind is usually playable, see `handStrength`. -/
def playableCenter : GameKind → Float
  | .suit _ => 7.0
  | .grand => 6.0
  | .null => 7.0

/-- How far a hand is above the playable threshold for a kind. -/
def margin (kind : GameKind) (cards : CardSet) : Float :=
  handStrength kind cards - playableCenter kind

/-- The `k` most promising game kinds for a hand. -/
def promisingKinds (cards : CardSet) (k : Nat) : Array GameKind :=
  let scored := GameKind.all.map fun kind => (margin kind cards, kind)
  ((scored.qsort fun a b => a.1 > b.1).take k).map (·.2)

/-- Null rank: 7 < 8 < 9 < 10 < J < Q < K < A. -/
private def nullRank (c : Card) : Nat := (Rules.of .null).powerOf c

/-- Cards of a null hand that opponents can force to take a trick. -/
def unsafeNullCards (hand : CardSet) : Nat := Id.run do
  let r := Rules.of .null
  let mut count := 0
  for g in [0:4] do
    let mine := r.groupOrder[g]!.filter hand.contains
    for i in [0:mine.size] do
      if nullRank mine[i]! > 2 * i then count := count + 1
  return count

/-- Heuristic quality of keeping `hand` and putting `skat` away, for a game kind. -/
def discardScore (kind : GameKind) (hand skat : CardSet) : Float := Id.run do
  let r := Rules.of kind
  match kind with
  | .null =>
    let mut score := -10.0 * (unsafeNullCards hand).toFloat
    for g in [0:4] do
      if (hand ∩ r.groupMask[g]!).isEmpty then score := score + 8.0
    return score
  | _ =>
    let mut score := skat.points.toFloat
    score := score - 40.0 * (skat ∩ r.trumps).size.toFloat
      - 20.0 * (skat ∩ CardSet.jacks).size.toFloat
    for g in [0:4] do
      let suit := hand ∩ r.groupMask[g]!
      if r.groupMask[g]!.isEmpty then continue
      let n := suit.size
      let ace := (suit ∩ CardSet.ofRank .ace).size > 0
      let ten := (suit ∩ CardSet.ofRank .ten).size > 0
      if n == 0 then score := score + 15.0
      else
        if ten && !ace && n ≤ 2 then score := score - 12.0
        if !ace then score := score - 3.0 * n.toFloat
    return score

/-- The `k` best ways (by `discardScore`) to put two of twelve cards away. -/
def bestDiscards (kind : GameKind) (twelve : CardSet) (k : Nat) : Array CardSet := Id.run do
  let cs := twelve.toArray
  let mut scored : Array (Float × CardSet) := #[]
  for i in [0:cs.size] do
    for j in [i + 1:cs.size] do
      let skat := (CardSet.single cs[i]!).insert cs[j]!
      scored := scored.push (discardScore kind (twelve.diff skat) skat, skat)
  return ((scored.qsort fun a b => a.1 > b.1).take k).map (·.2)

/-- Highest value a simple bidder goes up to. -/
def heuristicMaxBid (hand : CardSet) : Nat := Id.run do
  let mut best := 0
  for kind in GameKind.all do
    if margin kind hand ≥ 0.0 then
      best := max best (biddableValue { kind } hand)
  return best

/-- Choose a game kind for a final hand, preferring kinds that reach the bid. -/
def heuristicKind (hand : CardSet) (bid : Nat) (handGame : Bool) : GameKind :=
  let kinds := promisingKinds hand 6
  let reaches := kinds.filter fun k => biddableValue { kind := k, hand := handGame } hand ≥ bid
  (reaches[0]?).getD (kinds[0]?.getD .grand)

end Skat.AI