import Skat.Contract
import Skat.Rng

/-!
# Deals and the card-play state
-/

namespace Skat

/-- The cards of one deal: three hands of ten and a skat of two. -/
structure Deal where
  hands : Vector CardSet 3
  skat : CardSet
deriving Inhabited

namespace Deal

/-- Deal a shuffled deck the traditional way: 3 - skat - 4 - 3 cards per player. -/
def ofDeck (deck : Array Card) : Deal := Id.run do
  let mut hands : Vector CardSet 3 := #v[∅, ∅, ∅]
  let mut pos := 0
  for (k, n) in [(0, 3), (1, 4), (2, 3)] do
    for p in [0:3] do
      for _ in [0:n] do
        let seat := seatOf p
        hands := hands.set seat (hands[seat].insert deck[pos]!)
        pos := pos + 1
    if k == 0 then pos := pos + 2
  let skat := CardSet.ofArray #[deck[9]!, deck[10]!]
  return { hands, skat }

def random (g : Rng) : Deal × Rng :=
  let (deck, g) := g.shuffle Card.all
  (ofDeck deck, g)

end Deal

structure Trick where
  leader : Seat
  cards : Array Card
deriving Inhabited, Repr

namespace Trick

/-- Seat that played the `i`-th card of the trick. -/
def seatOf (t : Trick) (i : Nat) : Seat := t.leader + Skat.seatOf i

def lead? (t : Trick) : Option Card := t.cards[0]?

end Trick

/-- Complete state of the card play phase. -/
structure PlayState where
  rules : Rules
  contract : Contract
  declarer : Seat
  hands : Vector CardSet 3
  /-- Cards in the skat; they count for the declarer in suit and grand games. -/
  skat : CardSet
  trick : Trick
  tricks : Array Trick := #[]
  declarerPoints : Nat := 0
  declarerTricks : Nat := 0
  defenderTricks : Nat := 0
deriving Inhabited

namespace PlayState

def init (contract : Contract) (declarer : Seat) (hands : Vector CardSet 3) (skat : CardSet) :
    PlayState :=
  { rules := Rules.of contract.kind, contract, declarer, hands, skat
    trick := { leader := 0, cards := #[] }
    declarerPoints := if contract.kind == .null then 0 else skat.points }

def toMove (s : PlayState) : Seat := s.trick.seatOf s.trick.cards.size

def legalMoves (s : PlayState) : CardSet :=
  s.rules.legal s.hands[s.toMove] s.trick.lead?

/-- All cards played so far, including the current trick. -/
def played (s : PlayState) : CardSet :=
  let done := s.tricks.foldl (fun acc t => acc ∪ CardSet.ofArray t.cards) ∅
  done ∪ CardSet.ofArray s.trick.cards

def isOver (s : PlayState) : Bool :=
  (s.contract.kind == .null && s.declarerTricks > 0) || s.tricks.size == 10

/-- Play a card for the seat to move. The card must be legal. -/
def play (s : PlayState) (c : Card) : PlayState :=
  let seat := s.toMove
  let s := { s with hands := s.hands.set seat (s.hands[seat].erase c) }
  let trick : Trick := { s.trick with cards := s.trick.cards.push c }
  if trick.cards.size < 3 then { s with trick }
  else
    let w := s.rules.trickWinner trick.cards[0]! trick.cards[1]! trick.cards[2]!
    let winner := trick.seatOf w
    let pts := (CardSet.ofArray trick.cards).points
    let s := { s with tricks := s.tricks.push trick, trick := { leader := winner, cards := #[] } }
    if winner == s.declarer then
      { s with declarerPoints := s.declarerPoints + pts, declarerTricks := s.declarerTricks + 1 }
    else { s with defenderTricks := s.defenderTricks + 1 }

def outcome (s : PlayState) : PlayOutcome :=
  { declarerPoints := s.declarerPoints, declarerTricks := s.declarerTricks
    defenderTricks := s.defenderTricks }

end PlayState

end Skat