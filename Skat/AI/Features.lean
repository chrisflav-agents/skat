import Skat.Knowledge
import Skat.Agent

/-!
# Encoding a player's view for learned models

A `PlayView` is encoded as 15 words relative to the observer: relative seat 0
is the observer, 1 the next seat, 2 the one after. In suit games the trump suit
is swapped with clubs so that all suit games look alike.

Words 0-12 are card sets: hand, cards played by relative seats 0-2, cards led
by relative seats 0-2, suits each relative seat showed out of, the known skat,
the declarer's open hand, the current trick. Word 13 packs the contract
(kind 0-3 suits, 4 grand, 5 null; hand, ouvert, schneider, schwarz), the
relative seats of declarer and forehand, the trick number and the number of
cards in the current trick. Word 14 packs the auction values of the relative
seats, 9 bits each.

An `AuctionView` is encoded as 3 words: the hand; the seat (0 forehand, 1
middlehand, 2 rearhand), whether the auction is over (bit 2) and which
relative seats 0-2 passed (bits 3-5); the values bid or held by relative
seats 0-2, 9 bits each.
-/

namespace Skat.AI

/-- Swap the trump suit with clubs in suit games. -/
def canonical (kind : GameKind) (s : CardSet) : CardSet :=
  match kind with
  | .suit t =>
    let k := t.toNat
    if k == 3 then s else
      let b := s.bits
      let shift := (8 * k).toUInt32
      let low := (b >>> shift) &&& 0xFF
      let high := b >>> 24
      let rest := b &&& ~~~((0xFF : UInt32) <<< shift) &&& 0x00FFFFFF
      ⟨rest ||| (high <<< shift) ||| (low <<< 24)⟩
  | _ => s

def kindCode : GameKind → Nat
  | .suit s => s.toNat
  | .grand => 4
  | .null => 5

def featureWords : Nat := 15

def encodeView (v : PlayView) : Array UInt32 := Id.run do
  let kind := v.contract.kind
  let canon := canonical kind
  let rel (k : Nat) : Seat := v.seat + seatOf k
  let relOf (s : Seat) : Nat := ((s.val + 3) - v.seat.val) % 3
  let playedBy := v.playedBy
  let shownOut := v.shownOut
  let mut led : Vector CardSet 3 := #v[∅, ∅, ∅]
  for t in v.allTricks do
    if let some c := t.lead? then led := led.set t.leader (led[t.leader].insert c)
  let mut w : Array UInt32 := #[(canon v.hand).bits]
  for k in [0:3] do w := w.push (canon playedBy[rel k]).bits
  for k in [0:3] do w := w.push (canon led[rel k]).bits
  for k in [0:3] do w := w.push (canon shownOut[rel k]).bits
  w := w.push (canon (v.skat.getD ∅)).bits
  w := w.push (canon (if v.seat == v.declarer then ∅ else v.openHand.getD ∅)).bits
  w := w.push (canon (CardSet.ofArray v.trick.cards)).bits
  let c := v.contract
  let flag (b : Bool) (i : Nat) : Nat := if b then 1 <<< i else 0
  let info := kindCode kind ||| flag c.hand 3 ||| flag c.ouvert 4 |||
    flag c.schneiderAnnounced 5 ||| flag c.schwarzAnnounced 6 |||
    (relOf v.declarer <<< 8) ||| (relOf 0 <<< 10) ||| (v.tricks.size <<< 12) |||
    (v.trick.cards.size <<< 16)
  w := w.push info.toUInt32
  let bids := (min 511 v.auction[rel 0]) ||| (min 511 v.auction[rel 1] <<< 9) |||
    (min 511 v.auction[rel 2] <<< 18)
  return w.push bids.toUInt32

def bidWords : Nat := 3

def encodeBid (v : AuctionView) (over : Bool) : Array UInt32 := Id.run do
  let rel (k : Nat) : Seat := v.seat + seatOf k
  let mut info := v.seat.val ||| (if over then 4 else 0)
  let mut values := 0
  for k in [0:3] do
    if v.passed[rel k] then info := info ||| (1 <<< (3 + k))
    values := values ||| (min 511 v.history[rel k] <<< (9 * k))
  return #[v.hand.bits, info.toUInt32, values.toUInt32]

end Skat.AI