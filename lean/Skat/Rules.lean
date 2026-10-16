import Skat.Card

/-!
# Trick-taking rules

For each game kind we precompute a `Rules` table: the trump mask, the
"following group" of every card (the four plain suits without trumps, plus
the trump group) and a strength value per card. Deciding legal moves and trick
winners is then a handful of mask operations and table lookups.
-/

namespace Skat

/-- Seats in the order forehand (0), middlehand (1), rearhand (2). -/
abbrev Seat := Fin 3

/-- The seat with number `k` (taken modulo 3). -/
def seatOf (k : Nat) : Seat := ⟨k % 3, Nat.mod_lt _ (by decide)⟩

def Seat.name : Seat → String
  | 0 => "Forehand"
  | 1 => "Middlehand"
  | _ => "Rearhand"

inductive GameKind where
  | suit (s : Suit)
  | grand
  | null
deriving DecidableEq, Repr, Inhabited

namespace GameKind

def all : Array GameKind :=
  #[.suit .diamonds, .suit .hearts, .suit .spades, .suit .clubs, .grand, .null]

def index : GameKind → Nat
  | .suit s => s.toNat
  | .grand => 4
  | .null => 5

def name : GameKind → String
  | .suit s => s.name
  | .grand => "Grand"
  | .null => "Null"

instance : ToString GameKind := ⟨name⟩

end GameKind

/-- Index of the trump group in `Rules.groupMask`. -/
def trumpGroup : Nat := 4

structure Rules where
  kind : GameKind
  trumps : CardSet
  /-- Group (0-3 plain suit, 4 trump) of every card. -/
  group : Array UInt8
  /-- Strength of every card; only compared within one group. -/
  power : Array UInt8
  /-- Cards of each group. -/
  groupMask : Array CardSet
  /-- Cards of each group in ascending order of strength. -/
  groupOrder : Array (Array Card)
deriving Inhabited

namespace Rules

/-- Strength of a card that is not trump, within its suit. -/
private def plainPower (kind : GameKind) (r : Rank) : Nat :=
  match kind with
  | .null =>
    match r with
    | .seven => 0 | .eight => 1 | .nine => 2 | .ten => 3
    | .jack => 4 | .queen => 5 | .king => 6 | .ace => 7
  | _ => r.toNat

private def build (kind : GameKind) : Rules := Id.run do
  let trumps : CardSet := match kind with
    | .suit s => CardSet.jacks ∪ CardSet.ofSuit s
    | .grand => CardSet.jacks
    | .null => ∅
  let mut group : Array UInt8 := Array.replicate 32 0
  let mut power : Array UInt8 := Array.replicate 32 0
  let mut groupMask : Array CardSet := Array.replicate 5 ∅
  for c in Card.all do
    let (g, p) :=
      if trumps.contains c then
        if c.rank == .jack then (trumpGroup, 20 + c.suit.toNat) else (trumpGroup, c.rank.toNat)
      else (c.suit.toNat, plainPower kind c.rank)
    group := group.set! c.toNat (UInt8.ofNat g)
    power := power.set! c.toNat (UInt8.ofNat p)
    groupMask := groupMask.modify g (·.insert c)
  let groupOrder := groupMask.map fun m =>
    m.toArray.qsort fun a b => power[a.toNat]! < power[b.toNat]!
  return { kind, trumps, group, power, groupMask, groupOrder }

def table : Array Rules := GameKind.all.map build

def of (kind : GameKind) : Rules := table[kind.index]!

@[inline] def groupOf (r : Rules) (c : Card) : Nat := (r.group[c.toNat]!).toNat

@[inline] def powerOf (r : Rules) (c : Card) : Nat := (r.power[c.toNat]!).toNat

@[inline] def isTrump (r : Rules) (c : Card) : Bool := r.trumps.contains c

/-- Cards that follow the lead card `lead`. -/
@[inline] def followMask (r : Rules) (lead : Card) : CardSet := r.groupMask[r.groupOf lead]!

/-- Legal cards from `hand`; `lead` is the first card of the current trick, if any. -/
@[inline] def legal (r : Rules) (hand : CardSet) (lead : Option Card) : CardSet :=
  match lead with
  | none => hand
  | some l =>
    let f := hand ∩ r.followMask l
    if f.isEmpty then hand else f

/-- Does `c` beat the currently winning card `w` of a trick? -/
@[inline] def beats (r : Rules) (c w : Card) : Bool :=
  let gc := r.groupOf c
  let gw := r.groupOf w
  if gc == gw then r.powerOf c > r.powerOf w
  else gc == trumpGroup

/-- Position (0-2) of the winning card of a complete trick, given in play order. -/
@[inline] def trickWinner (r : Rules) (c0 c1 c2 : Card) : Nat :=
  let (w, i) := if r.beats c1 c0 then (c1, 1) else (c0, 0)
  if r.beats c2 w then 2 else i

end Rules

end Skat