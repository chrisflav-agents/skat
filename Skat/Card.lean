/-!
# Cards and card sets

A card is an index `suit * 8 + rank` in `[0, 32)`, and a set of cards is a
32-bit mask. All rule checks and the solver work directly on these masks.
-/

namespace Skat

inductive Suit where
  | diamonds | hearts | spades | clubs
deriving DecidableEq, Repr, Inhabited, Hashable

namespace Suit

def all : Array Suit := #[.diamonds, .hearts, .spades, .clubs]

def toNat : Suit → Nat
  | .diamonds => 0 | .hearts => 1 | .spades => 2 | .clubs => 3

def fromNat : Nat → Suit
  | 0 => .diamonds | 1 => .hearts | 2 => .spades | _ => .clubs

def symbol : Suit → String
  | .diamonds => "♦" | .hearts => "♥" | .spades => "♠" | .clubs => "♣"

def letter : Suit → Char
  | .diamonds => 'D' | .hearts => 'H' | .spades => 'S' | .clubs => 'C'

def name : Suit → String
  | .diamonds => "Diamonds" | .hearts => "Hearts" | .spades => "Spades" | .clubs => "Clubs"

instance : ToString Suit := ⟨name⟩

end Suit

/-- Ranks in their order of strength in suit and grand games (jacks are trump). -/
inductive Rank where
  | seven | eight | nine | queen | king | ten | ace | jack
deriving DecidableEq, Repr, Inhabited, Hashable

namespace Rank

def all : Array Rank := #[.seven, .eight, .nine, .queen, .king, .ten, .ace, .jack]

def toNat : Rank → Nat
  | .seven => 0 | .eight => 1 | .nine => 2 | .queen => 3
  | .king => 4 | .ten => 5 | .ace => 6 | .jack => 7

def fromNat : Nat → Rank
  | 0 => .seven | 1 => .eight | 2 => .nine | 3 => .queen
  | 4 => .king | 5 => .ten | 6 => .ace | _ => .jack

def points : Rank → Nat
  | .ace => 11 | .ten => 10 | .king => 4 | .queen => 3 | .jack => 2 | _ => 0

def label : Rank → String
  | .seven => "7" | .eight => "8" | .nine => "9" | .queen => "Q"
  | .king => "K" | .ten => "10" | .ace => "A" | .jack => "J"

end Rank

structure Card where
  idx : UInt8
deriving DecidableEq, Inhabited, Hashable, Repr

namespace Card

@[inline] def mk' (s : Suit) (r : Rank) : Card := ⟨UInt8.ofNat (s.toNat * 8 + r.toNat)⟩

@[inline] def toNat (c : Card) : Nat := c.idx.toNat

@[inline] def ofNat (n : Nat) : Card := ⟨UInt8.ofNat n⟩

@[inline] def suit (c : Card) : Suit := Suit.fromNat (c.toNat / 8)

@[inline] def rank (c : Card) : Rank := Rank.fromNat (c.toNat % 8)

/-- Card points, indexed by card. -/
def pointTable : Array Nat := Array.ofFn (n := 32) fun i => (Rank.fromNat (i.val % 8)).points

@[inline] def points (c : Card) : Nat := pointTable[c.toNat]!

def all : Array Card := Array.ofFn (n := 32) fun i => ofNat i.val

instance : ToString Card := ⟨fun c => c.suit.symbol ++ c.rank.label⟩

instance : LT Card := ⟨fun a b => a.idx < b.idx⟩

instance (a b : Card) : Decidable (a < b) := inferInstanceAs (Decidable (a.idx < b.idx))

/-- Parse cards such as `CJ`, `S10`, `HA`, `d7` (suit letter followed by rank). -/
def parse? (s : String) : Option Card := do
  let s := s.trimAscii.toString.toUpper
  let cs := s.toList
  let suitChar ← cs.head?
  let suit ← match suitChar with
    | 'D' => some Suit.diamonds | 'H' => some .hearts
    | 'S' => some .spades | 'C' => some .clubs | _ => none
  let rank ← match String.ofList cs.tail with
    | "7" => some Rank.seven | "8" => some .eight | "9" => some .nine
    | "Q" | "D" => some .queen | "K" => some .king | "10" | "T" | "Z" => some .ten
    | "A" => some .ace | "J" | "B" => some .jack | _ => none
  return mk' suit rank

end Card

/-! ## Bit tricks -/

@[inline] def popCount32 (x : UInt32) : Nat :=
  let x : UInt32 := x - ((x >>> (1 : UInt32)) &&& (0x55555555 : UInt32))
  let x : UInt32 := (x &&& 0x33333333) + ((x >>> (2 : UInt32)) &&& 0x33333333)
  let x : UInt32 := (x + (x >>> (4 : UInt32))) &&& 0x0F0F0F0F
  ((x * 0x01010101) >>> (24 : UInt32)).toNat

private def deBruijnTable : Array UInt8 :=
  #[0, 1, 28, 2, 29, 14, 24, 3, 30, 22, 20, 15, 25, 17, 4, 8,
    31, 27, 13, 23, 21, 19, 16, 7, 26, 12, 18, 6, 11, 5, 10, 9]

/-- Index of the lowest set bit. Requires `x ≠ 0`. -/
@[inline] def lowestBit32 (x : UInt32) : Nat :=
  let low := x &&& (0 - x)
  (deBruijnTable[((low * 0x077CB531) >>> 27).toNat]!).toNat

/-- Index of the highest set bit. Requires `x ≠ 0`. -/
@[inline] def highestBit32 (x : UInt32) : Nat :=
  let x := x ||| (x >>> (1 : UInt32))
  let x := x ||| (x >>> (2 : UInt32))
  let x := x ||| (x >>> (4 : UInt32))
  let x := x ||| (x >>> (8 : UInt32))
  let x := x ||| (x >>> (16 : UInt32))
  lowestBit32 (x - (x >>> (1 : UInt32)))

/-- A set of cards as a 32-bit mask. -/
structure CardSet where
  bits : UInt32
deriving DecidableEq, Inhabited, Hashable, Repr

namespace CardSet

def empty : CardSet := ⟨0⟩
def full : CardSet := ⟨0xFFFFFFFF⟩

@[inline] def single (c : Card) : CardSet := ⟨(1 : UInt32) <<< c.idx.toUInt32⟩
@[inline] def union (a b : CardSet) : CardSet := ⟨a.bits ||| b.bits⟩
@[inline] def inter (a b : CardSet) : CardSet := ⟨a.bits &&& b.bits⟩
@[inline] def diff (a b : CardSet) : CardSet := ⟨a.bits &&& ~~~b.bits⟩
@[inline] def contains (s : CardSet) (c : Card) : Bool :=
  (s.bits >>> c.idx.toUInt32) &&& 1 != 0
@[inline] def insert (s : CardSet) (c : Card) : CardSet := s.union (single c)
@[inline] def erase (s : CardSet) (c : Card) : CardSet := s.diff (single c)
@[inline] def isEmpty (s : CardSet) : Bool := s.bits == 0
@[inline] def size (s : CardSet) : Nat := popCount32 s.bits
@[inline] def subset (a b : CardSet) : Bool := a.bits &&& ~~~b.bits == 0
@[inline] def disjoint (a b : CardSet) : Bool := a.bits &&& b.bits == 0

instance : Union CardSet := ⟨union⟩
instance : Inter CardSet := ⟨inter⟩
instance : SDiff CardSet := ⟨diff⟩
instance : EmptyCollection CardSet := ⟨empty⟩

/-- The card with the lowest index. Requires a nonempty set. -/
@[inline] def min (s : CardSet) : Card := Card.ofNat (lowestBit32 s.bits)

@[inline] def foldl {α : Type} (s : CardSet) (f : α → Card → α) (init : α) : α := Id.run do
  let mut acc := init
  let mut b := s.bits
  while b != 0 do
    acc := f acc (Card.ofNat (lowestBit32 b))
    b := b &&& (b - 1)
  return acc

def toArray (s : CardSet) : Array Card := s.foldl (fun a c => a.push c) #[]

def ofArray (cs : Array Card) : CardSet := cs.foldl insert empty

def ofList (cs : List Card) : CardSet := cs.foldl insert empty

@[specialize] def forInImpl {m : Type → Type} {β : Type} [Monad m] (s : CardSet) (init : β)
    (f : Card → β → m (ForInStep β)) : m β := do
  let mut acc := init
  let mut b := s.bits
  for _ in [0:32] do
    if b == 0 then break
    match ← f (Card.ofNat (lowestBit32 b)) acc with
    | .done a => return a
    | .yield a => acc := a
    b := b &&& (b - 1)
  return acc

instance {m : Type → Type} [Monad m] : ForIn m CardSet Card where
  forIn s init f := forInImpl s init f

/-- Cards of one suit, including its jack. -/
@[inline] def ofSuit (s : Suit) : CardSet := ⟨(0xFF : UInt32) <<< (UInt32.ofNat (8 * s.toNat))⟩

/-- All four cards of one rank. -/
@[inline] def ofRank (r : Rank) : CardSet := ⟨(0x01010101 : UInt32) <<< (UInt32.ofNat r.toNat)⟩

def jacks : CardSet := ofRank .jack

/-- Sum of card points of all cards in the set. -/
@[inline] def points (s : CardSet) : Nat :=
  11 * (s.inter (ofRank .ace)).size + 10 * (s.inter (ofRank .ten)).size
    + 4 * (s.inter (ofRank .king)).size + 3 * (s.inter (ofRank .queen)).size
    + 2 * (s.inter jacks).size

def all : CardSet := full

instance : ToString CardSet := ⟨fun s => " ".intercalate (s.toArray.map toString).toList⟩

end CardSet

end Skat