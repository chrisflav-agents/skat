import Skat.State

/-!
# Open-hand (double dummy) solver

Alpha-beta search over a position in which all hands are known.

* `Mode.points`: the value is the card points the declarer takes in the
  remaining tricks; the declarer maximizes.
* `Mode.declarerTrick` (null games): the value is 1 if the declarer takes a
  trick, else 0; the defenders maximize.
* `Mode.defenderTrick` (schwarz announced): the value is 1 if the defenders
  take a trick, else 0; the defenders maximize.

Speedups: a transposition table at trick boundaries (within one deal the set
of remaining cards plus the leader identifies the position), equivalent-card
pruning (adjacent cards of one player in a group with equal points), move
ordering, and an exact evaluation of the last trick. Null-window searches
(`atLeast`) are much cheaper than exact values and are what the players use.
-/

namespace Skat.Solver

inductive Mode where
  | points | declarerTrick | defenderTrick
deriving DecidableEq, Inhabited, Repr

def Mode.ofContract (c : Contract) : Mode :=
  match c.kind with
  | .null => .declarerTrick
  | _ => if c.schwarzAnnounced then .defenderTrick else .points

structure Ctx where
  rules : Rules
  declarer : Nat
  mode : Mode
deriving Inhabited

/-- log2 of the number of transposition table entries. -/
def ttBits : Nat := 17

/--
Transposition table. Entry `i` occupies slots `2i` (remaining cards) and
`2i + 1` (valid bit, leader, lower and upper bound). Entry 0 is reserved: slot 0
counts visited nodes. `UInt32` array elements are unboxed scalars, so updates
do not allocate.
-/
abbrev TT := Array UInt32

/-- Solver computations thread the transposition table. -/
abbrev SM := StateM TT

def emptyTable : TT := Array.replicate (2 * 2 ^ ttBits) 0

@[inline] private def slot (remaining : UInt32) (leader : Nat) : Nat :=
  let key : UInt64 := (remaining.toUInt64 <<< 2) ||| leader.toUInt64
  let h := (key * 0x9E3779B97F4A7C15) >>> (UInt64.ofNat (64 - ttBits))
  2 * max 1 h.toNat

@[inline] private def handOf (h0 h1 h2 : UInt32) (seat : Nat) : UInt32 :=
  if seat == 0 then h0 else if seat == 1 then h1 else h2

@[inline] private def pts (c : Card) : Int := ((Card.pointTable[c.toNat]! : Nat) : Int)

@[inline] private def bit (c : Card) : UInt32 := (1 : UInt32) <<< c.idx.toUInt32

/-- Heuristic score of a move; higher scores are searched first. -/
@[inline] private def moveScore (c : Ctx) (m : Card) (moverDecl partnerWinning : Bool) (n : Nat)
    (winCard : Card) : Int :=
  let r := c.rules
  let p : Int := r.powerOf m
  let trump : Int := if r.isTrump m then 1 else 0
  if c.mode == .declarerTrick then
    if n == 0 then (if moverDecl then -p else p)
    else
      let win := r.beats m winCard
      if moverDecl then (if win then -100 + p else p) else (if win then 50 - p else -p)
  else if n == 0 then
    -- the declarer draws trumps from the top; defenders lead plain aces and tens first
    if moverDecl then trump * 30 + p + pts m else pts m * 2 + p - trump * 40
  else
    let win := r.beats m winCard
    if partnerWinning then (if win && n == 2 then 0 else 4 * pts m - p)
    else if win then 200 + pts m * 2 - p - trump * 20
    else -4 * pts m - p - trump * 20

/--
Walk one group in ascending strength and keep one representative of every run
of the mover's cards that are adjacent among the cards still in play and have
equal points. Representatives are pushed as `score <<< 8 ||| card`.
-/
private partial def equivRun (c : Ctx) (order : Array Card) (i : Nat) (legal relevant : UInt32)
    (prevMine : Bool) (prevPts : Int) (moverDecl partnerWinning : Bool) (n : Nat) (winCard : Card)
    (acc : Array UInt32) : Array UInt32 :=
  if h : i < order.size then
    let card := order[i]
    let b := bit card
    if relevant &&& b == 0 then
      equivRun c order (i + 1) legal relevant prevMine prevPts moverDecl partnerWinning n winCard
        acc
    else if legal &&& b == 0 then
      equivRun c order (i + 1) legal relevant false 0 moverDecl partnerWinning n winCard acc
    else
      let p := pts card
      let acc :=
        if prevMine && (c.mode == .declarerTrick || p == prevPts) then acc
        else
          let s := moveScore c card moverDecl partnerWinning n winCard
          acc.push ((UInt32.ofNat (s + 1000).toNat <<< 8) ||| card.idx.toUInt32)
      equivRun c order (i + 1) legal relevant true p moverDecl partnerWinning n winCard acc
  else acc

/--
Candidate moves, packed as `score <<< 8 ||| card`, best first. `ttMove` is the
best move stored in the transposition table (`32` for none); it is tried first.
-/
private def candidates (c : Ctx) (legal relevant : UInt32) (mover leader n : Nat) (t0 t1 : Card)
    (ttMove : Nat) : Array UInt32 := Id.run do
  let r := c.rules
  let moverDecl := mover == c.declarer
  let (winCard, winPos) :=
    if n == 2 && r.beats t1 t0 then (t1, 1) else (t0, 0)
  let winSeat := (leader + winPos) % 3
  let partnerWinning := n > 0 && ((winSeat == c.declarer) == moverDecl)
  let mut arr : Array UInt32 := Array.emptyWithCapacity 10
  for g in [0:5] do
    if legal &&& (r.groupMask[g]!).bits != 0 then
      arr := equivRun c r.groupOrder[g]! 0 legal relevant false 0 moverDecl partnerWinning n
        winCard arr
  -- the table move first, then insertion sort, descending
  if ttMove < 32 then
    arr := arr.map fun x => if (x &&& 0xFF).toNat == ttMove then x ||| 0xFFFF00 else x
  for i in [1:arr.size] do
    let mut j := i
    while j > 0 && arr[j - 1]! < arr[j]! do
      arr := arr.swapIfInBounds (j - 1) j
      j := j - 1
  return arr

mutual

/--
Value of the position for the maximizing side (see `Mode`), fail-soft alpha-beta.
`n` cards of the current trick are on the table: `t0` (led by `leader`) and `t1`.
The transposition table is threaded explicitly; this is the hot loop, so it
avoids monads and allocations.
-/
partial def search (c : Ctx) (tt : TT) (h0 h1 h2 : UInt32) (leader n : Nat) (t0 t1 : Card)
    (alpha beta : Int) : Int × TT :=
  let tt := tt.modify 0 (· + 1)
  let remaining : UInt32 := h0 ||| h1 ||| h2
  if n != 0 then
    let (packed, tt) := searchMoves c tt h0 h1 h2 leader n t0 t1 alpha beta 32
    (packed / 64, tt)
  else if remaining == 0 then (0, tt)
  else if popCount32 h0 == 1 then
    -- last trick: no choices left
    let a := Card.ofNat (lowestBit32 (handOf h0 h1 h2 leader))
    let b := Card.ofNat (lowestBit32 (handOf h0 h1 h2 ((leader + 1) % 3)))
    let d := Card.ofNat (lowestBit32 (handOf h0 h1 h2 ((leader + 2) % 3)))
    let w := (leader + c.rules.trickWinner a b d) % 3
    (trickGain c w (pts a + pts b + pts d), tt)
  else
    let upper : Int := if c.mode == .points then (CardSet.points ⟨remaining⟩ : Nat) else 1
    if alpha ≥ upper then (upper, tt)
    else if beta ≤ 0 then (0, tt)
    else
      -- entry layout: valid bit 31, best move + 1 in bits 18-23, leader in bits 16-17,
      -- lower bound in bits 8-15, upper bound in bits 0-7
      let i := slot remaining leader
      let tag : UInt32 := (0x80000000 : UInt32) ||| (leader.toUInt32 <<< (16 : UInt32))
      let info := tt[i + 1]!
      let hit := tt[i]! == remaining && info &&& 0x80030000 == tag
      let (lo, hi) : Int × Int :=
        if hit then (((info >>> 8) &&& 0xFF).toNat, (info &&& 0xFF).toNat) else (0, upper)
      let ttMove := if hit then ((info >>> 18) &&& 0x3F).toNat - 1 else 32
      let ttMove := if ttMove > 32 then 32 else ttMove
      if lo ≥ beta then (lo, tt)
      else if hi ≤ alpha then (hi, tt)
      else if lo == hi then (lo, tt)
      else
        let a := max alpha lo
        let b := min beta hi
        let (packed, tt) := searchMoves c tt h0 h1 h2 leader 0 t0 t1 a b ttMove
        let v := packed / 64
        let move := (packed % 64).toNat
        let (lo, hi) := if v ≤ a then (lo, min hi v) else if v ≥ b then (max lo v, hi) else (v, v)
        let info := tag ||| (UInt32.ofNat (move + 1) <<< 18) ||| (UInt32.ofNat lo.toNat <<< 8)
          ||| UInt32.ofNat hi.toNat
        (v, (tt.set! i remaining).set! (i + 1) info)

/-- Like `search` but returns the value packed with the best move: `value * 64 + card`. -/
partial def searchMoves (c : Ctx) (tt : TT) (h0 h1 h2 : UInt32) (leader n : Nat) (t0 t1 : Card)
    (alpha beta : Int) (ttMove : Nat) : Int × TT :=
  let mover := (leader + n) % 3
  let hand := handOf h0 h1 h2 mover
  let legal : UInt32 :=
    if n == 0 then hand
    else
      let f := hand &&& (c.rules.followMask t0).bits
      if f == 0 then hand else f
  let onTable : UInt32 := if n == 0 then 0 else if n == 1 then bit t0 else bit t0 ||| bit t1
  let moves := candidates c legal (h0 ||| h1 ||| h2 ||| onTable) mover leader n t0 t1 ttMove
  let isMax := (c.mode == .points) == (mover == c.declarer)
  moveLoop c tt h0 h1 h2 leader n t0 t1 moves 0 isMax alpha beta (if isMax then -1 else 1000) 0

partial def moveLoop (c : Ctx) (tt : TT) (h0 h1 h2 : UInt32) (leader n : Nat) (t0 t1 : Card)
    (moves : Array UInt32) (i : Nat) (isMax : Bool) (alpha beta best : Int) (bestMove : Nat) :
    Int × TT :=
  if h : i < moves.size then
    let m := Card.ofNat (moves[i] &&& 0xFF).toNat
    let mover := (leader + n) % 3
    let clear := ~~~(bit m)
    let g0 := if mover == 0 then h0 &&& clear else h0
    let g1 := if mover == 1 then h1 &&& clear else h1
    let g2 := if mover == 2 then h2 &&& clear else h2
    let (v, tt) :=
      if n == 0 then search c tt g0 g1 g2 leader 1 m m alpha beta
      else if n == 1 then search c tt g0 g1 g2 leader 2 t0 m alpha beta
      else
        let w := (leader + c.rules.trickWinner t0 t1 m) % 3
        let gain := trickGain c w (pts t0 + pts t1 + pts m)
        if c.mode != .points && gain == 1 then (1, tt)
        else if (g0 ||| g1 ||| g2) == 0 then (gain, tt)
        else
          let (v, tt) := search c tt g0 g1 g2 w 0 m m (alpha - gain) (beta - gain)
          (gain + v, tt)
    let improved := if isMax then v > best else v < best
    let best := if improved then v else best
    let bestMove := if improved then m.toNat else bestMove
    let alpha := if isMax then max alpha best else alpha
    let beta := if isMax then beta else min beta best
    if alpha ≥ beta then (best * 64 + bestMove, tt)
    else moveLoop c tt h0 h1 h2 leader n t0 t1 moves (i + 1) isMax alpha beta best bestMove
  else (best * 64 + bestMove, tt)

/-- Value gained by the maximizing side when `winner` takes a trick worth `p` points. -/
partial def trickGain (c : Ctx) (winner : Nat) (p : Int) : Int :=
  match c.mode with
  | .points => if winner == c.declarer then p else 0
  | .declarerTrick => if winner == c.declarer then 1 else 0
  | .defenderTrick => if winner == c.declarer then 0 else 1

end

/-- A position for the solver. -/
structure Position where
  hands : Vector CardSet 3
  leader : Seat
  /-- Cards of the current trick, in play order. -/
  table : Array Card
  declarer : Seat
  contract : Contract
  /-- Declarer points so far, including the skat in suit and grand games. -/
  declarerPoints : Nat
  declarerTricks : Nat
  defenderTricks : Nat
deriving Inhabited

namespace Position

def ofState (s : PlayState) : Position :=
  { hands := s.hands, leader := s.trick.leader, table := s.trick.cards, declarer := s.declarer
    contract := s.contract, declarerPoints := s.declarerPoints
    declarerTricks := s.declarerTricks, defenderTricks := s.defenderTricks }

def ctx (p : Position) : Ctx :=
  { rules := Rules.of p.contract.kind, declarer := p.declarer.val
    mode := Mode.ofContract p.contract }

/-- Search value of the position for the maximizing side of its mode. -/
def run (p : Position) (alpha beta : Int) : SM Int :=
  let t0 := p.table[0]?.getD default
  let t1 := p.table[1]?.getD default
  fun tt => search p.ctx tt p.hands[0].bits p.hands[1].bits p.hands[2].bits p.leader.val
    p.table.size t0 t1 alpha beta

/-- Play a card of the seat to move. -/
def play (p : Position) (c : Card) : Position :=
  let mover := p.leader + Skat.seatOf p.table.size
  let hands := p.hands.set mover (p.hands[mover].erase c)
  let table := p.table.push c
  if table.size < 3 then { p with hands, table }
  else
    let r := Rules.of p.contract.kind
    let w := p.leader + Skat.seatOf (r.trickWinner table[0]! table[1]! table[2]!)
    let pts := (CardSet.ofArray table).points
    if w == p.declarer then
      { p with hands, table := #[], leader := w, declarerPoints := p.declarerPoints + pts
               declarerTricks := p.declarerTricks + 1 }
    else { p with hands, table := #[], leader := w, defenderTricks := p.defenderTricks + 1 }

def toMove (p : Position) : Seat := p.leader + Skat.seatOf p.table.size

def legalMoves (p : Position) : CardSet :=
  (Rules.of p.contract.kind).legal p.hands[p.toMove] p.table[0]?

def isOver (p : Position) : Bool :=
  (p.hands[0] ∪ p.hands[1] ∪ p.hands[2]).isEmpty && p.table.isEmpty

end Position

/-- Does the declarer end with at least `target` card points? (points mode) -/
def atLeast (p : Position) (target : Nat) : SM Bool := do
  if p.declarerPoints ≥ target then return true
  if p.isOver then return false
  let need : Int := target - p.declarerPoints
  let v ← p.run (need - 1) need
  return v ≥ need

/-- Does the side the mode is about take a trick? (null and schwarz modes) -/
def takesTrick (p : Position) : SM Bool := do
  match Mode.ofContract p.contract with
  | .declarerTrick => if p.declarerTricks > 0 then return true
  | _ => if p.defenderTricks > 0 then return true
  if p.isOver then return false
  return (← p.run 0 1) ≥ 1

/-- Exact number of card points the declarer ends with (points mode). -/
def exactPoints (p : Position) : SM Nat := do
  if p.isOver then return p.declarerPoints
  let v ← p.run (-1) 121
  return p.declarerPoints + v.toNat

/-- Final result class of a game from the declarer's point of view. -/
inductive Outcome where
  /-- Declarer lost and got schneidered (at most 30 points), or lost a null/schwarz game. -/
  | lostSchneider
  | lost
  | won
  /-- Declarer won with schneider (at least 90 points). -/
  | wonSchneider
deriving DecidableEq, Inhabited, Repr

/-- Classify the outcome of perfect play with at most two null-window searches. -/
def outcome (p : Position) : SM Outcome := do
  match Mode.ofContract p.contract with
  | .declarerTrick => return if ← takesTrick p then .lost else .won
  | .defenderTrick => return if ← takesTrick p then .lost else .wonSchneider
  | .points =>
    let needed := if p.contract.schneiderAnnounced then 90 else 61
    if ← atLeast p 61 then
      if ← atLeast p 90 then return .wonSchneider
      else return if needed == 90 then .lost else .won
    else
      return if ← atLeast p 31 then .lost else .lostSchneider

/-- Run solver code with a fresh transposition table; also returns the visited node count. -/
def runFresh {α : Type} (x : SM α) : α × Nat :=
  let (a, tt) := x.run emptyTable
  (a, tt[0]!.toNat)

end Skat.Solver