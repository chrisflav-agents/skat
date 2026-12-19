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

Speedups, measured with `skat-bench`:

* Hands are 64-bit masks over a strength-ordered layout (see `Layout`): trick
  winners are position comparisons and following suit is a byte mask.
* Transposition table at trick boundaries with exact canonical keys: in every
  run of adjacent, equally valuable cards (7-8-9, the jacks, a whole suit in
  null) only the order of owners matters, so such positions share an entry.
  Entries store bounds and the best move, which is searched first.
* Bounds at every trick start from sure points: the unbroken run of top trumps
  of one side wins its tricks together with the opponents' lowest cards, and
  the side on lead can cash its top cards in plain suits while no opponent
  with trumps runs out of them.
* Equivalent-card pruning (adjacent cards of one player in a group with equal
  points), heuristic choice of the first move, the exact last trick.
* No allocation in the search: the table is threaded explicitly, results come
  back through reserved table slots, moves are selected lazily from a mask, and
  tables are reused across searches by generation (`runReusing`).

Null-window searches (`atLeast`) are much cheaper than exact values and are
what the players use.
-/

namespace Skat.Solver

inductive Mode where
  | points | declarerTrick | defenderTrick
deriving DecidableEq, Inhabited, Repr

def Mode.ofContract (c : Contract) : Mode :=
  match c.kind with
  | .null => .declarerTrick
  | _ => if c.schwarzAnnounced then .defenderTrick else .points

/-! ## Strength-order layout

The solver works on 64-bit masks of *positions* instead of cards. Every plain
suit occupies its own byte (bytes 0-3, by suit), its cards ordered by
strength; trumps occupy bytes 4 (the trump suit without jacks) and 5 (the
jacks). Thus a higher position within a group is a stronger card, a position
is trump iff it is at least 32, and following suit is a byte mask.
-/

/-- Group (plain suit 0-3, or 4 for trump) of a position. -/
@[inline] def groupOfPos (p : Nat) : Nat := if p ≥ 32 then 4 else p / 8

/-- Strength of a position within its group, for move ordering. -/
@[inline] def powerOfPos (p : Nat) : Nat :=
  if p ≥ 40 then p - 20 else if p ≥ 32 then p - 32 else p % 8

@[inline] def popCount64 (x : UInt64) : Nat :=
  popCount32 x.toUInt32 + popCount32 (x >>> (32 : UInt64)).toUInt32

@[inline] def lowestBit64 (x : UInt64) : Nat :=
  let lo := x.toUInt32
  if lo != 0 then lowestBit32 lo else 32 + lowestBit32 (x >>> (32 : UInt64)).toUInt32

@[inline] def highestBit64 (x : UInt64) : Nat :=
  let hi := (x >>> (32 : UInt64)).toUInt32
  if hi != 0 then 32 + highestBit32 hi else highestBit32 x.toUInt32

/-- `pext8[256 * m + x]`: the bits of `x` at the set bits of `m`, packed to the bottom. -/
def pext8 : ByteArray := Id.run do
  let mut out := ByteArray.mk (Array.replicate 65536 0)
  for m in [0:256] do
    for x in [0:256] do
      let mut r := 0
      let mut k := 0
      for b in [0:8] do
        if (m >>> b) % 2 == 1 then
          if (x >>> b) % 2 == 1 then r := r ||| (1 <<< k)
          k := k + 1
      out := out.set! (256 * m + x) (UInt8.ofNat r)
  return out

/-- `pdep8[256 * m + x]`: the low bits of `x` scattered to the set bits of `m`. -/
def pdep8 : ByteArray := Id.run do
  let mut out := ByteArray.mk (Array.replicate 65536 0)
  for m in [0:256] do
    for x in [0:256] do
      let mut r := 0
      let mut k := 0
      for b in [0:8] do
        if (m >>> b) % 2 == 1 then
          if (x >>> k) % 2 == 1 then r := r ||| (1 <<< b)
          k := k + 1
      out := out.set! (256 * m + x) (UInt8.ofNat r)
  return out

structure Layout where
  /-- Position of every card. -/
  pos : Array Nat
  /-- Card at every position (48 positions). -/
  card : Array Card
  /-- Positions of each group. -/
  groupMask : Array UInt64
  /-- Card points at every position. -/
  points : Array Nat
  /-- Positions of aces, tens, kings, queens and jacks. -/
  ace : UInt64
  ten : UInt64
  king : UInt64
  queen : UInt64
  jack : UInt64
  /--
  Equal runs as `(byte, mask)`: positions in one byte, adjacent within their
  group and worth the same. With card points in `pointRuns` (7-8-9, the jacks),
  ignoring them in `trickRuns` (whole bytes).
  -/
  pointRuns : Array (Nat × Nat)
  trickRuns : Array (Nat × Nat)
deriving Inhabited

namespace Layout

private def build (kind : GameKind) : Layout := Id.run do
  let r := Rules.of kind
  let mut pos : Array Nat := Array.replicate 32 0
  for c in Card.all do
    let p :=
      if r.isTrump c then
        if c.rank == .jack then 40 + c.suit.toNat else 32 + c.rank.toNat
      else 8 * c.suit.toNat + r.powerOf c
    pos := pos.set! c.toNat p
  let mut card : Array Card := Array.replicate 48 default
  let mut groupMask : Array UInt64 := Array.replicate 5 0
  let mut points : Array Nat := Array.replicate 48 0
  for c in Card.all do
    let p := pos[c.toNat]!
    card := card.set! p c
    groupMask := groupMask.modify (groupOfPos p) (· ||| ((1 : UInt64) <<< UInt64.ofNat p))
    points := points.set! p c.points
  let maskOf (rank : Rank) : UInt64 := (CardSet.ofRank rank).foldl
    (fun m c => m ||| ((1 : UInt64) <<< UInt64.ofNat pos[c.toNat]!)) 0
  let used (byte : Nat) : Nat := ((groupMask[groupOfPos (8 * byte)]! >>> UInt64.ofNat (8 * byte))
    &&& 0xFF).toNat
  let bytes := (List.range 6).filter (used · != 0)
  let pointRuns := bytes.toArray.map fun b =>
    -- 7, 8, 9 are the three lowest cards of a suit byte; jacks fill byte 5
    if b == 5 then (b, used b) else (b, used b &&& 0x07)
  let pointRuns := if kind == .null then #[] else pointRuns
  let trickRuns := bytes.toArray.map fun b => (b, used b)
  return { pos, card, groupMask, points, ace := maskOf .ace, ten := maskOf .ten
           king := maskOf .king, queen := maskOf .queen, jack := maskOf .jack
           pointRuns, trickRuns }

def table : Array Layout := GameKind.all.map build

def of (kind : GameKind) : Layout := table[kind.index]!

/-- Position mask of a card set. -/
def toPos (l : Layout) (s : CardSet) : UInt64 :=
  s.foldl (fun m c => m ||| ((1 : UInt64) <<< UInt64.ofNat l.pos[c.toNat]!)) 0

@[inline] def pointsOf (l : Layout) (m : UInt64) : Nat :=
  11 * popCount64 (m &&& l.ace) + 10 * popCount64 (m &&& l.ten) + 4 * popCount64 (m &&& l.king)
    + 3 * popCount64 (m &&& l.queen) + 2 * popCount64 (m &&& l.jack)

end Layout

structure Ctx where
  layout : Layout
  declarer : Nat
  mode : Mode
  /-- Equal runs used for the transposition table key (depends on the mode). -/
  runs : Array (Nat × Nat)
deriving Inhabited

/--
Transposition table. Entry `i` occupies slots `8i` to `8i + 7`: the canonical
remaining positions and hands of seats 0 and 1 as 64-bit words split in two
slots each, and an info word (valid bit, best move, leader, lower and upper
bound). Entries 0 and 1 are reserved scratch space: slot 0 counts visited
nodes, slot 1 holds log2 of the number of entries, slots 2 and 3 pass results
(see `withResult`) and slots 4-9 the canonical key. `UInt32` array elements are
unboxed scalars, so none of this allocates.
-/
abbrev TT := Array UInt32

/-- Solver computations thread the transposition table. -/
abbrev SM := StateM TT

/--
log2 of the table size for a search over `cards` cards: large searches need a
large table, small ones must not pay for clearing one.
-/
def tableBits (cards : Nat) : Nat := min 19 (max 9 (cards * 2 / 3))

/-- An empty table for a search over `cards` cards. -/
def emptyTable (cards : Nat := 32) : TT :=
  let bits := tableBits cards
  (Array.replicate (8 * 2 ^ bits) 0).set! 1 (UInt32.ofNat bits)

@[inline] private def slot (tt : TT) (r k0 k1 : UInt64) (leader : Nat) : Nat :=
  let key := r * 0x9E3779B97F4A7C15 + k0 * 0xC2B2AE3D27D4EB4F + k1 * 0x165667B19E3779F9
    + leader.toUInt64
  let mixed := (key ^^^ (key >>> (29 : UInt64))) * 0xBF58476D1CE4E5B9
  let h := mixed >>> ((64 : UInt64) - tt[1]!.toUInt64)
  8 * max 2 h.toNat

@[inline] private def lo32 (x : UInt64) : UInt32 := x.toUInt32
@[inline] private def hi32 (x : UInt64) : UInt32 := (x >>> (32 : UInt64)).toUInt32
@[inline] private def word (tt : TT) (i : Nat) : UInt64 :=
  tt[i]!.toUInt64 ||| (tt[i + 1]!.toUInt64 <<< (32 : UInt64))
@[inline] private def setWord (tt : TT) (i : Nat) (x : UInt64) : TT :=
  (tt.set! i (lo32 x)).set! (i + 1) (hi32 x)

/-- Scratch slots of the canonical key (remaining positions, seat 0, seat 1). -/
def keySlot : Nat := 4

/-- Slot of the table generation; entries of other generations are ignored. -/
def generationSlot : Nat := 10

/-- The owners of the present positions of a run byte, in order, moved to `low`. -/
@[inline] private def deposit (present low x : Nat) : Nat :=
  (pdep8.get! (256 * low + (pext8.get! (256 * present + x)).toNat)).toNat

/--
Compress the remaining positions of every equal run to the bottom of the run;
the canonical words are written to the key slots of the table.
-/
private partial def canonicalLoop (runs : Array (Nat × Nat)) (i : Nat) (r k0 k1 : UInt64)
    (tt : TT) : TT :=
  if h : i < runs.size then
    let (byte, mask) := runs[i]
    let shift := UInt64.ofNat (8 * byte)
    let present := ((r >>> shift) &&& 0xFF).toNat &&& mask
    let k := popCount32 (UInt32.ofNat present)
    -- the bottom k positions of the run
    let low := (pdep8.get! (256 * mask + (((1 : UInt32) <<< k.toUInt32) - 1).toNat)).toNat
    if present == low then canonicalLoop runs (i + 1) r k0 k1 tt
    else
      let clear := ~~~((UInt64.ofNat mask) <<< shift)
      let d0 := deposit present low ((k0 >>> shift) &&& 0xFF).toNat
      let d1 := deposit present low ((k1 >>> shift) &&& 0xFF).toNat
      canonicalLoop runs (i + 1) ((r &&& clear) ||| ((UInt64.ofNat low) <<< shift))
        ((k0 &&& clear) ||| ((UInt64.ofNat d0) <<< shift))
        ((k1 &&& clear) ||| ((UInt64.ofNat d1) <<< shift)) tt
  else setWord (setWord (setWord tt keySlot r) (keySlot + 2) k0) (keySlot + 4) k1

/--
The unbroken run of highest remaining trumps held by `side`, packed as
`points * 64 + count`. Each of these trumps wins the trick it is played in.
-/
private partial def topTrumps (c : Ctx) (trumps side : UInt64) (acc : Nat) : Nat :=
  if trumps == 0 then acc
  else
    let p := highestBit64 trumps
    if (side >>> UInt64.ofNat p) &&& 1 == 0 then acc
    else
      topTrumps c (trumps &&& ~~~((1 : UInt64) <<< UInt64.ofNat p)) side
        (acc + 64 * c.layout.points[p]! + 1)

/-- Points of the leader's unbroken run of top cards in one group, at most `k` of them. -/
private partial def topRun (c : Ctx) (cards leaderHand : UInt64) (k acc : Nat) : Nat :=
  if cards == 0 || k == 0 then acc
  else
    let p := highestBit64 cards
    if (leaderHand >>> UInt64.ofNat p) &&& 1 == 0 then acc
    else
      topRun c (cards &&& ~~~((1 : UInt64) <<< UInt64.ofNat p)) leaderHand (k - 1)
        (acc + c.layout.points[p]!)

/--
Points the leader can cash in plain suits from group `gi` on: in every plain
group the leader's unbroken run of top cards wins trick after trick, as long
as no opponent who still has trumps runs out of the suit. Opponents without
trumps never ruff.
-/
private partial def cashablePoints (c : Ctx) (remaining leaderHand o1 o2 : UInt64) (gi acc : Nat) :
    Nat :=
  if gi ≥ 4 then acc
  else
    let g := remaining &&& c.layout.groupMask[gi]!
    if g &&& leaderHand == 0 then cashablePoints c remaining leaderHand o1 o2 (gi + 1) acc
    else
      let trumpMask := c.layout.groupMask[4]!
      let l1 := if o1 &&& trumpMask == 0 then 8 else popCount64 (o1 &&& g)
      let l2 := if o2 &&& trumpMask == 0 then 8 else popCount64 (o2 &&& g)
      cashablePoints c remaining leaderHand o1 o2 (gi + 1) (topRun c g leaderHand (min l1 l2) acc)

/-- The sum of the `k` lowest card points in a hand. -/
@[inline] private def lowestPoints (l : Layout) (hand : UInt64) (k : Nat) : Nat :=
  if k == 0 then 0
  else
    let jacks := popCount64 (hand &&& l.jack)
    let queens := popCount64 (hand &&& l.queen)
    let kings := popCount64 (hand &&& l.king)
    let tens := popCount64 (hand &&& l.ten)
    let blanks := popCount64 hand - jacks - queens - kings - tens - popCount64 (hand &&& l.ace)
    if k ≤ blanks then 0
    else
      let k := k - blanks
      if k ≤ jacks then 2 * k
      else
        let k := k - jacks
        if k ≤ queens then 2 * jacks + 3 * k
        else
          let k := k - queens
          if k ≤ kings then 2 * jacks + 3 * queens + 4 * k
          else
            let k := k - kings
            let base := 2 * jacks + 3 * queens + 4 * kings
            if k ≤ tens then base + 10 * k else base + 10 * tens + 11 * (k - tens)

@[inline] private def handOf (h0 h1 h2 : UInt64) (seat : Nat) : UInt64 :=
  if seat == 0 then h0 else if seat == 1 then h1 else h2

@[inline] private def bit (p : Nat) : UInt64 := (1 : UInt64) <<< UInt64.ofNat p

@[inline] private def pts (c : Ctx) (p : Nat) : Int := ((c.layout.points[p]! : Nat) : Int)

/-- Does position `p` beat the currently winning position `w`? -/
@[inline] private def beats (p w : Nat) : Bool :=
  let gp := groupOfPos p
  let gw := groupOfPos w
  if gp == gw then p > w else gp == 4

/-- Position (0-2) of the winning card of a complete trick, in play order. -/
@[inline] private def trickWinner (a b d : Nat) : Nat :=
  if beats b a then (if beats d b then 2 else 1) else (if beats d a then 2 else 0)

/-- Heuristic score of a move; higher scores are searched first. -/
@[inline] private def moveScore (c : Ctx) (m : Nat) (moverDecl partnerWinning : Bool) (n : Nat)
    (winPos : Nat) : Int :=
  let p : Int := powerOfPos m
  let trump : Int := if m ≥ 32 then 1 else 0
  if c.mode == .declarerTrick then
    if n == 0 then (if moverDecl then -p else p)
    else
      let win := beats m winPos
      if moverDecl then (if win then -100 + p else p) else (if win then 50 - p else -p)
  else if n == 0 then
    -- the declarer draws trumps from the top; defenders lead plain aces and tens first
    if moverDecl then trump * 30 + p + pts c m else pts c m * 2 + p - trump * 40
  else
    let win := beats m winPos
    if partnerWinning then (if win && n == 2 then 0 else 4 * pts c m - p)
    else if win then 200 + pts c m * 2 - p - trump * 20
    else -4 * pts c m - p - trump * 20

/--
Mask of representatives of the mover's legal positions: a position is skipped
when the next lower position still in play in its group is also the mover's
and worth the same, since playing either then leads to equivalent positions.
-/
private partial def representatives (c : Ctx) (legal relevant rest acc : UInt64) : UInt64 :=
  if rest == 0 then acc
  else
    let p := lowestBit64 rest
    let rest := rest &&& (rest - 1)
    let below := relevant &&& c.layout.groupMask[groupOfPos p]! &&& (bit p - 1)
    let skip :=
      below != 0 &&
        let q := highestBit64 below
        (legal >>> UInt64.ofNat q) &&& 1 != 0 && (c.mode != .points || pts c q == pts c p)
    representatives c legal relevant rest (if skip then acc else acc ||| bit p)

/--
The most promising move among the candidates (by `moveScore`, ties to the
higher position). Moves are selected lazily: most nodes cut off after the
first move, so sorting all of them would be wasted work.
-/
private partial def pickBest (c : Ctx) (cands : UInt64) (moverDecl partnerWinning : Bool)
    (n winPos best : Nat) (bestScore : Int) : Nat :=
  if cands == 0 then best
  else
    let p := lowestBit64 cands
    let sc := moveScore c p moverDecl partnerWinning n winPos
    let cands := cands &&& (cands - 1)
    if sc ≥ bestScore then pickBest c cands moverDecl partnerWinning n winPos p sc
    else pickBest c cands moverDecl partnerWinning n winPos best bestScore

/-! Results are passed back through slots 2 (value + 1000) and 3 (best move) of
the table instead of a pair, so the recursion does not allocate. -/

@[inline] private def withResult (tt : TT) (v : Int) (move : Nat := 0) : TT :=
  (tt.set! 2 (UInt32.ofNat (v + 1000).toNat)).set! 3 (UInt32.ofNat move)

@[inline] def resultOf (tt : TT) : Int := ((tt[2]!.toNat : Nat) : Int) - 1000

@[inline] private def resultMove (tt : TT) : Nat := tt[3]!.toNat

mutual

/--
Value of the position for the maximizing side (see `Mode`), fail-soft alpha-beta,
returned in the table (`resultOf`). Hands are position masks; `n` cards of the
current trick are on the table: `t0` (led by `leader`) and `t1`.
-/
partial def search (c : Ctx) (tt : TT) (h0 h1 h2 : UInt64) (rp leader n t0 t1 : Nat)
    (alpha beta : Int) : TT :=
  let tt := tt.modify 0 (· + 1)
  let remaining := h0 ||| h1 ||| h2
  if n != 0 then searchMoves c tt h0 h1 h2 rp leader n t0 t1 alpha beta 64
  else if remaining == 0 then withResult tt 0
  else if popCount64 h0 == 1 then
    -- last trick: no choices left
    let a := lowestBit64 (handOf h0 h1 h2 leader)
    let b := lowestBit64 (handOf h0 h1 h2 ((leader + 1) % 3))
    let d := lowestBit64 (handOf h0 h1 h2 ((leader + 2) % 3))
    let w := (leader + trickWinner a b d) % 3
    withResult tt (trickGain c w (pts c a + pts c b + pts c d))
  else
    -- bounds from the points the declarer's side or the defenders surely take
    let trumps := remaining &&& c.layout.groupMask[4]!
    let declHand := handOf h0 h1 h2 c.declarer
    let isPoints := c.mode == .points
    let defHands := remaining &&& ~~~declHand
    -- each of the declarer's top trumps wins a trick with a card of each defender;
    -- the defenders' top trumps win at least half as many tricks, each with a card
    -- of the declarer
    let d1 := handOf h0 h1 h2 ((c.declarer + 1) % 3)
    let d2 := handOf h0 h1 h2 ((c.declarer + 2) % 3)
    -- only the side with the highest trump has a run of top trumps
    let declTop := trumps != 0 && (declHand >>> UInt64.ofNat (highestBit64 trumps)) &&& 1 != 0
    let td := if isPoints && declTop then topTrumps c trumps declHand 0 else 0
    let tf := if isPoints && trumps != 0 && !declTop then topTrumps c trumps defHands 0 else 0
    let kd := td % 64
    let kf := (tf % 64 + 1) / 2
    -- quick tricks of the side on lead in plain suits
    let leadHand := handOf h0 h1 h2 leader
    let cash : Int :=
      if !isPoints then 0
      else if leader == c.declarer then cashablePoints c remaining leadHand d1 d2 0 0
      else cashablePoints c remaining leadHand declHand 0 0 0
    let leaderDecl := leader == c.declarer
    let sureDecl : Int := td / 64 + lowestPoints c.layout d1 kd + lowestPoints c.layout d2 kd
      + (if leaderDecl then cash else 0)
    let sureDef : Int := tf / 64 + lowestPoints c.layout declHand kf
      + (if leaderDecl then 0 else cash)
    let upper : Int := if isPoints then (rp : Int) - sureDef else 1
    if alpha ≥ upper then withResult tt upper
    else if beta ≤ sureDecl then withResult tt sureDecl
    else
      -- info word: valid bit 31, generation in bits 25-30, best move + 1 in bits 18-24,
      -- leader in bits 16-17, lower bound in bits 8-15, upper bound in bits 0-7
      let tt := canonicalLoop c.runs 0 remaining h0 h1 tt
      let kr := word tt keySlot
      let k0 := word tt (keySlot + 2)
      let k1 := word tt (keySlot + 4)
      let i := slot tt kr k0 k1 leader
      let tag : UInt32 := (0x80000000 : UInt32) ||| (tt[generationSlot]! <<< (25 : UInt32))
        ||| (leader.toUInt32 <<< (16 : UInt32))
      let info := tt[i + 6]!
      let hit := tt[i]! == lo32 kr && tt[i + 1]! == hi32 kr && tt[i + 2]! == lo32 k0
        && tt[i + 3]! == hi32 k0 && tt[i + 4]! == lo32 k1 && tt[i + 5]! == hi32 k1
        && info &&& 0xFE030000 == tag
      let lo : Int := if hit then ((info >>> 8) &&& 0xFF).toNat else 0
      let hi : Int := if hit then (info &&& 0xFF).toNat else upper
      let ttMove := if hit then ((info >>> 18) &&& 0x7F).toNat - 1 else 64
      let ttMove := if ttMove > 64 then 64 else ttMove
      if lo ≥ beta then withResult tt lo
      else if hi ≤ alpha then withResult tt hi
      else if lo == hi then withResult tt lo
      else
        let a := max alpha lo
        let b := min beta hi
        let tt := searchMoves c tt h0 h1 h2 rp leader 0 t0 t1 a b ttMove
        let v := resultOf tt
        let move := resultMove tt
        let lo := if v ≤ a then lo else if v ≥ b then max lo v else v
        let hi := if v ≤ a then min hi v else if v ≥ b then hi else v
        let info := tag ||| (UInt32.ofNat (move + 1) <<< 18) ||| (UInt32.ofNat lo.toNat <<< 8)
          ||| UInt32.ofNat hi.toNat
        let tt := ((((tt.set! i (lo32 kr)).set! (i + 1) (hi32 kr)).set! (i + 2) (lo32 k0)).set!
          (i + 3) (hi32 k0))
        (((tt.set! (i + 4) (lo32 k1)).set! (i + 5) (hi32 k1)).set! (i + 6) info)

/-- Search the moves of the seat to move; the result also carries the best move. -/
partial def searchMoves (c : Ctx) (tt : TT) (h0 h1 h2 : UInt64) (rp leader n t0 t1 : Nat)
    (alpha beta : Int) (ttMove : Nat) : TT :=
  let mover := (leader + n) % 3
  let hand := handOf h0 h1 h2 mover
  let legal : UInt64 :=
    if n == 0 then hand
    else
      let f := hand &&& c.layout.groupMask[groupOfPos t0]!
      if f == 0 then hand else f
  let onTable : UInt64 := if n == 0 then 0 else if n == 1 then bit t0 else bit t0 ||| bit t1
  let cands := representatives c legal (h0 ||| h1 ||| h2 ||| onTable) legal 0
  let moverDecl := mover == c.declarer
  let second := n == 2 && beats t1 t0
  let winPos := if second then t1 else t0
  let winSeat := (leader + (if second then 1 else 0)) % 3
  let partnerWinning := n > 0 && ((winSeat == c.declarer) == moverDecl)
  let isMax := (c.mode == .points) == moverDecl
  -- the table move goes first
  let first :=
    if ttMove < 64 && (cands >>> UInt64.ofNat ttMove) &&& 1 != 0 then ttMove
    else pickBest c cands moverDecl partnerWinning n winPos 0 (-100000)
  moveLoop c tt h0 h1 h2 rp leader n t0 t1 cands first moverDecl partnerWinning winPos isMax alpha
    beta (if isMax then -1 else 1000) 0

/-- Search move `m`, then the remaining candidates. -/
partial def moveLoop (c : Ctx) (tt : TT) (h0 h1 h2 : UInt64) (rp leader n t0 t1 : Nat)
    (cands : UInt64) (m : Nat) (moverDecl partnerWinning : Bool) (winPos : Nat) (isMax : Bool)
    (alpha beta best : Int) (bestMove : Nat) : TT :=
  let mover := (leader + n) % 3
  let clear := ~~~(bit m)
  let g0 := if mover == 0 then h0 &&& clear else h0
  let g1 := if mover == 1 then h1 &&& clear else h1
  let g2 := if mover == 2 then h2 &&& clear else h2
  -- card points left in the hands
  let rp' := rp - c.layout.points[m]!
  let tt :=
    if n == 0 then search c tt g0 g1 g2 rp' leader 1 m m alpha beta
    else if n == 1 then search c tt g0 g1 g2 rp' leader 2 t0 m alpha beta
    else
      let w := (leader + trickWinner t0 t1 m) % 3
      let gain := trickGain c w (pts c t0 + pts c t1 + pts c m)
      if c.mode != .points && gain == 1 then withResult tt 1
      else if (g0 ||| g1 ||| g2) == 0 then withResult tt gain
      else
        let tt := search c tt g0 g1 g2 rp' w 0 m m (alpha - gain) (beta - gain)
        withResult tt (gain + resultOf tt)
  let v := resultOf tt
  let improved := if isMax then v > best else v < best
  let best := if improved then v else best
  let bestMove := if improved then m else bestMove
  let alpha := if isMax then max alpha best else alpha
  let beta := if isMax then beta else min beta best
  let cands := cands &&& clear
  if alpha ≥ beta || cands == 0 then withResult tt best bestMove
  else
    -- most nodes that get here search every move, so order the rest cheaply
    let next := lowestBit64 cands
    moveLoop c tt h0 h1 h2 rp leader n t0 t1 cands next moverDecl partnerWinning winPos isMax alpha
      beta best bestMove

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
  let layout := Layout.of p.contract.kind
  let mode := Mode.ofContract p.contract
  { layout, declarer := p.declarer.val, mode
    runs := if mode == .points then layout.pointRuns else layout.trickRuns }

/-- Search value of the position for the maximizing side of its mode. -/
def run (p : Position) (alpha beta : Int) : SM Int :=
  let c := p.ctx
  let l := c.layout
  let t0 := l.pos[(p.table[0]?.getD default).toNat]!
  let t1 := l.pos[(p.table[1]?.getD default).toNat]!
  fun tt =>
    let h0 := l.toPos p.hands[0]
    let h1 := l.toPos p.hands[1]
    let h2 := l.toPos p.hands[2]
    let tt := search c tt h0 h1 h2 (l.pointsOf (h0 ||| h1 ||| h2))
      p.leader.val p.table.size t0 t1 alpha beta
    (resultOf tt, tt)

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
    if p.isOver then
      let d := p.declarerPoints
      return if d ≥ 90 then .wonSchneider else if d ≤ 30 then .lostSchneider
        else if d ≥ needed then .won else .lost
    -- the null-window search is fail-soft: its value bounds the result beyond the
    -- window, which sometimes decides the schneider question without a second search
    let d : Int := p.declarerPoints
    let v := d + (← p.run (60 - d) (61 - d))
    if v ≥ 61 then
      if v ≥ 90 || (← atLeast p 90) then return .wonSchneider
      else return if needed == 90 then .lost else .won
    else
      return if v ≤ 30 || !(← atLeast p 31) then .lostSchneider else .lost

/-- Run solver code with a fresh transposition table; also returns the visited node count. -/
def runFresh {α : Type} (x : SM α) (cards : Nat := 32) : α × Nat :=
  let (a, tt) := x.run (emptyTable cards)
  (a, tt[0]!.toNat)

/--
Run solver code with a table left over from an earlier search of the same size,
avoiding a new allocation. Bumping the generation invalidates all old entries;
only every 64th reuse clears the table.
-/
def runReusing {α : Type} (tt : TT) (x : SM α) : α × TT :=
  let gen := tt[generationSlot]! + 1
  let tt := if gen < 64 then tt.set! generationSlot gen
    else (tt.mapIdx fun i v => if i == 1 then v else 0)
  x.run (tt.set! 0 0)

end Skat.Solver