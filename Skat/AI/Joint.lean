import Skat.AI.Infer

/-!
# Joint model of the hidden cards

The joint model is the location network with 96 more inputs: the hidden cards
already known (or assumed) to be in the next seat, the seat after and the
skat. Trained with random parts of the hidden cards revealed, it gives the
distribution of each remaining card given the placed ones, so placing the
hidden cards one after another gives whole deals with their probabilities.

Every step respects the rules: a card can only go where it may be (not to a
seat that showed out of its suit, not to a hand that is complete) and only
where the remaining cards can still be placed.

All cards here are canonical (see `canonical`) and places are relative to the
observer: 0 the next seat, 1 the seat after, 2 the skat.
-/

namespace Skat.AI

/-- A network mapping `jointInputs` to location logits. -/
abbrev JointModel := Network

/-- The hidden cards of an encoded view and where they may be. -/
structure Hidden where
  view : Array UInt32
  cards : Array Card
  /-- For every card index, a bit mask of the places it may be in. -/
  allowed : Array Nat
  capacity : Vector Nat 3
deriving Inhabited

/-- The hidden cards of a view. -/
def Hidden.ofView (v : PlayView) : Hidden := Id.run do
  let w := encodeView v
  let known := w[0]! ||| w[1]! ||| w[2]! ||| w[3]! ||| w[10]! ||| w[11]!
  let decl := (w[13]!.toNat >>> 8) &&& 3
  let opened (p : Nat) : Bool := w[11]! != 0 && decl == p + 1
  let played (p : Nat) : Nat := CardSet.size ⟨w[2 + p]!⟩
  let capacity : Vector Nat 3 :=
    #v[if opened 0 then 0 else 10 - played 0, if opened 1 then 0 else 10 - played 1,
       if w[10]! == 0 then 2 else 0]
  let cards := (CardSet.mk (~~~known)).toArray
  let mut allowed := Array.replicate 32 0
  for c in cards do
    let bit (x : UInt32) := (x >>> c.idx.toUInt32) &&& 1 != 0
    let mut mask := 0
    for p in [0:2] do
      if !bit w[8 + p]! && capacity[p]! > 0 then mask := mask ||| (1 <<< p)
    if capacity[2] > 0 then mask := mask ||| 4
    allowed := allowed.set! c.idx.toNat mask
  return { view := w, cards, allowed, capacity }

/-- Network inputs: those of the location model and the placed cards. -/
def jointInputs (h : Hidden) (placed : Vector CardSet 3) : FloatArray := Id.run do
  let mut x := modelInputs h.view
  for p in [0:3] do
    for i in [0:32] do
      x := x.push (if placed[p]!.contains (Card.ofNat i) then 1.0 else 0.0)
  return x

/--
Can the cards not yet placed still be placed? Hall's condition: for every set of places, the
cards that may only go there fit into them.
-/
def Hidden.feasible (h : Hidden) (placed : Vector CardSet 3) : Bool := Id.run do
  let all := placed[0] ∪ placed[1] ∪ placed[2]
  let free := (Array.range 3).map fun p => h.capacity[p]! - placed[p]!.size
  let mut need := Array.replicate 8 0
  for c in h.cards do
    if all.contains c then continue
    -- places still open for the card
    let mut mask := 0
    for p in [0:3] do
      if (h.allowed[c.idx.toNat]! >>> p) % 2 == 1 && free[p]! > 0 then mask := mask ||| (1 <<< p)
    if mask == 0 then return false
    need := need.modify mask (· + 1)
  for s in [1:8] do
    let mut cards := 0
    for m in [1:8] do
      if m &&& s == m then cards := cards + need[m]!
    let mut room := 0
    for p in [0:3] do
      if (s >>> p) % 2 == 1 then room := room + free[p]!
    if cards > room then return false
  return true

/--
The distribution of the place of `c` given the placed cards, from the network outputs `z` for
them; zero where it cannot go.
-/
def Hidden.distribution (h : Hidden) (z : FloatArray) (placed : Vector CardSet 3) (c : Card) :
    Vector Float 3 := Id.run do
  let i := c.idx.toNat
  let mut ok : Vector Bool 3 := #v[false, false, false]
  for p in [0:3] do
    if (h.allowed[i]! >>> p) % 2 == 1 && placed[p]!.size < h.capacity[p]! then
      let placed' := placed.set! p (placed[p]!.insert c)
      ok := ok.set! p (h.feasible placed')
  let mut top := -1.0e30
  for p in [0:3] do
    if ok[p]! then top := max top z[p * 32 + i]!
  let mut e : Vector Float 3 := #v[0.0, 0.0, 0.0]
  for p in [0:3] do
    if ok[p]! then e := e.set! p (Float.exp (z[p * 32 + i]! - top))
  let total := e[0] + e[1] + e[2]
  if total ≤ 0.0 then return e
  return e.map (· / total)

def Hidden.conditional (h : Hidden) (m : JointModel) (placed : Vector CardSet 3) (c : Card) :
    Vector Float 3 :=
  h.distribution (m.forward (jointInputs h placed)) placed c

/-- Hidden cards ordered by how sure the model is about them alone, the surest first. -/
def Hidden.order (h : Hidden) (m : JointModel) : Array Card :=
  let empty : Vector CardSet 3 := #v[∅, ∅, ∅]
  let z := m.forward (jointInputs h empty)
  let sure := h.cards.map fun c =>
    let q := h.distribution z empty c
    (c, max q[0] (max q[1] q[2]))
  (sure.qsort fun a b => a.2 > b.2).map (·.1)

/-- A deal of the hidden cards with its probability. -/
structure Placement where
  placed : Vector CardSet 3
  logProb : Float
deriving Inhabited

/-- The most likely deals of the hidden cards, by beam search with `width` beams. -/
def Hidden.top (h : Hidden) (m : JointModel) (width : Nat) (tasks : Nat := 16) :
    Array Placement := Id.run do
  let mut beams : Array Placement := #[{ placed := #v[∅, ∅, ∅], logProb := 0.0 }]
  for c in h.order m do
    let chunk := (beams.size + tasks - 1) / max 1 tasks
    let parts := (Array.range tasks).filterMap fun t =>
      let part := beams.extract (t * chunk) ((t + 1) * chunk)
      if part.isEmpty then none
      else some <| Task.spawn fun _ => part.flatMap fun b =>
        let q := h.conditional m b.placed c
        (Array.range 3).filterMap fun p =>
          if q[p]! > 0.0 then
            some { placed := b.placed.set! p (b.placed[p]!.insert c)
                   logProb := b.logProb + Float.log q[p]! }
          else none
    let next := parts.flatMap Task.get
    beams := (next.qsort fun a b => a.logProb > b.logProb).extract 0 width
  return beams

/-- Draw a deal of the hidden cards from the joint model. -/
def Hidden.sample (h : Hidden) (m : JointModel) (order : Array Card) (g : Rng) :
    Vector CardSet 3 × Rng := Id.run do
  let mut placed : Vector CardSet 3 := #v[∅, ∅, ∅]
  let mut g := g
  for c in order do
    let q := h.conditional m placed c
    let (u, g') := g.unit
    g := g'
    let p : Nat := if u < q[0] then 0 else if u < q[0] + q[1] then 1 else 2
    -- guard against rounding: only allowed places
    let p : Nat := if q[p]! > 0.0 then p else if q[0] > 0.0 then 0 else if q[1] > 0.0 then 1
      else 2
    placed := placed.set! p (placed[p]!.insert c)
  return (placed, g)

/--
How often each hidden card is in each place in `n` deals drawn from the joint model, indexed
by place * 32 + card.
-/
def Hidden.marginals (h : Hidden) (m : JointModel) (n : Nat) (seed : Nat) (tasks : Nat := 16) :
    FloatArray := Id.run do
  let order := h.order m
  let per := (n + tasks - 1) / max 1 tasks
  let parts := (Array.range tasks).map fun t => Task.spawn fun _ => Id.run do
    let mut g := Rng.ofSeed (seed * 1000 + t)
    let mut counts := Array.replicate 96 0
    for _ in [0:per] do
      let (placed, g') := h.sample m order g
      g := g'
      for p in [0:3] do
        for c in placed[p]! do counts := counts.modify (p * 32 + c.idx.toNat) (· + 1)
    return counts
  let mut total := Array.replicate 96 0
  for t in parts do
    total := (Array.range 96).map fun i => total[i]! + t.get[i]!
  return FloatArray.mk (total.map fun k => k.toFloat / (per * tasks).toFloat)

/-- The world of a view in which the hidden cards are `placed` (canonical, relative places). -/
def Hidden.world (v : PlayView) (placed : Vector CardSet 3) : World :=
  let canon := canonical v.contract.kind
  let base := (Sampler.ofView v).base
  let (next, after) := (v.seat + seatOf 1, v.seat + seatOf 2)
  let hands := base.hands
    |>.set next (base.hands[next] ∪ canon placed[0])
    |>.set after (base.hands[after] ∪ canon placed[1])
  { hands, skat := base.skat ∪ canon placed[2] }

/-- `n` worlds of a view drawn from the joint model. -/
def jointWorlds (m : JointModel) (v : PlayView) (n seed : Nat) (tasks : Nat := 16) :
    Array World :=
  let h := Hidden.ofView v
  let order := h.order m
  let per := (n + tasks - 1) / max 1 tasks
  let parts := (Array.range tasks).map fun t => Task.spawn fun _ => Id.run do
    let mut g := Rng.ofSeed (seed * 1000 + t)
    let mut out := #[]
    for _ in [0:per] do
      let (placed, g') := h.sample m order g
      g := g'
      out := out.push (Hidden.world v placed)
    return out
  (parts.flatMap Task.get).extract 0 n

end Skat.AI