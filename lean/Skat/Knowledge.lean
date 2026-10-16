import Skat.State

/-!
# What a player knows, and sampling consistent worlds

`PlayView` is everything a seat can see during the card play. From it we derive
which cards are still hidden, how many each place (other hands, skat) holds and
which suits a seat has shown out of. `Sampler` draws card distributions that
are consistent with this knowledge, exactly uniformly: cards are grouped by the
set of places that may hold them, all ways of splitting the group sizes among
the places are enumerated with their multinomial weights, and a split is drawn
before shuffling within each group.
-/

namespace Skat

/-- Everything a seat can see during the card play. -/
structure PlayView where
  seat : Seat
  hand : CardSet
  declarer : Seat
  contract : Contract
  bid : Nat
  tricks : Array Trick
  trick : Trick
  /-- The skat, if this seat knows it (the declarer after picking it up). -/
  skat : Option CardSet
  /-- The declarer's remaining cards in an ouvert game. -/
  openHand : Option CardSet
  /-- Highest value each seat bid or held in the auction (0 if it never did). -/
  auction : Vector Nat 3
deriving Inhabited

namespace PlayView

def rules (v : PlayView) : Rules := Rules.of v.contract.kind

def legalMoves (v : PlayView) : CardSet := v.rules.legal v.hand v.trick.lead?

def allTricks (v : PlayView) : Array Trick :=
  if v.trick.cards.isEmpty then v.tricks else v.tricks.push v.trick

/-- Cards played so far by each seat. -/
def playedBy (v : PlayView) : Vector CardSet 3 := Id.run do
  let mut res : Vector CardSet 3 := #v[∅, ∅, ∅]
  for t in v.allTricks do
    for i in [0:t.cards.size] do
      let s := t.seatOf i
      res := res.set s (res[s].insert t.cards[i]!)
  return res

def played (v : PlayView) : CardSet :=
  let p := v.playedBy
  p[0] ∪ p[1] ∪ p[2]

/-- Cards each seat cannot hold, because it did not follow suit. -/
def shownOut (v : PlayView) : Vector CardSet 3 := Id.run do
  let r := v.rules
  let mut res : Vector CardSet 3 := #v[∅, ∅, ∅]
  for t in v.allTricks do
    let some lead := t.lead? | continue
    let follow := r.followMask lead
    for i in [1:t.cards.size] do
      if !follow.contains t.cards[i]! then
        let s := t.seatOf i
        res := res.set s (res[s] ∪ follow)
  return res

/-- Card points and tricks the declarer has won so far (without the skat). -/
def declarerScore (v : PlayView) : Nat × Nat × Nat := Id.run do
  let r := v.rules
  let mut pts := 0
  let mut dt := 0
  let mut ft := 0
  for t in v.tricks do
    let w := t.seatOf (r.trickWinner t.cards[0]! t.cards[1]! t.cards[2]!)
    if w == v.declarer then
      pts := pts + (CardSet.ofArray t.cards).points
      dt := dt + 1
    else ft := ft + 1
  return (pts, dt, ft)

end PlayView

/-- A complete guess of the hidden cards. -/
structure World where
  hands : Vector CardSet 3
  skat : CardSet
deriving Inhabited

/-- A place hidden cards can be in. -/
structure Place where
  /-- Seat 0-2, or 3 for the skat. -/
  target : Nat
  capacity : Nat
  forbidden : CardSet
deriving Inhabited, Repr

/-- One way of splitting every card group among the places, with its weight. -/
structure Split where
  weight : Float
  /-- For every group (indexed like `Sampler.groups`), how many cards go to each place. -/
  counts : Array (Array Nat)
deriving Inhabited

structure Sampler where
  places : Array Place
  /-- The fixed part of every world: known hands and skat. -/
  base : World
  /-- Hidden cards grouped by the set of places (bit mask) that may hold them. -/
  groups : Array (Nat × Array Card)
  splits : Array Split
  totalWeight : Float
deriving Inhabited

namespace Sampler

private def binomial (n k : Nat) : Float := Id.run do
  let mut r := 1.0
  for i in [0:k] do
    r := r * (n - i).toFloat / (i + 1).toFloat
  return r

/-- Enumerate all splits of the groups `gs[i:]` given remaining place capacities. -/
private partial def enumerate (places : Nat) (gs : Array (Nat × Nat)) (i : Nat)
    (caps : Array Nat) : Array (Float × List (Array Nat)) :=
  if h : i < gs.size then
    let (mask, n) := gs[i]
    -- distribute n cards among the places in mask
    let rec go (p : Nat) (left : Nat) (caps : Array Nat) (row : Array Nat) (w : Float) :
        Array (Float × List (Array Nat)) :=
      if p + 1 ≥ places then
        -- the last place in the mask takes the rest
        if left == 0 then
          (enumerate places gs (i + 1) caps).map fun (w', rows) => (w * w', row :: rows)
        else if (mask >>> p) % 2 == 1 && left ≤ caps[p]! then
          let caps := caps.set! p (caps[p]! - left)
          let row := row.set! p left
          (enumerate places gs (i + 1) caps).map fun (w', rows) => (w * w', row :: rows)
        else #[]
      else if (mask >>> p) % 2 == 0 then go (p + 1) left caps row w
      else Id.run do
        let mut out := #[]
        for k in [0:min left caps[p]! + 1] do
          out := out ++ go (p + 1) (left - k) (caps.set! p (caps[p]! - k)) (row.set! p k)
            (w * binomial left k)
        return out
    go 0 n caps (Array.replicate places 0) 1.0
  else
    if caps.all (· == 0) then #[(1.0, [])] else #[]

def create (places : Array Place) (base : World) (hidden : CardSet) : Sampler := Id.run do
  let np := places.size
  let mut byMask : Array (Array Card) := Array.replicate (2 ^ np) #[]
  for c in hidden do
    let mut mask := 0
    for p in [0:np] do
      if !places[p]!.forbidden.contains c then mask := mask ||| (1 <<< p)
    -- inconsistent knowledge should not happen; fall back to "anywhere"
    if mask == 0 then mask := 2 ^ np - 1
    byMask := byMask.modify mask (·.push c)
  let groups := (Array.range (2 ^ np)).filterMap fun m =>
    if byMask[m]!.isEmpty then none else some (m, byMask[m]!)
  let caps := places.map (·.capacity)
  let raw := enumerate np (groups.map fun (m, cs) => (m, cs.size)) 0 caps
  let splits := raw.map fun (w, rows) => { weight := w, counts := rows.toArray : Split }
  let totalWeight := splits.foldl (· + ·.weight) 0.0
  return { places, base, groups, splits, totalWeight }

/-- Is there any world consistent with the knowledge? -/
def consistent (s : Sampler) : Bool := !s.splits.isEmpty

/-- Draw a uniformly random consistent world. -/
def sample (s : Sampler) (g : Rng) : World × Rng := Id.run do
  let mut g := g
  let (u, g') := g.unit
  g := g'
  -- pick a split proportional to its weight
  let mut target := u * s.totalWeight
  let mut chosen := s.splits[0]!
  for sp in s.splits do
    chosen := sp
    if target < sp.weight then break
    target := target - sp.weight
  let mut world := s.base
  for gi in [0:s.groups.size] do
    let (deck, g') := g.shuffle s.groups[gi]!.2
    g := g'
    let mut pos := 0
    let row := chosen.counts[gi]!
    for p in [0:s.places.size] do
      let k := row[p]!
      let cards := CardSet.ofArray (deck.extract pos (pos + k))
      pos := pos + k
      let t := s.places[p]!.target
      if t == 3 then world := { world with skat := world.skat ∪ cards }
      else
        let seat := seatOf t
        world := { world with hands := world.hands.set seat (world.hands[seat] ∪ cards) }
  return (world, g)

/-- Build the sampler for a player's view of the card play. -/
def ofView (v : PlayView) : Sampler := Id.run do
  let playedBy := v.playedBy
  let shownOut := v.shownOut
  let played := playedBy[0] ∪ playedBy[1] ∪ playedBy[2]
  let mut base : World := { hands := #v[∅, ∅, ∅], skat := ∅ }
  base := { base with hands := base.hands.set v.seat v.hand }
  let mut known := v.hand ∪ played
  if let some skat := v.skat then
    base := { base with skat }
    known := known ∪ skat
  if let some h := v.openHand then
    if v.declarer != v.seat then
      base := { base with hands := base.hands.set v.declarer h }
      known := known ∪ h
  let mut places : Array Place := #[]
  for k in [1:3] do
    let s := v.seat + seatOf k
    if base.hands[s].isEmpty then
      places := places.push { target := s.val, capacity := 10 - playedBy[s].size
                              forbidden := shownOut[s] }
  if v.skat.isNone then places := places.push { target := 3, capacity := 2, forbidden := ∅ }
  return create places base (CardSet.full.diff known)

end Sampler

/-! ## Inference

Hidden cards are not uniformly distributed: a declarer announcing spades holds
many trumps, a player who bid 40 has a strong hand, and a declarer rarely
puts trumps into the skat. `worldWeight` scores how well a sampled world
explains what the observer has seen; worlds are then resampled by weight.
-/

/-- Trumps, jacks and aces of a ten or twelve card hand for a game kind. -/
def handStrength (kind : GameKind) (cards : CardSet) : Float :=
  let r := Rules.of kind
  let jacks := (cards ∩ CardSet.jacks).size.toFloat
  let aces := (cards ∩ CardSet.ofRank .ace).size.toFloat
  let tens := (cards ∩ CardSet.ofRank .ten).size.toFloat
  match kind with
  | .suit _ => (cards ∩ r.trumps).size.toFloat + 0.5 * jacks + 0.5 * aces
  | .grand => 1.5 * jacks + aces + 0.5 * tens
  | .null =>
    -- many low cards: count cards a player can get rid of safely
    let low := (cards ∩ (CardSet.ofRank .seven ∪ CardSet.ofRank .eight ∪ CardSet.ofRank .nine)).size
    low.toFloat - 0.5 * aces

private def logistic (x : Float) : Float := 1.0 / (1.0 + Float.exp (-x))

/-- Rough upper estimate of what a ten card hand can bid. -/
def bidCapacity (hand : CardSet) : Nat := Id.run do
  let mut best := 0
  for kind in GameKind.all do
    let st := handStrength kind hand
    let playable : Bool := match kind with
      | .null => decide (st ≥ 7.0)
      | _ => decide (st ≥ 6.0)
    if playable then
      best := max best (biddableValue { kind } hand)
  return best

/-- Likelihood of a world given what the observer of `v` has seen. -/
def worldWeight (v : PlayView) (w : World) : Float := Id.run do
  let playedBy := v.playedBy
  let original (s : Seat) := w.hands[s] ∪ playedBy[s]
  let mut weight := 1.0
  -- the declarer's game choice
  if v.seat != v.declarer && v.openHand.isNone then
    let twelve := original v.declarer ∪ w.skat
    let st := handStrength v.contract.kind twelve
    let center := match v.contract.kind with
      | .suit _ => 7.0
      | .grand => 6.0
      | .null => 6.0
    weight := weight * logistic (1.5 * (st - center))
    -- the declarer rarely puts trumps or jacks away
    if !v.contract.hand then
      let r := v.rules
      weight := weight * Float.pow 0.3 (w.skat ∩ r.trumps).size.toFloat
  -- the other seats' auction behaviour
  for k in [0:3] do
    let s := seatOf k
    if s == v.seat || s == v.declarer then continue
    let said := v.auction[s]
    let cap := bidCapacity (original s)
    if said > cap then
      weight := weight * Float.exp (-(said - cap).toFloat / 12.0)
    else if said == 0 && cap ≥ 30 then
      weight := weight * 0.5
  return weight

end Skat