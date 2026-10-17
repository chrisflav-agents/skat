import Skat.Rules

/-!
# Contracts, game values and scoring

Follows the international Skat order (ISkO): game value is base value times
the multiplier (matadors + game + hand + schneider + announcements + ouvert);
a lost game counts double; an overbid game is lost with the smallest multiple
of the base value that reaches the bid. Seeger-Fabian tournament scoring adds
50 points for the declarer on a win, subtracts 50 on a loss, and gives each
defender 40 points when the declarer loses.
-/

namespace Skat

structure Contract where
  kind : GameKind
  hand : Bool := false
  schneiderAnnounced : Bool := false
  schwarzAnnounced : Bool := false
  ouvert : Bool := false
deriving DecidableEq, Repr, Inhabited

namespace Contract

/-- Bring a contract into a legal shape, dropping announcements that require a hand game. -/
def normalize (c : Contract) : Contract :=
  match c.kind with
  | .null => { kind := .null, hand := c.hand, ouvert := c.ouvert }
  | _ =>
    if !c.hand then { kind := c.kind }
    else
      let ouvert := c.ouvert
      let schwarz := c.schwarzAnnounced || ouvert
      let schneider := c.schneiderAnnounced || schwarz
      { c with ouvert, schwarzAnnounced := schwarz, schneiderAnnounced := schneider }

def baseValue (c : Contract) : Nat :=
  match c.kind with
  | .suit .diamonds => 9
  | .suit .hearts => 10
  | .suit .spades => 11
  | .suit .clubs => 12
  | .grand => 24
  | .null =>
    match c.hand, c.ouvert with
    | false, false => 23
    | true, false => 35
    | false, true => 46
    | true, true => 59

/--
Multiplier levels fixed by the declaration of a suit or grand game: game,
hand, announced schneider and schwarz (each also counting the level itself,
ISkO 5.2.1) and ouvert. Achieved schneider and schwarz come on top.
-/
def declaredLevel (c : Contract) : Nat :=
  1 + (if c.hand then 1 else 0) + (if c.schneiderAnnounced then 2 else 0)
    + (if c.schwarzAnnounced then 2 else 0) + (if c.ouvert then 1 else 0)

def name (c : Contract) : String := Id.run do
  let mut parts := #[c.kind.name]
  if c.hand then parts := parts.push "Hand"
  if c.kind != .null then
    if c.schneiderAnnounced then parts := parts.push "Schneider announced"
    if c.schwarzAnnounced then parts := parts.push "Schwarz announced"
  if c.ouvert then parts := parts.push "Ouvert"
  return " ".intercalate parts.toList

instance : ToString Contract := ⟨name⟩

end Contract

/-- Trumps of a suit or grand game from highest to lowest. -/
def trumpOrder (kind : GameKind) : Array Card :=
  let jacks := #[Suit.clubs, .spades, .hearts, .diamonds].map (Card.mk' · .jack)
  match kind with
  | .suit s => jacks ++ #[Rank.ace, .ten, .king, .queen, .nine, .eight, .seven].map (Card.mk' s ·)
  | .grand => jacks
  | .null => #[]

/-- Number of matadors "with" or "without" for the declarer's twelve cards. -/
def matadors (kind : GameKind) (cards : CardSet) : Nat := Id.run do
  let order := trumpOrder kind
  if order.isEmpty then return 0
  let with_ := cards.contains order[0]!
  let mut n := 0
  for c in order do
    if cards.contains c == with_ then n := n + 1 else break
  return n

/-- All valid bids in increasing order. -/
def bidValues : Array Nat := Id.run do
  let mut vs : Array Nat := #[23, 35, 46, 59]
  -- suit games reach multiplier 18 (11 matadors + 7), grand games 11 (4 matadors + 7)
  for (base, maxLevel) in [(9, 18), (10, 18), (11, 18), (12, 18), (24, 11)] do
    for k in [2:maxLevel + 1] do
      vs := vs.push (base * k)
  let sorted := (vs.filter (· ≥ 18)).qsort (· < ·)
  return sorted.foldl (fun acc v => if acc.back? == some v then acc else acc.push v) #[]

/-- The smallest valid bid strictly above `v`. -/
def nextBid (v : Nat) : Option Nat := bidValues.find? (· > v)

/-- Outcome of the card play from the declarer's point of view. -/
structure PlayOutcome where
  declarerPoints : Nat
  declarerTricks : Nat
  defenderTricks : Nat
deriving Repr, Inhabited

structure GameResult where
  contract : Contract
  declarer : Seat
  bid : Nat
  won : Bool
  overbid : Bool
  /-- Game value (positive). -/
  value : Nat
  /-- Score for the declarer: `value` on a win, `-2 * value` on a loss. -/
  score : Int
  declarerPoints : Nat
  matadors : Nat
deriving Repr, Inhabited

namespace GameResult

/-- Seeger-Fabian tournament points for each seat. -/
def tournamentPoints (r : GameResult) : Array Int :=
  Array.ofFn (n := 3) fun s =>
    if s == r.declarer then r.score + (if r.won then 50 else -50)
    else if r.won then 0 else 40

def describe (r : GameResult) : String :=
  let outcome := if r.won then "won" else "lost"
  let ob := if r.overbid then " (overbid)" else ""
  s!"{r.declarer.name} {outcome} {r.contract} with {r.declarerPoints} points{ob}: " ++
    s!"value {r.value}, score {r.score}"

end GameResult

/--
Evaluate a finished game. `declarerCards` are the declarer's ten cards plus the
original skat, from which matadors are counted.
-/
def scoreGame (contract : Contract) (declarer : Seat) (bid : Nat) (declarerCards : CardSet)
    (o : PlayOutcome) : GameResult :=
  let c := contract
  let base := c.baseValue
  let mats := matadors c.kind declarerCards
  match c.kind with
  | .null =>
    let won := o.declarerTricks == 0
    -- a null game above the bid is never played, see `invalidNullResult`
    let overbid := base < bid
    let won := won && !overbid
    { contract, declarer, bid, won, overbid, value := base
      score := if won then base else -2 * (base : Int)
      declarerPoints := o.declarerPoints, matadors := 0 }
  | _ =>
    let pts := o.declarerPoints
    let schneider := pts ≥ 90 || pts ≤ 30
    let schwarz := o.declarerTricks == 0 || o.defenderTricks == 0
    let won := pts ≥ 61 && (!c.schneiderAnnounced || pts ≥ 90)
      && (!c.schwarzAnnounced || o.defenderTricks == 0)
    let level := 1 + (if c.hand then 1 else 0)
      + (if schneider || c.schneiderAnnounced then 1 else 0)
      + (if c.schneiderAnnounced then 1 else 0)
      + (if schwarz || c.schwarzAnnounced then 1 else 0)
      + (if c.schwarzAnnounced then 1 else 0)
      + (if c.ouvert then 1 else 0)
    let value := base * (mats + level)
    let overbid := value < bid
    let value := if overbid then base * ((bid + base - 1) / base) else value
    let won := won && !overbid
    { contract, declarer, bid, won, overbid, value
      score := if won then value else -2 * (value : Int)
      declarerPoints := pts, matadors := mats }

/--
The value a declarer may bid up to with a contract, given the twelve cards
used for counting matadors (no schneider or schwarz assumed).
-/
def biddableValue (c : Contract) (cards : CardSet) : Nat :=
  match c.kind with
  | .null => c.baseValue
  | _ => c.baseValue * (matadors c.kind cards + c.declaredLevel)

/--
A null game whose value is below the bid cannot be played (ISkO 3.4.4): the
declaration ends the game as a lost suit or grand game, valued by the bid and
the matadors. We charge the cheapest such game.
-/
def invalidNullResult (contract : Contract) (declarer : Seat) (bid : Nat)
    (declarerCards : CardSet) : GameResult := Id.run do
  let mut best : Option (Contract × Nat × Nat) := none
  for kind in #[GameKind.suit .diamonds, .suit .hearts, .suit .spades, .suit .clubs, .grand] do
    let c : Contract := { kind, hand := contract.hand }
    let mats := matadors kind declarerCards
    let base := c.baseValue
    let value := base * max (mats + c.declaredLevel) ((bid + base - 1) / base)
    match best with
    | some (_, v, _) => if value < v then best := some (c, value, mats)
    | none => best := some (c, value, mats)
  let (charged, value, mats) := best.getD (contract, bid, 0)
  return { contract := charged, declarer, bid, won := false, overbid := true, value
           score := -2 * (value : Int), declarerPoints := 0, matadors := mats }

end Skat