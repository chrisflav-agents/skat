import Skat.Engine
import Skat.AI.Heuristics
import Skat.Protocol

/-!
# Games and positions set up by the harness

The play and open leagues do not hold an auction: for a deal and a game
pattern, the seat whose hand suits a game of the pattern best (by the
heuristic `margin`) declares it, puts away the two cards `bestDiscards`
prefers (unless the game is a hand game) and the bid is 18.
Open-league positions continue such a game with random cards up to some
trick, like the solver benchmark.
-/

namespace Skat.League

open Protocol AI

/-- A game whose declarer and contract the harness fixed. -/
structure Setup where
  deal : Deal
  declarer : Seat
  contract : Contract
  /-- Hands after the declarer put the skat away. -/
  hands : Vector CardSet 3
  /-- The cards put away (or the untouched skat of a hand game). -/
  skat : CardSet
deriving Inhabited

/-- The game of pattern `p` the harness sets up for a deal. -/
def setupFor (p : Pattern) (deal : Deal) : Setup := Id.run do
  let mut best : Float := -1000.0
  let mut choice : Seat × GameKind := (0, p.kinds[0]!)
  for k in [0:3] do
    let s := seatOf k
    for kind in p.kinds do
      let m := margin kind (deal.hands[s] ∪ deal.skat)
      if m > best then
        best := m
        choice := (s, kind)
  let (declarer, kind) := choice
  let variant := p.variant.getD ""
  let contract := ((variantsOf kind).find? (variantName · == variant)).getD { kind }
  if contract.hand then
    return { deal, declarer, contract, hands := deal.hands, skat := deal.skat }
  let twelve := deal.hands[declarer] ∪ deal.skat
  let skat := (bestDiscards kind twelve 1)[0]!
  return { deal, declarer, contract, hands := deal.hands.set declarer (twelve.diff skat), skat }

/-- The bid of every game the harness sets up. -/
def setupBid : Nat := 18

/-- The auction the agents see in a set-up game (`PlayView.auction`): the declarer bid
`setupBid`, the others bid nothing. -/
def Setup.history (s : Setup) : Vector Nat 3 := (#v[0, 0, 0] : Vector Nat 3).set s.declarer setupBid

/-- Play a set-up game with three agents (the play league's `DealRunner`); `watch` sees every
decision of the card play (`playCards`). -/
def playSetup (agents : Vector Agent 3) (s : Setup) (watch : PlayState → PlayView → IO Unit := fun _ _ => pure ()) :
    IO DealRecord := do
  for k in [0:3] do
    let seat := seatOf k
    agents[seat].newDeal seat s.hands[seat]
  let shown := if s.contract.ouvert then some s.hands[s.declarer] else none
  for k in [0:3] do
    agents[seatOf k].observe (.declared s.declarer s.contract shown)
  let state ← playCards agents s.contract s.declarer setupBid s.hands s.skat s.history (watch := watch)
  let result := scoreGame s.contract s.declarer setupBid (s.deal.hands[s.declarer] ∪ s.deal.skat)
    state.outcome
  for k in [0:3] do
    agents[seatOf k].finish result
  return { deal := s.deal, declarer := some s.declarer, bid := setupBid, contract := some s.contract
           skat := s.skat, tricks := state.tricks, result := some result }

/-- An open-league position: a set-up game after some random cards. -/
def positionFor (s : Setup) (cards : Nat) (g : Rng) : Solver.Position × Rng := Id.run do
  let mut st := PlayState.init s.contract s.declarer s.hands s.skat
  let mut g := g
  for _ in [0:cards] do
    if st.isOver then break
    let moves := st.legalMoves.toArray
    let (i, g') := g.below moves.size
    g := g'
    let next := st.play moves[i]!
    -- keep positions whose game is still open
    if next.isOver then break
    st := next
  return (Solver.Position.ofState st, g)

/--
Open-league positions for each pattern: `n` per pattern, after 0, 3 and 6 tricks
(plus up to two cards) in turn.
-/
def openPositions (patterns : Array (String × Pattern)) (n seed : Nat) :
    Array (String × SolveRequest) := Id.run do
  let mut out := #[]
  for (_, p) in patterns do
    let mut g := Rng.ofSeed (seed + 7919 * out.size)
    for i in [0:n] do
      let (deal, g') := Deal.random g
      g := g'
      let s := setupFor p deal
      let (extra, g') := g.below 3
      g := g'
      let tricks := [0, 3, 6][i % 3]!
      let (pos, g') := positionFor s (3 * tricks + extra) g
      g := g'
      out := out.push (gameName pos.contract, { position := pos, skat := s.skat })
  return out

end Skat.League
