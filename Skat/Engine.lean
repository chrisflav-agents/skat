import Skat.Agent

/-!
# Game engine

Runs one deal: auction, skat, declaration, card play and scoring. The engine
validates every answer, so a buggy agent cannot corrupt the game.
-/

namespace Skat

structure DealRecord where
  deal : Deal
  declarer : Option Seat := none
  bid : Nat := 0
  contract : Option Contract := none
  /-- The skat after the declarer put two cards away. -/
  skat : CardSet := ∅
  tricks : Array Trick := #[]
  result : Option GameResult := none
deriving Inhabited

namespace DealRecord

/-- Seeger-Fabian points per seat; a passed deal scores nothing. -/
def tournamentPoints (r : DealRecord) : Array Int :=
  match r.result with
  | some res => res.tournamentPoints
  | none => #[0, 0, 0]

end DealRecord

/-- Logging target for the engine; `none` keeps it silent. -/
abbrev Log := Option (String → IO Unit)

private def say (log : Log) (msg : String) : IO Unit :=
  match log with
  | some f => f msg
  | none => pure ()

private def tell (agents : Vector Agent 3) (e : Event) : IO Unit :=
  for k in [0:3] do agents[seatOf k].observe e

/-- The smallest valid bid of at least `v` (the highest bid if `v` is above all). -/
def validBid (v : Nat) : Nat := (nextBid (v - 1)).getD (bidValues.back?.getD 264)

/--
One bidding duel. `bidder` names values, `listener` holds or passes. Returns
the winner and the value reached.
-/
private partial def duel (agents : Vector Agent 3) (hands : Vector CardSet 3) (log : Log)
    (bidder listener : Seat) (value : Nat) (history : Vector Nat 3) (passed : Vector Bool 3) :
    IO (Seat × Nat × Vector Nat 3 × Vector Bool 3) := do
  let some next := nextBid value | return (listener, value, history, passed)
  let view (s : Seat) : AuctionView := { seat := s, hand := hands[s], history, passed }
  if let some said ← agents[bidder].bid (view bidder) next then
    let next := validBid (max said next)
    say log s!"{bidder.name} bids {next}"
    tell agents (.bid bidder listener (some next))
    let history := history.set bidder next
    let view (s : Seat) : AuctionView := { seat := s, hand := hands[s], history, passed }
    if ← agents[listener].hold (view listener) next then
      say log s!"{listener.name} holds {next}"
      tell agents (.hold bidder listener true)
      duel agents hands log bidder listener next (history.set listener next) passed
    else
      say log s!"{listener.name} passes"
      tell agents (.hold bidder listener false)
      return (bidder, next, history, passed.set listener true)
  else
    say log s!"{bidder.name} passes"
    tell agents (.bid bidder listener none)
    return (listener, value, history, passed.set bidder true)

/-- Run the auction. Returns the declarer and the bid, or `none` if all pass. -/
def auction (agents : Vector Agent 3) (hands : Vector CardSet 3) (log : Log) :
    IO (Option (Seat × Nat) × Vector Nat 3) := do
  let none3 : Vector Bool 3 := #v[false, false, false]
  let (w, v, history, passed) ← duel agents hands log 1 0 0 #v[0, 0, 0] none3
  let (w, v, history, passed) ← duel agents hands log 2 w v history passed
  if v > 0 then return (some (w, v), history)
  -- nobody bid: forehand may still play (ISkO 3.3.6)
  if let some said ← agents[0].bid { seat := 0, hand := hands[0], history, passed } 18 then
    let v := validBid (max said 18)
    say log s!"{Seat.name 0} bids {v}"
    tell agents (.bid 0 0 (some v))
    return (some (0, v), history.set 0 v)
  say log "all players pass"
  tell agents (.bid 0 0 none)
  tell agents .passedIn
  return (none, history)

/-- Two cards to put away when an agent's answer is invalid: the lowest non-trump cards. -/
private def fallbackDiscard (twelve : CardSet) : CardSet :=
  let plain := twelve.diff CardSet.jacks
  let pool := if plain.size ≥ 2 then plain else twelve
  let a := pool.min
  CardSet.single a |>.insert (pool.erase a).min

/--
The card play of a game: `hands` after the skat, `skat` the cards put away (or the untouched
skat of a hand game) and `history` the auction as the agents saw it. `watch` sees the state
and the view of every decision before the agent makes it.
-/
def playCards (agents : Vector Agent 3) (contract : Contract) (declarer : Seat) (bid : Nat)
    (hands : Vector CardSet 3) (skat : CardSet) (history : Vector Nat 3) (log : Log := none)
    (watch : PlayState → PlayView → IO Unit := fun _ _ => pure ()) :
    IO PlayState := do
  let mut state := PlayState.init contract declarer hands skat
  while !state.isOver do
    let seat := state.toMove
    let pv : PlayView :=
      { seat, hand := state.hands[seat], declarer, contract, bid
        tricks := state.tricks, trick := state.trick
        skat := if seat == declarer && !contract.hand then some skat else none
        openHand := if contract.ouvert then some state.hands[declarer] else none
        auction := history }
    let legal := state.legalMoves
    watch state pv
    let c ← agents[seat].play pv
    let c ← if legal.contains c then pure c else do
      IO.eprintln s!"{agents[seat].name} played illegal card {c}; using {legal.min}"
      pure legal.min
    say log s!"{seat.name} plays {c}"
    tell agents (.played seat c)
    let before := state.tricks.size
    state := state.play c
    if state.tricks.size > before then
      say log s!"  {state.trick.leader.name} takes the trick"
  return state

/-- Play one deal with the three agents in seats forehand, middlehand, rearhand. -/
def playDeal (agents : Vector Agent 3) (deal : Deal) (log : Log := none) : IO DealRecord := do
  for k in [0:3] do
    let s := seatOf k
    agents[s].newDeal s deal.hands[s]
  let (won, history) ← auction agents deal.hands log
  let some (declarer, bid) := won | return { deal }
  let view : AuctionView := { seat := declarer, hand := deal.hands[declarer], history }
  let agent := agents[declarer]
  let handGame ← agent.playHand view bid
  -- skat
  let mut hands := deal.hands
  let mut skat := deal.skat
  if !handGame then
    let twelve := hands[declarer] ∪ deal.skat
    say log s!"{declarer.name} picks up the skat: {deal.skat}"
    let d ← agent.discard { view with hand := twelve } twelve bid
    let d := if d.size == 2 && d.subset twelve then d else fallbackDiscard twelve
    hands := hands.set declarer (twelve.diff d)
    skat := d
  let contract ← agent.declare { view with hand := hands[declarer] } bid handGame
  let contract := Contract.normalize { contract with hand := handGame }
  say log s!"{declarer.name} plays {contract} (bid {bid})"
  let shown := if contract.ouvert then some hands[declarer] else none
  tell agents (.declared declarer contract shown)
  -- a null game below the bid cannot be played (ISkO 3.4.4)
  if contract.kind == .null && contract.baseValue < bid then
    let result := invalidNullResult contract declarer bid (deal.hands[declarer] ∪ deal.skat)
    say log s!"{contract} cannot reach the bid of {bid}: {result.describe}"
    for k in [0:3] do
      agents[seatOf k].finish result
    return { deal, declarer := some declarer, bid, contract := some contract, skat
             result := some result }
  let state ← playCards agents contract declarer bid hands skat history log
  let result := scoreGame contract declarer bid (deal.hands[declarer] ∪ deal.skat) state.outcome
  say log result.describe
  for k in [0:3] do
    agents[seatOf k].finish result
  return { deal, declarer := some declarer, bid, contract := some contract, skat
           tricks := state.tricks, result := some result }

end Skat