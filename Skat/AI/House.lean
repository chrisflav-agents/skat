import Std.Data.HashMap
import Std.Sync.Mutex
import Skat.AI.Simple
import Skat.AI.Pimc

/-!
# House agents of the engine leaderboard

The harness fills every seat and every phase a submission does not play with
the house agent: deterministic for a seed and fast enough for many games.

* Bidding: the rule-of-thumb bidder of `simpleAgent`: bids and holds up to the
  highest value of a game kind its hand looks playable for (`heuristicMaxBid`),
  never plays hand, puts away the two cards `bestDiscards` prefers and
  announces the kind `heuristicKind` picks.
* Play: PIMC (`pimcChoose`) with 8 worlds per decision and the hand-written
  inference, the worlds drawn from the agent's seeded generator.
-/

namespace Skat.AI

def housePimc : PimcConfig := { worlds := 8, tasks := 4 }

/-- The house agent with the given seed, choosing its cards with `choose` (given the view and
the generator of the decision). -/
def houseAgentWith (choose : PlayView → Rng → IO Card) (seed : Nat) : IO Agent := do
  let rng ← IO.mkRef (Rng.ofSeed (seed + 1))
  let base ← simpleAgent "house" .firstLegal seed
  return { base with
    play := fun v => do
      let g ← rng.modifyGet fun g => g.split
      choose v g }

/-- The house agent with the given seed. -/
def houseAgent (seed : Nat) : IO Agent :=
  houseAgentWith (fun v g => pure (pimcChoose housePimc v g).1) seed

/-! ## Remembering the card play

The house agent's card is a function of its view and the generator of the
decision: `pimcChoose` sees nothing else, and its bidding does not touch the
generator of the card play. Matches that play the same deals again and again
(the search of `skat-league frontier`) meet the same views many times; a memo of
the cards keyed by both gives the same games at a fraction of the time.
-/

/-- Everything a card of the house agent depends on, as a string: the generator's state and
the view (cards as characters, then the numbers). -/
def playKey (g : Rng) (v : PlayView) : String := Id.run do
  let card (c : Card) : Char := Char.ofNat (48 + c.toNat)
  let set (s : CardSet) : String := toString s.bits
  let mut k := s!"{g.state} {v.seat.val} {v.declarer.val} {set v.hand} {v.contract.kind.index} " ++
    s!"{v.contract.hand}{v.contract.ouvert}{v.contract.schneiderAnnounced}{v.contract.schwarzAnnounced} " ++
    s!"{v.bid} {v.auction[0]} {v.auction[1]} {v.auction[2]} {(v.skat.map set).getD "-"} {(v.openHand.map set).getD "-"} "
  for t in v.tricks.push v.trick do
    k := k.push (Char.ofNat (48 + t.leader.val))
    for c in t.cards do k := k.push (card c)
    k := k.push '/'
  return k

/-- Shards of the memo: decisions of parallel games rarely wait for each other. -/
def memoShards : Nat := 64

/-- A memo of the house agent's cards, shared by all its agents: in shards by the hash of the
key, each behind a mutex (so that a table is never shared while it grows, which would copy
it); a shard forgets everything when it holds `cap / memoShards` cards. -/
structure HouseMemo where
  shards : Array (Std.Mutex (Std.HashMap String Card))
  cap : Nat := 1000000
  hits : IO.Ref Nat
  misses : IO.Ref Nat

def HouseMemo.new (cap : Nat := 1000000) : IO HouseMemo := do
  let shards ← (List.range memoShards).toArray.mapM fun _ => Std.Mutex.new ({} : Std.HashMap String Card)
  return { shards, cap, hits := ← IO.mkRef 0, misses := ← IO.mkRef 0 }

/-- The house agent with the given seed, its cards remembered in `memo`: the same agent as
`houseAgent`, faster on views it has met before. -/
def memoHouseAgent (memo : HouseMemo) (seed : Nat) : IO Agent :=
  houseAgentWith (fun v g => do
    let key := playKey g v
    let some shard := memo.shards[(hash key).toNat % memo.shards.size]? | return (pimcChoose housePimc v g).1
    if let some c ← shard.atomically (return (← get)[key]?) then
      memo.hits.modify (· + 1)
      return c
    let c := (pimcChoose housePimc v g).1
    memo.misses.modify (· + 1)
    let per := max 1 (memo.cap / memo.shards.size)
    shard.atomically (modify fun m => (if m.size ≥ per then {} else m).insert key c)
    return c) seed

/-- An agent bidding like `bidder` and playing the cards like `player`; both see every event. -/
def combineAgents (name : String) (bidder player : Agent) : Agent :=
  { name
    newDeal := fun s h => do bidder.newDeal s h; player.newDeal s h
    bid := bidder.bid, hold := bidder.hold, playHand := bidder.playHand
    discard := bidder.discard, declare := bidder.declare
    play := player.play
    observe := fun e => do bidder.observe e; player.observe e
    finish := fun r => do bidder.finish r; player.finish r }

end Skat.AI
