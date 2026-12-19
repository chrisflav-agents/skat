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

/-- The house agent with the given seed. -/
def houseAgent (seed : Nat) : IO Agent := do
  let rng ← IO.mkRef (Rng.ofSeed (seed + 1))
  let base ← simpleAgent "house" .firstLegal seed
  return { base with
    play := fun v => do
      let g ← rng.modifyGet fun g => g.split
      return (pimcChoose housePimc v g).1 }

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
