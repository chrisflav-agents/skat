import Skat.Agent
import Skat.AI.Heuristics

/-!
# Baseline agents

Cheap opponents for testing and benchmarking: bidding and discarding by rules
of thumb, card play either first legal card or uniformly random.
-/

namespace Skat.AI

inductive SimplePlay where
  | firstLegal | random
deriving DecidableEq, Inhabited

/-- A rule-of-thumb bidder with trivial card play. -/
def simpleAgent (name : String) (play : SimplePlay) (seed : Nat) : IO Agent := do
  let rng ← IO.mkRef (Rng.ofSeed seed)
  return {
    name
    bid := fun v value => pure (if value ≤ heuristicMaxBid v.hand then some value else none)
    hold := fun v value => pure (value ≤ heuristicMaxBid v.hand)
    playHand := fun _ _ => pure false
    discard := fun _ twelve bid =>
      let kind := heuristicKind twelve bid false
      pure ((bestDiscards kind twelve 1)[0]?.getD ∅)
    declare := fun v bid handGame =>
      pure { kind := heuristicKind v.hand bid handGame }
    play := fun v => do
      let legal := v.legalMoves
      match play with
      | .firstLegal => return legal.min
      | .random =>
        let cs := legal.toArray
        let i ← rng.modifyGet fun g => g.below cs.size
        return cs[i]!
  }

end Skat.AI