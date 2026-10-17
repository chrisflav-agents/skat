import Skat.AI.Bidding

/-!
# The engine player

Combines solver-based bidding and skat handling with PIMC card play.
-/

namespace Skat.AI

structure EngineConfig where
  pimc : PimcConfig := {}
  bid : BidConfig := {}
  /-- Print the evaluation of every decision. -/
  verbose : Bool := false
deriving Inhabited, Repr

private structure DealState where
  seat : Seat := 0
  hand : CardSet := ∅
  options : Option (Array OptionEval) := none
  choice : Option OptionEval := none
deriving Inhabited

def engineAgent (name : String) (cfg : EngineConfig) (seed : Nat) : IO Agent := do
  let rng ← IO.mkRef (Rng.ofSeed seed)
  let st ← IO.mkRef ({} : DealState)
  let fresh : IO Rng := rng.modifyGet fun g => g.split
  let note (msg : String) : IO Unit :=
    if cfg.verbose then IO.println s!"  [{name}] {msg}" else pure ()
  let options : IO (Array OptionEval) := do
    let s ← st.get
    if let some o := s.options then return o
    let (o, _) := evaluateHand cfg.bid s.seat s.hand (← fresh)
    st.modify fun s => { s with options := some o }
    for opt in o do
      note s!"{opt.contract}: win rate {opt.winRate}, expected score at 18: {opt.ev 18}"
    note s!"maximum bid {maxBid cfg.bid o}"
    return o
  let willBid (value : Nat) : IO Bool := do
    return value ≤ maxBid cfg.bid (← options)
  return {
    name
    newDeal := fun seat hand => st.set { seat, hand }
    bid := fun _ value => do return if ← willBid value then some value else none
    hold := fun _ value => willBid value
    playHand := fun _ bid => do
      match bestOption (← options) bid with
      | some o =>
        if o.contract.hand then
          st.modify fun s => { s with choice := some o }
          return true
        return false
      | none => return false
    discard := fun _ twelve bid => do
      let s ← st.get
      let (opts, _) := evaluateSkat cfg.bid s.seat twelve (← fresh)
      for o in opts do
        note s!"{o.contract} putting away {o.discard}: win rate {o.winRate}, expected {o.ev bid}"
      match bestOption opts bid with
      | some o =>
        st.modify fun s => { s with choice := some o }
        return o.discard
      | none => return (bestDiscards (heuristicKind twelve bid false) twelve 1)[0]?.getD ∅
    declare := fun v bid handGame => do
      match (← st.get).choice with
      | some o => return { o.contract with hand := handGame }
      | none => return { kind := heuristicKind v.hand bid handGame, hand := handGame }
    play := fun v => do
      let (c, scores, _) := pimcChoose cfg.pimc v (← fresh)
      if !scores.isEmpty then
        note (" ".intercalate (scores.toList.map fun (m, s) => s!"{m}:{s.round}"))
      return c
  }

end Skat.AI