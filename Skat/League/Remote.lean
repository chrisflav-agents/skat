import Skat.League.Client

/-!
# Submissions at the table

`remoteAgent` is an `Agent` whose decisions come from a submission through a
`Client`. It only asks the submission for the phases it plays (`bidding`,
`play`); everything else, and every failed or invalid answer, is answered by
the house agent of the seat, which sees every event as well. Card play in a
game type the submission does not support is left to the house agent too.
-/

namespace Skat.League

open Lean (Json)
open Protocol

/-- Counters of one submission across all its tables. -/
structure Tally where
  /-- Answers that were missing or invalid and replaced by the house agent's. -/
  invalid : IO.Ref (Array (String × String))
  /-- Card decisions in unsupported game types, left to the house agent. -/
  delegated : IO.Ref Nat

def Tally.new : IO Tally := do
  return { invalid := ← IO.mkRef #[], delegated := ← IO.mkRef 0 }

/--
A seat at table `table` played by the submission behind `c`; `seed` is passed on in `start`
(the house agent of the seat is usually made with the same seed).
-/
def remoteAgent (c : Client) (hello : Hello) (tally : Tally) (table : String) (seed : Nat)
    (house : Agent) (bidding play : Bool) : IO Agent := do
  let seatRef ← IO.mkRef (0 : Seat)
  let ended ← IO.mkRef false
  let base (seat : Seat) : List (String × Json) :=
    [("table", Json.str table), ("seat", Lean.toJson seat.val)]
  let invalid (what why : String) : IO Unit := tally.invalid.modify (·.push (what, why))
  /- Ask; `parse` validates the answer. -/
  let ask {α : Type} (ty : String) (seat : Seat) (fields : List (String × Json))
      (parse : Json → Option α) (fallback : IO α) : IO α := do
    match ← c.request ty (base seat ++ fields) with
    | .error e =>
      invalid ty e
      fallback
    | .ok j =>
      match parse j with
      | some a => pure a
      | none =>
        invalid ty s!"invalid answer {j.compress}"
        fallback
  let send (seat : Seat) (ty : String) (fields : List (String × Json)) : IO Unit :=
    c.notify (Json.mkObj ([("type", Json.str ty)] ++ base seat ++ fields))
  let finishTable (seat : Seat) (result : Json) : IO Unit := do
    if !(← ended.get) then
      ended.set true
      send seat "end" [("result", result)]
  return {
    name := hello.name
    newDeal := fun seat hand => do
      seatRef.set seat
      ended.set false
      send seat "start" [("hand", cardsJson hand), ("seed", Lean.toJson seed)]
      house.newDeal seat hand
    bid := fun v min => do
      if !bidding then return ← house.bid v min
      ask "bid" v.seat (("min", Lean.toJson min) :: auctionFields v)
        (fun j => if isNull j "bid" then some none else
          (nat? j "bid").bind fun b => if b ≥ min then some (some b) else none)
        (house.bid v min)
    hold := fun v value => do
      if !bidding then return ← house.hold v value
      ask "hold" v.seat (("value", Lean.toJson value) :: auctionFields v)
        (bool? · "hold") (house.hold v value)
    playHand := fun v bid => do
      if !bidding then return ← house.playHand v bid
      ask "hand_game" v.seat (("bid", Lean.toJson bid) :: auctionFields v)
        (bool? · "hand_game") (house.playHand v bid)
    discard := fun v twelve bid => do
      if !bidding then return ← house.discard v twelve bid
      ask "discard" v.seat (("bid", Lean.toJson bid) :: auctionFields { v with hand := twelve })
        (fun j => do
          let d ← cards? j "discard"
          if d.size == 2 && d.subset twelve then some d else none)
        (house.discard v twelve bid)
    declare := fun v bid hand => do
      if !bidding then return ← house.declare v bid hand
      ask "declare" v.seat ([("bid", Lean.toJson bid), ("hand_game", Lean.toJson hand)] ++ auctionFields v)
        (fun j => do
          let g ← gameOf? (← str? j "game")
          if g.hand == hand && hello.supports g then some g else none)
        (house.declare v bid hand)
    play := fun v => do
      if !play then return ← house.play v
      if !hello.supports v.contract then
        tally.delegated.modify (· + 1)
        return ← house.play v
      let legal := v.legalMoves
      ask "play" v.seat (playFields v)
        (fun j => do
          let card ← cardOf? (← str? j "card")
          if legal.contains card then some card else none)
        (house.play v)
    observe := fun e => do
      let seat ← seatRef.get
      send seat "event" (eventFields e)
      house.observe e
      if let .passedIn := e then finishTable seat .null
    finish := fun r => do
      finishTable (← seatRef.get) (resultJson r)
      house.finish r
  }

end Skat.League
