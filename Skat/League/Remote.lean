import Skat.League.Client

/-!
# Submissions at the table

`remoteAgent` is an `Agent` whose decisions come from a submission through a
`Client`. It only asks the submission for the phases it plays (`bidding`,
`play`); everything else, and every failed or invalid answer, is answered by
the house agent of the seat, which sees every event as well. Card play in a
game type the submission does not support is left to the house agent too.

`seatAgent` plays one seat of one game with a fresh process of the submission
that is stopped when the table ends, so that no process ever sees more than
one hand of a deal, nor the same deal twice.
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
Where the messages of a seat go: a submission's process (`Client.link`) or another
player of protocol v1, such as the browser of `skat-league play`. `request` also gets
the check the answer must pass (a player that can try again, like a person, may be
asked again until it passes; a process is not).
-/
structure Link where
  request : String → List (String × Json) → (Json → Bool) → IO (Except String Json)
  notify : Json → IO Unit

def Client.link (c : Client) : Link :=
  { request := fun ty fields _ => c.request ty fields, notify := c.notify }

/--
A seat at table `table` played through `c`; `seed` is passed on in `start`
(the house agent of the seat is usually made with the same seed). `onEnd` runs once the
table has ended; `onInvalid` gets the request type and the reason of every failed answer.
-/
def linkAgent (c : Link) (hello : Hello) (tally : Tally) (table : String) (seed : Nat)
    (house : Agent) (bidding play : Bool) (onEnd : IO Unit := pure ())
    (onInvalid : String → String → IO Unit := fun _ _ => pure ()) : IO Agent := do
  let seatRef ← IO.mkRef (0 : Seat)
  let ended ← IO.mkRef false
  let base (seat : Seat) : List (String × Json) :=
    [("table", Json.str table), ("seat", Lean.toJson seat.val)]
  let invalid (what why : String) : IO Unit := do
    tally.invalid.modify (·.push (what, why))
    onInvalid what why
  /- Ask; `parse` validates the answer. -/
  let ask {α : Type} (ty : String) (seat : Seat) (fields : List (String × Json))
      (parse : Json → Option α) (fallback : IO α) : IO α := do
    match ← c.request ty (base seat ++ fields) (fun j => (parse j).isSome) with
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
      onEnd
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

/-- `linkAgent` for the submission behind `c`. -/
def remoteAgent (c : Client) (hello : Hello) (tally : Tally) (table : String) (seed : Nat)
    (house : Agent) (bidding play : Bool) (onEnd : IO Unit := pure ())
    (onInvalid : String → String → IO Unit := fun _ _ => pure ()) : IO Agent :=
  linkAgent c.link hello tally table seed house bidding play onEnd onInvalid

/-- How to start fresh processes of a submission. -/
structure Submission where
  cmd : Command
  limits : Limits
  /-- Counters of all its processes. -/
  stats : Stats
  /-- Every process started for a seat, to make sure all of them are stopped. -/
  clients : IO.Ref (Array Client)
  /-- `abortAll` was called: processes started from now on are killed at once. -/
  aborted : IO.Ref Bool

def Submission.new (cmd : Command) (limits : Limits) (stats : Stats) : IO Submission := do
  return { cmd, limits, stats, clients := ← IO.mkRef #[], aborted := ← IO.mkRef false }

/-- Stop every seat process that is still running. -/
def Submission.closeAll (s : Submission) : IO Unit := do
  for c in ← s.clients.get do
    let _ ← c.close
  s.clients.set #[]

/-- Kill every seat process at once (`Client.abort`), for a referee that is interrupted. -/
def Submission.abortAll (s : Submission) : IO Unit := do
  s.aborted.set true
  for c in ← s.clients.get do c.abort

/--
A seat played by a fresh process of the submission, at a table with a random
id; the process is stopped when the table ends. `exited` records whether it
exited by itself after `bye`. If it fails to start, every decision falls back
to the house agent (and counts as invalid).
-/
def seatAgent (s : Submission) (hello : Hello) (tally : Tally) (seed : Nat) (house : Agent)
    (bidding play : Bool) (exited : Bool → IO Unit := fun _ => pure ())
    (onInvalid : String → String → IO Unit := fun _ _ => pure ()) : IO Agent := do
  let table ← randomId
  -- registered before the handshake, so that `abortAll` reaches a process that is starting
  let c ← Client.new table s.cmd s.limits s.stats
  s.clients.modify (·.push c)
  if ← s.aborted.get then c.abort
  let _ ← c.connect
  remoteAgent c hello tally table seed house bidding play (onEnd := do exited (← c.close)) onInvalid

end Skat.League
