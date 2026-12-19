import Std.Data.HashMap
import Skat.Protocol

/-!
# Lean SDK for leaderboard submissions

Turns an `Agent` and/or an open-hand solver into a program that speaks the
submission protocol (`docs/protocol.md`) on stdin and stdout:

```
def main : IO Unit := Skat.Sdk.serve
  { name := "my-engine", capabilities := #["bidding", "play"]
    agent := some fun seat seed => myAgent seat seed }
```

Every (table, seat) pair the harness opens gets a fresh agent from `agent`; the
SDK feeds it the `start`, `event` and `end` notifications and answers the
requests with its methods. A `solve` capability needs `solve`.
-/

namespace Skat.Sdk

open Lean (Json)
open Protocol

structure Submission where
  name : String
  author : String := ""
  /-- Subset of `solve`, `bidding`, `play`. -/
  capabilities : Array String
  /-- Supported game patterns, see `Skat.Protocol`. -/
  games : Array String := #["suit", "grand", "null"]
  /-- The exact answer of a position (see `Protocol.solveValue`) and optionally an optimal card. -/
  solve : Option (Solver.Position → IO (Nat × Option Card)) := none
  /-- A fresh agent for a seat at a new table, given the seed of the table's `start`. -/
  agent : Option (Seat → Nat → IO Agent) := none

/-- The reference open-hand solver (`Skat.Solver`): the exact value, no card. -/
def referenceSolve (p : Solver.Position) : IO (Nat × Option Card) :=
  pure (solveValue p, none)

private def reply (out : IO.FS.Stream) (id : Json) (fields : List (String × Json)) : IO Unit := do
  out.putStrLn (Json.mkObj (("id", id) :: fields)).compress
  out.flush

/-- Answer one request of a table; `none` if the request is malformed. -/
private def answer (agent : Agent) (seat : Seat) (ty : String) (j : Json) :
    IO (Option (List (String × Json))) := do
  match ty with
  | "bid" =>
    let (some v, some min) := (auctionView? j seat, nat? j "min") | return none
    let b ← agent.bid v min
    return some [("bid", match b with | some b => Lean.toJson b | none => .null)]
  | "hold" =>
    let (some v, some value) := (auctionView? j seat, nat? j "value") | return none
    return some [("hold", Lean.toJson (← agent.hold v value))]
  | "hand_game" =>
    let (some v, some bid) := (auctionView? j seat, nat? j "bid") | return none
    return some [("hand_game", Lean.toJson (← agent.playHand v bid))]
  | "discard" =>
    let (some v, some bid) := (auctionView? j seat, nat? j "bid") | return none
    let d ← agent.discard v v.hand bid
    return some [("discard", cardsJson d)]
  | "declare" =>
    let (some v, some bid, some hand) := (auctionView? j seat, nat? j "bid", bool? j "hand_game")
      | return none
    let c ← agent.declare v bid hand
    return some [("game", Json.str (gameName { c with hand }))]
  | "play" =>
    let some v := playView? j seat | return none
    return some [("card", Json.str (cardName (← agent.play v)))]
  | _ => return none

/-- Serve the protocol on stdin and stdout until `bye` or the end of the input. -/
partial def serve (s : Submission) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let tables ← IO.mkRef (∅ : Std.HashMap (String × Nat) Agent)
  let agentFor (table : String) (seat : Seat) (seed : Nat := 0) : IO (Option Agent) := do
    if let some a := (← tables.get)[(table, seat.val)]? then return some a
    let some mk := s.agent | return none
    let a ← mk seat seed
    tables.modify (·.insert (table, seat.val) a)
    return some a
  let rec loop : IO Unit := do
    let line ← stdin.getLine
    if line.isEmpty then return
    let .ok j := Json.parse line | loop
    let ty := (str? j "type").getD ""
    let id := field? j "id"
    let respond (fields : List (String × Json)) : IO Unit :=
      match id with
      | some id => reply stdout id fields
      | none => pure ()
    let fail (msg : String) : IO Unit := respond [("error", Json.str msg)]
    try
      match ty with
      | "hello" =>
        respond [("protocol", Lean.toJson version), ("name", Json.str s.name),
          ("author", Json.str s.author), ("capabilities", Lean.toJson s.capabilities),
          ("games", Lean.toJson s.games)]
      | "bye" => return
      | "solve" =>
        match s.solve, solveRequest? j with
        | some solve, some r =>
          let (value, card) ← solve r.position
          respond ([("value", Lean.toJson value)] ++
            (card.map fun c => [("card", Json.str (cardName c))]).getD [])
        | none, _ => fail "solve is not supported"
        | _, none => fail "malformed solve request"
      | _ =>
        let (some table, some seat) := (str? j "table", seat? j "seat")
          | if id.isSome then fail s!"unsupported request {ty}"
        match ty with
        | "start" =>
          tables.modify (·.erase (table, seat.val))
          if let (some a, some hand) := (← agentFor table seat ((nat? j "seed").getD 0), cards? j "hand") then
            a.newDeal seat hand
        | "event" =>
          if let (some a, some e) := (← agentFor table seat, event? j) then a.observe e
        | "end" =>
          if let some a := (← tables.get)[(table, seat.val)]? then
            if let some r := (field? j "result").bind result? then a.finish r
          tables.modify (·.erase (table, seat.val))
        | _ =>
          if id.isNone then pure ()
          else
            match ← agentFor table seat with
            | none => fail s!"unsupported request {ty}"
            | some a =>
              match ← answer a seat ty j with
              | some fields => respond fields
              | none => fail s!"unsupported or malformed request {ty}"
    catch e => fail (toString e)
    if ty != "bye" then loop
  loop

end Skat.Sdk
