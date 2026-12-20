import Skat.League.Run
import Skat.League.Assets

/-!
# Conformance suite

`skat-league conformance --path DIR` checks that a program speaks the protocol
(`docs/protocol.md`) for everything it declares in its handshake:

1. the handshake (protocol version, name, capabilities, game patterns), and
   that it agrees with `skat-submission.toml`;
2. unknown notifications and unknown fields are ignored, unknown requests are
   answered with an `error`;
3. `solve`: exact values (and optimal cards, if given) for positions late in
   the game of every supported kind;
4. `bidding`: valid answers to `bid`, `hold`, `hand_game`, `discard` and
   `declare` (only supported game types, consistent with the hand decision);
5. `play`: legal cards in whole games of every supported kind, every seat
   played by a fresh process (as in the leagues), with two seats of the
   submission at one table in every other game;
6. whole deals with an auction, for submissions with both `bidding` and `play`;
7. `bye`: the program exits within two seconds, also every seat process.

The first process gets the handshake, the unknown messages, the `solve`
positions and the `bidding` tables (one after the other); the games of 5. and
6. start a fresh process for every seat.

Every answer must arrive within the request time limit.
-/

namespace Skat.League

open Lean (Json)
open Protocol AI

structure Checks where
  passed : IO.Ref Nat
  failed : IO.Ref Nat

def Checks.check (k : Checks) (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if ok then
    k.passed.modify (· + 1)
    IO.println s!"ok   {name}"
  else
    k.failed.modify (· + 1)
    IO.println s!"FAIL {name}{if detail.isEmpty then "" else ": " ++ detail}"

def seats (f : Nat → IO Agent) : IO (Vector Agent 3) := do
  return #v[← f 0, ← f 1, ← f 2]

/-- The concrete game types a submission supports, in the order of `allGames`. -/
def supportedGames (hello : Hello) : Array Contract := allGames.filter hello.supports

/-- Run the suite; returns whether every check passed. -/
def conformance (cmd : Command) (limits : Limits) (manifest : Option Manifest)
    (transcript : Option System.FilePath) (seed : Nat := 7) : IO Bool := do
  let k : Checks := { passed := ← IO.mkRef 0, failed := ← IO.mkRef 0 }
  let stats ← Stats.new transcript
  let (c, hello) ← Client.start "main" cmd limits stats
  let sub ← Submission.new cmd limits stats
  let seatsExited ← IO.mkRef true
  let exited (ok : Bool) : IO Unit := seatsExited.modify (· && ok)
  let hello ← match hello with
    | .ok h =>
      k.check "hello" true
      pure h
    | .error e =>
      k.check "hello" false e
      let _ ← c.close
      return false
  IO.println s!"     {hello.name}: capabilities {hello.capabilities}, games {hello.games}"
  if let some m := manifest then
    k.check "manifest protocol" (m.protocol == version) s!"protocol = {m.protocol}"
    let same (a b : Array String) := a.all b.contains && b.all a.contains
    k.check "manifest capabilities" (same m.capabilities hello.capabilities)
      s!"{m.capabilities} in the manifest, {hello.capabilities} in the handshake"
    k.check "manifest games" (same m.games hello.games)
      s!"{m.games} in the manifest, {hello.games} in the handshake"
  let games := supportedGames hello
  k.check "supports at least one game type" (!games.isEmpty)
  -- unknown messages
  c.notify (Json.mkObj [("type", "x-conformance-notice"), ("x-field", Lean.toJson (1 : Nat))])
  match ← c.request "x-conformance-request" [("x-field", Lean.toJson (1 : Nat))] with
  | .error e => k.check "unknown request answered with an error" (e.startsWith "error:") e
  | .ok j => k.check "unknown request answered with an error" false j.compress
  -- solve
  if hello.has "solve" then
    let patterns := games.map fun g => (gameName g, ({ kinds := #[g.kind], variant := some (variantName g) } : Pattern))
    let ps := openPositions patterns 1 seed
    let mut wrong := #[]
    let mut g := Rng.ofSeed seed
    let mut n := 0
    for (name, r) in ps do
      -- continue to the last tricks, where every solver is fast
      let mut st := r.position
      for _ in [0:21] do
        if st.isOver then break
        let moves := st.legalMoves.toArray
        let (i, g') := g.below moves.size
        g := g'
        let next := st.play moves[i]!
        if next.isOver then break
        st := next
      let graded : Graded := { game := name, request := { r with position := st }, value := solveValue st }
      let extra := if n == 0 then [("x-field", Json.str "ignore me")] else []
      n := n + 1
      match ← c.request "solve" (solveFields graded.request ++ extra) with
      | .error e => wrong := wrong.push s!"{name}: {e}"
      | .ok j => if let .error e := checkSolve graded j then wrong := wrong.push s!"{name}: {e}"
    k.check s!"solve: {n} positions" wrong.isEmpty (", ".intercalate wrong.toList)
  -- bidding
  if hello.has "bidding" then
    let badRef ← IO.mkRef (#[] : Array String)
    let mut g := Rng.ofSeed (seed + 1)
    for t in [0:6] do
      let (deal, g') := Deal.random g
      g := g'
      let seat := seatOf t
      let table ← randomId
      let base := [("table", Json.str table), ("seat", Lean.toJson seat.val)]
      c.notify (Json.mkObj ([("type", Json.str "start"), ("hand", cardsJson deal.hands[seat]),
        ("seed", Lean.toJson (seed + t))] ++ base))
      let view : AuctionView := { seat, hand := deal.hands[seat], history := #v[0, 18, 0] }
      let ask (ty : String) (fields : List (String × Json)) (ok : Json → Bool) : IO (Option Json) := do
        match ← c.request ty (base ++ fields) with
        | .error e =>
          badRef.modify (·.push s!"{ty}: {e}")
          return none
        | .ok j =>
          if ok j then return some j
          badRef.modify (·.push s!"{ty}: invalid answer {j.compress}")
          return none
      let _ ← ask "bid" (("min", Lean.toJson (20 : Nat)) :: auctionFields view) fun j =>
        isNull j "bid" || (nat? j "bid").any (· ≥ 20)
      let _ ← ask "hold" (("value", Lean.toJson (18 : Nat)) :: auctionFields view) fun j =>
        (bool? j "hold").isSome
      let _ ← ask "hand_game" (("bid", Lean.toJson (18 : Nat)) :: auctionFields view) fun j =>
        (bool? j "hand_game").isSome
      let twelve := deal.hands[seat] ∪ deal.skat
      let d ← ask "discard" (("bid", Lean.toJson (18 : Nat)) :: auctionFields { view with hand := twelve })
        fun j => (cards? j "discard").any fun d => d.size == 2 && d.subset twelve
      let after := match d.bind (cards? · "discard") with
        | some d => twelve.diff d
        | none => deal.hands[seat]
      for hand in [false, true] do
        let h := if hand then deal.hands[seat] else after
        let _ ← ask "declare" ([("bid", Lean.toJson (18 : Nat)), ("hand_game", Lean.toJson hand)] ++
            auctionFields { view with hand := h }) fun j =>
          ((str? j "game").bind gameOf?).any fun g => g.hand == hand && hello.supports g
      c.notify (Json.mkObj ([("type", Json.str "end"), ("result", Json.null)] ++ base))
    let bad ← badRef.get
    k.check "bidding: bid, hold, hand_game, discard, declare" bad.isEmpty
      (", ".intercalate (bad.extract 0 5).toList)
  -- play
  if hello.has "play" then
    let tally ← Tally.new
    let mut g := Rng.ofSeed (seed + 2)
    let mut tables := 0
    for game in games do
      let p : Pattern := { kinds := #[game.kind], variant := some (variantName game) }
      let (deal, g') := Deal.random g
      g := g'
      let s := setupFor p deal
      -- the submission in seat `tables % 3`, and in the next seat too every other game
      let mine := tables % 3
      let two := tables % 2 == 1
      let agents ← seats fun i => do
        let house ← houseAgent (seed + i)
        let isMine := i == mine || (two && i == (mine + 1) % 3)
        if isMine then seatAgent sub hello tally (seed + i) house false true exited else pure house
      let _ ← playSetup agents s
      tables := tables + 1
    let invalid ← tally.invalid.get
    k.check s!"play: {tables} games" invalid.isEmpty
      (", ".intercalate ((invalid.extract 0 5).toList.map fun (ty, e) => s!"{ty}: {e}"))
  -- whole deals
  if hello.has "bidding" && hello.has "play" then
    let tally ← Tally.new
    let mut g := Rng.ofSeed (seed + 3)
    for t in [0:3] do
      let (deal, g') := Deal.random g
      g := g'
      let agents ← seats fun i => do
        let house ← houseAgent (seed + i)
        if i != t then seatAgent sub hello tally (seed + i) house true true exited
        else pure house
      let _ ← playDeal agents deal
    let invalid ← tally.invalid.get
    k.check "whole deals with an auction" invalid.isEmpty
      (", ".intercalate ((invalid.extract 0 5).toList.map fun (ty, e) => s!"{ty}: {e}"))
  sub.closeAll
  let failures ← stats.failures.get
  let slow := failures.filter fun (_, e) => e.startsWith "no answer"
  k.check s!"answers within {limits.requestMs} ms" slow.isEmpty s!"{slow.size} timeouts"
  let exited ← c.close
  k.check "exits after bye" exited
  if hello.has "play" then
    k.check "every seat process exits after bye" (← seatsExited.get)
  let p ← k.passed.get
  let f ← k.failed.get
  IO.println s!"{p} passed, {f} failed"
  return f == 0

end Skat.League
