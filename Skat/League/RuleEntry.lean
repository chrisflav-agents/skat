import Skat.AI.House
import Skat.Arena
import Skat.RuleSet
import Skat.League.Client
import Skat.League.Remote

/-!
# Rule sets in the leagues

A rule set (`docs/rules.md`) enters the leagues like a submission, but the
referee interprets it itself: no process, no container. It has the capability
`bidding` with `game` rules and `play` with `play` rules, and every game type.
In a league it plays only the phases of that league; the house agent plays the
rest (and every phase the rule set has no rules for). Its decisions are timed
like the answers of a submission, and a decision that runs out of its step
budget (`RuleSet.defaultSteps`) is made by the last resort and counted as an
invalid answer of the league.
-/

namespace Skat.League

open Lean (Json)
open Protocol

/-- The handshake a rule set would answer. -/
def rulesHello (name : String) (rs : RuleSet.RuleSet) : Hello :=
  let games := #["suit", "grand", "null"]
  { protocol := version, name
    capabilities := (if rs.game.isSome then #["bidding"] else #[]) ++ (if rs.play.isSome then #["play"] else #[])
    games, patterns := games.filterMap patternOf? }

/-- Time `act` into `stats` as an answer to request `ty`. -/
def timed {α : Type} (stats : Stats) (ty : String) (act : IO α) : IO α := do
  let t0 ← IO.monoNanosNow
  let a ← act
  let t1 ← IO.monoNanosNow
  stats.times.modify (·.push (ty, t1 - t0))
  return a

/--
The agents of a rule set for a league: it bids with `bidding` and plays the
cards with `play`, the house agent of the seat does the rest. Decisions that
run out of steps go to `tally` as invalid answers. `houseOf` makes the house agent
of the seat.
-/
def rulesFactory (name : String) (rs : RuleSet.RuleSet) (stats : Stats) (tally : Tally)
    (bidding play : Bool) (houseOf : AgentFactory := AI.houseAgent) : AgentFactory := fun seed => do
  let house ← houseOf seed
  let rs := { rs with game := if bidding then rs.game else none
                      hand := if bidding then rs.hand else none
                      discard := if bidding then rs.discard else none
                      play := if play then rs.play else none }
  let a ← RuleSet.agent name rs house (exhausted := fun ty =>
    tally.invalid.modify (·.push (ty, s!"the rules took more than {RuleSet.defaultSteps} steps: the last resort decided")))
  if rs.game.isNone && rs.play.isNone then return a
  let bid := rs.game.isSome
  return { a with
    bid := fun v m => if bid then timed stats "bid" (a.bid v m) else a.bid v m
    hold := fun v m => if bid then timed stats "hold" (a.hold v m) else a.hold v m
    playHand := fun v m => if bid then timed stats "hand_game" (a.playHand v m) else a.playHand v m
    discard := fun v t m => if bid then timed stats "discard" (a.discard v t m) else a.discard v t m
    declare := fun v m h => if bid then timed stats "declare" (a.declare v m h) else a.declare v m h
    play := fun v => if rs.play.isSome then timed stats "play" (a.play v) else a.play v }

/--
The complexity of a rule set in the results: bits of its code, nodes and rules,
and the bits each match league it can enter charges (`RuleSet.leagueBits`: the
sections it plays there).
-/
def rulesComplexityJson (rs : RuleSet.RuleSet) : Json :=
  let leagues := [("play", rs.play.isSome), ("bidding", rs.game.isSome),
    ("full", rs.game.isSome && rs.play.isSome)].filterMap fun (l, ok) => if ok then some l else none
  Json.mkObj [("bits", Lean.toJson rs.bits), ("nodes", Lean.toJson rs.nodes),
    ("rules", Lean.toJson rs.ruleCount),
    ("league_bits", Json.mkObj (leagues.map fun l => (l, Lean.toJson (rs.leagueBits l))))]

/-- Read and parse a rule file within `lim` (a larger file is not even read); the error
names the file. -/
def loadRuleFile (path : System.FilePath) (lim : RuleSet.Limits := {}) : IO (RuleSet.RuleSet × String) := do
  let size := (← path.metadata).byteSize
  if size > lim.maxBytes.toUInt64 then
    throw (IO.userError s!"{path}: the file has {size} bytes, at most {lim.maxBytes} are allowed")
  let text ← IO.FS.readFile path
  match RuleSet.parse text lim with
  | .ok rs => return (rs, text)
  | .error e => throw (IO.userError s!"{path}:{e}")

end Skat.League
