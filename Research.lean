import Skat.League.Setup
import Skat.League.Tournament
import Skat.AI.House

open Lean (Json)
open Skat Skat.League Skat.Protocol Skat.AI

/-!
`skat-research`: game records for the research scripts (`scripts/research/`).

`games` plays the play league's deals (those of `skat-league tournament` with the same
seed) with three house agents, seeded as in the tournament, and writes one JSON object per
game: the contract, the hands after the skat was put away, the skat, the bid and the auction
the agents saw (the play league holds no auction: the declarer bid 18, the others nothing) and
the tricks.
The endgame tool `scripts/research/endgame.py` cuts these games a few tricks before the
end.
-/

def usage : String :=
  "usage: skat-research games [--games suit,grand,null] [--deals N] [--from I] [--seed S]

Plays deals I .. I+N-1 of every game pattern of the play league with three house agents
and writes one JSON line per game to stdout:
  {\"stratum\", \"deal\", \"game\", \"declarer\", \"hands\", \"skat\", \"bid\", \"auction\", \"tricks\",
   \"declarer_points\"}
(default: --games suit,grand,null --deals 20 --from 0 --seed 1)"

structure Options where
  games : List String := ["suit", "grand", "null"]
  deals : Nat := 20
  start : Nat := 0
  seed : Nat := 1

def parse : List String → Options → Except String Options
  | [], o => .ok o
  | "--games" :: v :: rest, o => parse rest { o with games := v.splitOn "," }
  | "--deals" :: v :: rest, o => do parse rest { o with deals := ← (v.toNat?.elim (.error "--deals") .ok) }
  | "--from" :: v :: rest, o => do parse rest { o with start := ← (v.toNat?.elim (.error "--from") .ok) }
  | "--seed" :: v :: rest, o => do parse rest { o with seed := ← (v.toNat?.elim (.error "--seed") .ok) }
  | a :: _, _ => .error s!"unknown argument {a}"

def gameJson (stratum : String) (i : Nat) (s : Setup) (r : DealRecord) : Json :=
  Json.mkObj [("stratum", Json.str stratum), ("deal", Lean.toJson i),
    ("game", Json.str (gameName s.contract)), ("declarer", Lean.toJson s.declarer.val),
    ("hands", Json.arr (s.hands.toArray.map cardsJson)), ("skat", cardsJson s.skat),
    ("bid", Lean.toJson r.bid), ("auction", Lean.toJson s.history.toArray),
    ("tricks", Json.arr (r.tricks.map trickJson)),
    ("declarer_points", Lean.toJson ((r.result.map (·.declarerPoints)).getD 0))]

def games (o : Options) : IO Unit := do
  let out ← IO.getStdout
  for stratum in o.games do
    let some p := patternOf? stratum | throw (IO.userError s!"unknown game pattern {stratum}")
    let tasks ← (List.range o.deals).toArray.mapM fun j => IO.asTask do
      let i := o.start + j
      let setup := setupFor p (Tournament.dealOf o.seed "play" stratum i)
      let seed := Tournament.dealSeed o.seed "play" stratum i
      let agents : Vector Agent 3 := #v[← houseAgent (seed * 7), ← houseAgent (seed * 7 + 1),
        ← houseAgent (seed * 7 + 2)]
      let r ← playSetup agents setup
      return gameJson stratum i setup r
    for t in tasks do
      out.putStrLn (← IO.ofExcept t.get).compress
      out.flush

def main (args : List String) : IO UInt32 := do
  match args with
  | "games" :: rest =>
    match parse rest {} with
    | .ok o => games o; return 0
    | .error e => IO.eprintln s!"{e}\n{usage}"; return 2
  | _ => IO.eprintln usage; return 2
