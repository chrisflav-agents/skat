import Skat.Engine

/-!
# Duplicate matches

Compare two agent types with low variance: every deal is played six times,
once with A in each seat against two copies of B and once with B in each seat
against two copies of A. Card luck cancels, so the per-deal difference in
Seeger-Fabian points per seat is an unbiased, low-variance skill estimate.
-/

namespace Skat

/-- Creates a fresh agent from a seed. -/
abbrev AgentFactory := Nat → IO Agent

structure SideStats where
  /-- Seeger-Fabian points summed over all seat-games of this side. -/
  points : Int := 0
  seatGames : Nat := 0
  declared : Nat := 0
  declaredWon : Nat := 0
deriving Inhabited

structure ArenaReport where
  a : SideStats := {}
  b : SideStats := {}
  /-- Per deal: average points per seat of A minus those of B. -/
  diffs : Array Float := #[]
  passed : Nat := 0
  /-- Every game played, with the seats of side A. -/
  games : Array (DealRecord × List Seat) := #[]
deriving Inhabited

namespace ArenaReport

def mean (xs : Array Float) : Float := xs.foldl (· + ·) 0.0 / (max 1 xs.size).toFloat

def stdError (xs : Array Float) : Float :=
  let m := mean xs
  let var := xs.foldl (fun acc x => acc + (x - m) * (x - m)) 0.0 / (max 1 (xs.size - 1)).toFloat
  Float.sqrt (var / (max 1 xs.size).toFloat)

private def perSeat (s : SideStats) : Float := (Float.ofInt s.points) / (max 1 s.seatGames).toFloat

def summary (r : ArenaReport) (nameA nameB : String) : String :=
  let line (n : String) (s : SideStats) :=
    s!"{n}: {perSeat s} points per seat-game, declared {s.declared}, won {s.declaredWon}"
  s!"{r.diffs.size} deals ({6 * r.diffs.size} games, {r.passed} passed)\n" ++
    line nameA r.a ++ "\n" ++ line nameB r.b ++ "\n" ++
    s!"{nameA} - {nameB}: {mean r.diffs} ± {stdError r.diffs} points per seat-game"

end ArenaReport

private def addGame (stats : SideStats) (rec : DealRecord) (seats : List Seat) : SideStats :=
  let pts := rec.tournamentPoints
  let stats := seats.foldl (init := stats) fun s seat =>
    { s with points := s.points + pts[seat.val]!, seatGames := s.seatGames + 1 }
  match rec.declarer, rec.result with
  | some d, some res =>
    if seats.contains d then
      { stats with declared := stats.declared + 1
                   declaredWon := stats.declaredWon + (if res.won then 1 else 0) }
    else stats
  | _, _ => stats

/-- Plays one deal with three agents, e.g. `playDeal` or a game with a fixed contract. -/
abbrev DealRunner := Vector Agent 3 → Deal → IO DealRecord

/-- Play one deal in all six seatings. -/
def duplicateDeal (mkA mkB : AgentFactory) (deal : Deal) (seed : Nat)
    (run : DealRunner := fun agents deal => playDeal agents deal) :
    IO (SideStats × SideStats × Nat × Array (DealRecord × List Seat)) := do
  let mut a : SideStats := {}
  let mut b : SideStats := {}
  let mut passed := 0
  let mut games := #[]
  for (lone, isA) in [(0, true), (1, true), (2, true), (0, false), (1, false), (2, false)] do
    let make (k : Nat) : IO Agent := (if (k == lone) == isA then mkA else mkB) (seed * 7 + k)
    let agents : Vector Agent 3 := #v[← make 0, ← make 1, ← make 2]
    let rec_ ← run agents deal
    if rec_.result.isNone then passed := passed + 1
    let seatsA := [0, 1, 2].filter (fun k => (k == lone) == isA) |>.map seatOf
    let seatsB := [0, 1, 2].filter (fun k => (k == lone) != isA) |>.map seatOf
    a := addGame a rec_ seatsA
    b := addGame b rec_ seatsB
    games := games.push (rec_, seatsA)
  return (a, b, passed, games)

/-- Run a duplicate match over `deals` random deals, `parallel` deals at a time. -/
def runArena (mkA mkB : AgentFactory) (deals seed parallel : Nat)
    (progress : Nat → ArenaReport → IO Unit := fun _ _ => pure ())
    (run : DealRunner := fun agents deal => playDeal agents deal) : IO ArenaReport := do
  let mut g := Rng.ofSeed seed
  let mut report : ArenaReport := {}
  let mut done := 0
  while done < deals do
    let n := min parallel (deals - done)
    let mut tasks := #[]
    for i in [0:n] do
      let (deal, g') := Deal.random g
      g := g'
      tasks := tasks.push (← IO.asTask (duplicateDeal mkA mkB deal (seed + done + i) run))
    for t in tasks do
      let (a, b, passed, games) ← IO.ofExcept t.get
      let perSeat (s : SideStats) := (Float.ofInt s.points) / (max 1 s.seatGames).toFloat
      let diff := perSeat a - perSeat b
      report := { report with
        a := { points := report.a.points + a.points, seatGames := report.a.seatGames + a.seatGames
               declared := report.a.declared + a.declared
               declaredWon := report.a.declaredWon + a.declaredWon }
        b := { points := report.b.points + b.points, seatGames := report.b.seatGames + b.seatGames
               declared := report.b.declared + b.declared
               declaredWon := report.b.declaredWon + b.declaredWon }
        diffs := report.diffs.push diff
        passed := report.passed + passed
        games := report.games ++ games }
    done := done + n
    progress done report
  return report

end Skat