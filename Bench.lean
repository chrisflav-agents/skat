import Skat

open Skat Skat.Solver Skat.AI

/-!
# Solver benchmark

Reproduces the solver workload of PIMC on realistic positions: in every deal
the seat whose twelve cards suit a game kind best declares it (after the
heuristic discard), the game is played randomly up to some trick, and every
legal move of the seat to move is classified with `outcome`, sharing one
transposition table, exactly as in `evalWorld`. Runs single-threaded for
stable timings. The checksum of all outcomes must not change when the solver
is optimized.
-/

/-- A realistic game start: declarer, contract and hands after the discard. -/
def realisticStart (deal : Deal) : PlayState := Id.run do
  let mut best : Float := -1000.0
  let mut choice : Seat × GameKind := (0, .grand)
  for k in [0:3] do
    let s := seatOf k
    let twelve := deal.hands[s] ∪ deal.skat
    let kind := (promisingKinds twelve 1)[0]!
    let m := margin kind twelve
    if m > best then
      best := m
      choice := (s, kind)
  let (declarer, kind) := choice
  let twelve := deal.hands[declarer] ∪ deal.skat
  let skat := (bestDiscards kind twelve 1)[0]!
  PlayState.init { kind } declarer (deal.hands.set declarer (twelve.diff skat)) skat

/-- Benchmark positions: `deals` deals, each after 0, 3 and 6 random tricks. -/
def positions (deals : Nat) (seed : Nat) : Array (Nat × Position) := Id.run do
  let mut g := Rng.ofSeed seed
  let mut out := #[]
  for _ in [0:deals] do
    let (deal, g') := Deal.random g
    g := g'
    let start := realisticStart deal
    for tricks in [0, 3, 6] do
      let mut s := start
      let (extra, g') := g.below 3
      g := g'
      for _ in [0:3 * tricks + extra] do
        if s.isOver then break
        let moves := s.legalMoves.toArray
        let (i, g') := g.below moves.size
        g := g'
        s := s.play moves[i]!
      if !s.isOver then out := out.push (tricks, Position.ofState s)
  return out

def outcomeCode : Outcome → Nat
  | .lostSchneider => 1 | .lost => 2 | .won => 3 | .wonSchneider => 4

/--
Classify every legal move of a position with one shared table, reusing the
table of the previous position like PIMC does; returns checksum, nodes and table.
-/
def evalAllMoves (p : Position) (tt : TT) : Nat × Nat × TT :=
  let moves := p.legalMoves.toArray
  let (codes, tt) := runReusing tt (moves.mapM fun m => do
    let o ← outcome (p.play m)
    pure (outcomeCode o))
  ((codes.zipIdx.foldl (fun acc (c, i) => acc + c * (i + 1)) 0), tt[0]!.toNat, tt)

/-- Run the whole suite once; returns milliseconds per group, nodes and checksums. -/
def runSuite (ps : Array (Nat × Position)) : IO (Array (Nat × Nat × Nat × Nat)) := do
  let mut rows := #[]
  for tricks in [0, 3, 6] do
    let group := ps.filter (·.1 == tricks)
    let start ← IO.monoNanosNow
    let mut nodes := 0
    let mut sum := 0
    let mut tt := emptyTable 30
    for (_, p) in group do
      let (c, n, tt') := evalAllMoves p tt
      tt := tt'
      sum := sum + c
      nodes := nodes + n
    let ms := ((← IO.monoNanosNow) - start) / 1000000
    rows := rows.push (group.size, ms, nodes, sum)
  return rows

/-- `skat-bench [deals] [repetitions]`: report the fastest of several runs. -/
def main (args : List String) : IO Unit := do
  let deals := (args[0]?.bind String.toNat?).getD 40
  let reps := (args[1]?.bind String.toNat?).getD 3
  let ps := positions deals 2024
  IO.println s!"{ps.size} positions from {deals} deals, best of {reps} runs"
  let mut best := ← runSuite ps
  for _ in [1:reps] do
    let rows ← runSuite ps
    best := best.zipWith (fun a b => if b.2.1 < a.2.1 then b else a) rows
  let mut totalMs := 0
  let mut totalNodes := 0
  let mut checksum := 0
  for i in [0:3] do
    let (n, ms, nodes, sum) := best[i]!
    totalMs := totalMs + ms
    totalNodes := totalNodes + nodes
    checksum := checksum + sum
    let perPos := ms.toFloat / (max 1 n).toFloat
    IO.println s!"after {[0, 3, 6][i]!} tricks: {n} positions, {ms} ms ({perPos} ms each)"
    IO.println s!"  {nodes} nodes, checksum {sum}"
  let rate := totalNodes.toFloat / (max 1 totalMs).toFloat / 1000.0
  IO.println s!"total: {totalMs} ms, {totalNodes} nodes ({rate} M nodes/s), checksum {checksum}"