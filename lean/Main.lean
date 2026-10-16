import Skat

open Skat Skat.AI

/-! Command line interface: play against the engine, watch it, or run a duplicate match. -/

structure Options where
  deals : Nat := 20
  seed : Nat := 1
  seat : Nat := 0
  worlds : Nat := 32
  samples : Nat := 24
  parallel : Nat := 4
  agentA : String := "engine"
  agentB : String := "simple"
  verbose : Bool := false
deriving Inhabited

def usage : String :=
  "usage: skat <command> [options]

commands:
  play     play against two engine players in the terminal
  watch    watch three engine players
  arena    duplicate match between two agent types

options:
  --deals N      number of deals (default 20)
  --seed N       random seed (default 1)
  --seat N       your seat when playing: 0 forehand, 1 middlehand, 2 rearhand
  --worlds N     PIMC worlds per card decision (default 32)
  --samples N    sampled deals per bidding evaluation (default 24)
  --parallel N   arena deals played concurrently (default 4)
  --a NAME       arena agent A: engine, engine-noinf, simple, random (default engine)
  --b NAME       arena agent B (default simple)
  --verbose      print the engine's evaluations"

def parseOptions : List String → Options → Except String Options
  | [], o => .ok o
  | "--verbose" :: rest, o => parseOptions rest { o with verbose := true }
  | flag :: value :: rest, o => do
    let num : Except String Nat := match value.toNat? with
      | some n => .ok n
      | none => .error s!"{flag} expects a number"
    let o ← match flag with
      | "--deals" => do pure { o with deals := ← num }
      | "--seed" => do pure { o with seed := ← num }
      | "--seat" => do pure { o with seat := (← num) % 3 }
      | "--worlds" => do pure { o with worlds := ← num }
      | "--samples" => do pure { o with samples := ← num }
      | "--parallel" => do pure { o with parallel := max 1 (← num) }
      | "--a" => pure { o with agentA := value }
      | "--b" => pure { o with agentB := value }
      | _ => .error s!"unknown option {flag}"
    parseOptions rest o
  | [flag], _ => .error s!"unknown or incomplete option {flag}"

def engineConfig (o : Options) (inference : Bool := true) (tasks : Nat := 16) : EngineConfig :=
  { pimc := { worlds := o.worlds, inference, tasks }
    bid := { samples := o.samples, tasks }
    verbose := o.verbose }

def factory (o : Options) (name : String) : Except String AgentFactory :=
  -- arena deals already run in parallel, so each agent uses fewer tasks
  let tasks := max 1 (16 / o.parallel)
  match name with
  | "engine" => .ok fun seed => engineAgent "engine" (engineConfig o true tasks) seed
  | "engine-noinf" => .ok fun seed => engineAgent "engine-noinf" (engineConfig o false tasks) seed
  | "simple" => .ok fun seed => simpleAgent "simple" .firstLegal seed
  | "random" => .ok fun seed => simpleAgent "random" .random seed
  | _ => .error s!"unknown agent {name}"

def logLine (msg : String) : IO Unit := IO.println msg

def play (o : Options) : IO Unit := do
  let mut g := Rng.ofSeed o.seed
  let mut totals : Array Int := #[0, 0, 0]
  for i in [0:o.deals] do
    let (deal, g') := Deal.random g
    g := g'
    let make (k : Nat) : IO Agent :=
      if k == o.seat then pure (humanAgent "you")
      else engineAgent s!"engine {k}" (engineConfig o) (o.seed * 1000 + i * 3 + k)
    let agents : Vector Agent 3 := #v[← make 0, ← make 1, ← make 2]
    let rec_ ← playDeal agents deal (some logLine)
    if rec_.result.isNone then IO.println "Deal passed in."
    else IO.println s!"The skat was: {rec_.skat}"
    let pts := rec_.tournamentPoints
    totals := (Array.range 3).map fun k => totals[k]! + pts[k]!
    IO.println s!"Tournament points this deal (forehand, middlehand, rearhand): {pts}"
    IO.println s!"Totals: {totals}"

def watch (o : Options) : IO Unit := do
  let mut g := Rng.ofSeed o.seed
  for i in [0:o.deals] do
    let (deal, g') := Deal.random g
    g := g'
    IO.println s!"\n=== Deal {i + 1} ==="
    for k in [0:3] do
      IO.println s!"{(seatOf k).name}: {showCards (.suit .clubs) deal.hands[seatOf k]}"
    IO.println s!"Skat: {deal.skat}"
    let make (k : Nat) : IO Agent :=
      engineAgent s!"engine {k}" (engineConfig o) (o.seed * 1000 + i * 3 + k)
    let agents : Vector Agent 3 := #v[← make 0, ← make 1, ← make 2]
    let _ ← playDeal agents deal (some logLine)

def arena (o : Options) : IO Unit := do
  let mkA ← IO.ofExcept (factory o o.agentA)
  let mkB ← IO.ofExcept (factory o o.agentB)
  let start ← IO.monoMsNow
  let report ← runArena mkA mkB o.deals o.seed o.parallel fun done r => do
    let secs := ((← IO.monoMsNow) - start).toFloat / 1000.0
    let diff := s!"{ArenaReport.mean r.diffs} ± {ArenaReport.stdError r.diffs}"
    IO.println s!"[{done}/{o.deals} deals, {secs}s] {o.agentA} - {o.agentB}: {diff}"
  IO.println (report.summary o.agentA o.agentB)

def main (args : List String) : IO UInt32 := do
  match args with
  | cmd :: rest =>
    match parseOptions rest {} with
    | .error e =>
      IO.eprintln e
      IO.eprintln usage
      return 1
    | .ok o =>
      match cmd with
      | "play" => play o
      | "watch" => watch o
      | "arena" => arena o
      | _ =>
        IO.eprintln usage
        return 1
      return 0
  | [] =>
    IO.eprintln usage
    return 1