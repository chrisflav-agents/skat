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
  out : Option String := none
  verbose : Bool := false
  seedSet : Bool := false
  humans : String := "0"
  bot : String := "engine"
  delay : Nat := 1000
  joint : Option String := none
deriving Inhabited

def usage : String :=
  "usage: skat <command> [options]

commands:
  play     play against two engine players in the terminal
  watch    watch three engine players
  arena    duplicate match between two agent types
  table    play one deal for the haskweb web client over stdin and stdout
           (see Skat/Web.lean)

options:
  --deals N      number of deals (default 20)
  --seed N       random seed (default 1)
  --seat N       your seat when playing: 0 forehand, 1 middlehand, 2 rearhand
  --worlds N     PIMC worlds per card decision (default 32)
  --samples N    sampled deals per bidding evaluation (default 24)
  --parallel N   arena deals played concurrently (default 4)
  --a SPEC       arena agent A (default engine), see below
  --b SPEC       arena agent B (default simple)
  --out FILE     append the arena result as a tab separated line to FILE
  --humans LIST  table seats of web players, e.g. 0,2 (default 0)
  --bot SPEC     table agent in the other seats (default engine)
  --delay MS     least time a table agent takes per decision (default 1000)
  --joint FILE   joint model of the hidden cards: show its predictions at the table
  --verbose      print the engine's evaluations

agent specs: simple, random, or engine with optional settings, e.g.
  engine:worlds=16,samples=12,threshold=-20,inference=0
  (worlds, oversample, inference, samples, kinds, discards, threshold;
  --worlds and --samples set the defaults)"

def parseOptions : List String → Options → Except String Options
  | [], o => .ok o
  | "--verbose" :: rest, o => parseOptions rest { o with verbose := true }
  | flag :: value :: rest, o => do
    let num : Except String Nat := match value.toNat? with
      | some n => .ok n
      | none => .error s!"{flag} expects a number"
    let o ← match flag with
      | "--deals" => do pure { o with deals := ← num }
      | "--seed" => do pure { o with seed := ← num, seedSet := true }
      | "--seat" => do pure { o with seat := (← num) % 3 }
      | "--worlds" => do pure { o with worlds := ← num }
      | "--samples" => do pure { o with samples := ← num }
      | "--parallel" => do pure { o with parallel := max 1 (← num) }
      | "--a" => pure { o with agentA := value }
      | "--b" => pure { o with agentB := value }
      | "--out" => pure { o with out := some value }
      | "--humans" => pure { o with humans := value }
      | "--bot" => pure { o with bot := value }
      | "--delay" => do pure { o with delay := ← num }
      | "--joint" => pure { o with joint := some value }
      | _ => .error s!"unknown option {flag}"
    parseOptions rest o
  | [flag], _ => .error s!"unknown or incomplete option {flag}"

def engineConfig (o : Options) (inference : Bool := true) (tasks : Nat := 16) : EngineConfig :=
  { pimc := { worlds := o.worlds, inference, tasks }
    bid := { samples := o.samples, tasks }
    verbose := o.verbose }

def factory (o : Options) (spec : String) : Except String AgentFactory :=
  -- arena deals already run in parallel, so each agent uses fewer tasks
  let tasks := max 1 (16 / o.parallel)
  let spec := match spec.splitOn ":" with
    | "engine" :: rest =>
      ":".intercalate ("engine" :: [s!"worlds={o.worlds},samples={o.samples}," ++
        ":".intercalate rest])
    | _ => spec
  agentOfSpec spec tasks o.verbose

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
  if let some path := o.out then
    let h ← IO.FS.Handle.mk path .append
    h.putStrLn ("\t".intercalate [o.agentA, o.agentB, toString report.diffs.size, toString o.seed,
      toString o.worlds, toString o.samples, toString (ArenaReport.mean report.diffs),
      toString (ArenaReport.stdError report.diffs)])

def table (o : Options) : IO Unit := do
  let humans := ((o.humans.splitOn ",").filterMap String.toNat?).filter (· < 3) |>.map seatOf
  let bot ← IO.ofExcept (factory { o with parallel := 1 } o.bot)
  let clock ← IO.monoNanosNow
  let seed := if o.seedSet then o.seed else clock % 1000000007
  let (deal, _) := Deal.random (Rng.ofSeed seed)
  let joint ← o.joint.mapM Network.load
  Web.runTable humans.toArray bot deal seed o.delay joint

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
      | "table" => table o
      | _ =>
        IO.eprintln usage
        return 1
      return 0
  | [] =>
    IO.eprintln usage
    return 1