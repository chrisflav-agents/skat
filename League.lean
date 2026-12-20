import Skat.League.Conformance

open Lean (Json)
open Skat Skat.League Skat.Protocol

/-! `skat-league`: the harness of the Skat engine leaderboard (see the README). -/

structure Options where
  registry : String := "submissions.toml"
  only : Array String := #[]
  paths : Array String := #[]
  cfg : Config := {}
  json : Option String := none
  markdown : Option String := none
  build : Bool := true
  cache : String := ".league"
  transcripts : Option String := none
  transcript : Option String := none
  /-- `docker` or `none`; by default `docker` for registry entries and `none` for `--path`. -/
  sandbox : Option String := none
  sandboxCfg : SandboxConfig := {}
  /-- Registry to compare with (`changed`). -/
  base : Option String := none
  /-- Commit of this repository the run belongs to (default: `git rev-parse HEAD`). -/
  commit : Option String := none
  /-- Downloads of assets; the cache is `CACHE/assets`. -/
  assetCfg : AssetConfig := {}
deriving Inhabited

/-- Are the submissions run in containers? -/
def Options.sandboxed (o : Options) : Bool :=
  match o.sandbox with
  | some s => s == "docker"
  | none => o.paths.isEmpty

def usage : String :=
  "usage: skat-league <command> [options]

commands:
  run           run the submissions of the registry (or --path DIRS) in the leagues
  conformance   run the conformance suite against one submission (--path DIR or --only NAME)
  list          list the registry
  fetch         check out the registry entries at their pinned commits
  assets        download, check and put into place the assets of the submissions
  changed       list the registry entries that are new or changed against --base FILE

Registry entries are built and run in containers (--sandbox docker, the default
without --path): no network, fixed CPU, memory and process limits, a read-only
filesystem with a private /tmp per process, no capabilities, a non-root user.
WARNING: with --path the default is --sandbox none: the build and run commands
run as local processes without any of these limits. Use it for your own code only.

options:
  --registry FILE    registry (default submissions.toml)
  --only A,B         only these registry entries
  --path DIR         a submission directory instead of the registry (repeatable)
  --leagues L        comma separated: open, play, bidding, full (default all)
  --games G          game patterns of open positions and play games (default suit,grand,null)
  --positions N      open-league positions per game pattern (default 9)
  --deals N          deals per game pattern (play) or in total (bidding, full) (default 4)
  --seed N           random seed (default 1)
  --parallel N       deals played at the same time (default 1)
  --timeout MS       time limit per answer (default 10000)
  --hello-timeout MS time limit for the start and handshake (default 30000)
  --json FILE        write the results as JSON
  --markdown FILE    write the results as Markdown tables
  --no-build         do not run the build commands
  --cache DIR        checkouts of registry entries (default .league)
  --transcripts DIR  record every message of every submission (run)
  --transcript FILE  record every message (conformance)
  --quiet            discard the submissions' stderr
  --sandbox S        docker or none (default: docker for registry entries, none with --path)
  --docker CMD       container runtime with Docker's command line (default docker)
  --cpus N           CPUs per container (default 1)
  --memory-mb N      memory per container in MiB (default 2048)
  --pids N           processes per container (default 256)
  --build-timeout S  time limit per build in seconds (default 1800)
  --curl CMD         program with curl's command line for the assets (default curl)
  --asset-max-mb N   size cap per asset in MiB (default 100)
  --assets-max-mb N  size cap of all assets of a submission in MiB (default 200)
  --base FILE        registry to compare with (changed)
  --commit SHA       commit of this repository recorded in the results"

def splitList (s : String) : Array String :=
  ((s.splitOn ",").map (·.trimAscii.toString) |>.filter (· ≠ "")).toArray

def parseOptions : List String → Options → Except String Options
  | [], o => .ok o
  | "--no-build" :: rest, o => parseOptions rest { o with build := false }
  | "--quiet" :: rest, o => parseOptions rest { o with cfg.limits.stderr := false }
  | flag :: value :: rest, o => do
    let num : Except String Nat := match value.toNat? with
      | some n => .ok n
      | none => .error s!"{flag} expects a number"
    let o ← match flag with
      | "--registry" => pure { o with registry := value }
      | "--only" => pure { o with only := splitList value }
      | "--path" => pure { o with paths := o.paths.push value }
      | "--leagues" => pure { o with cfg.leagues := splitList value }
      | "--games" => pure { o with cfg.games := splitList value }
      | "--positions" => do pure { o with cfg.positions := ← num }
      | "--deals" => do pure { o with cfg.deals := ← num }
      | "--seed" => do pure { o with cfg.seed := ← num }
      | "--parallel" => do pure { o with cfg.parallel := max 1 (← num) }
      | "--timeout" => do pure { o with cfg.limits.requestMs := ← num }
      | "--hello-timeout" => do pure { o with cfg.limits.helloMs := ← num }
      | "--json" => pure { o with json := some value }
      | "--markdown" => pure { o with markdown := some value }
      | "--cache" => pure { o with cache := value }
      | "--transcripts" => pure { o with transcripts := some value }
      | "--transcript" => pure { o with transcript := some value }
      | "--sandbox" =>
        if value == "docker" || value == "none" then pure { o with sandbox := some value }
        else .error "--sandbox expects docker or none"
      | "--docker" => pure { o with sandboxCfg.runtime := value }
      | "--cpus" => pure { o with sandboxCfg.cpus := value }
      | "--memory-mb" => do pure { o with sandboxCfg.memoryMb := ← num }
      | "--pids" => do pure { o with sandboxCfg.pids := ← num }
      | "--build-timeout" => do pure { o with sandboxCfg.buildTimeoutS := ← num }
      | "--curl" => pure { o with assetCfg.curl := value }
      | "--asset-max-mb" => do pure { o with assetCfg.limits.maxFileBytes := (← num) * 1024 * 1024 }
      | "--assets-max-mb" => do pure { o with assetCfg.limits.maxTotalBytes := (← num) * 1024 * 1024 }
      | "--base" => pure { o with base := some value }
      | "--commit" => pure { o with commit := some value }
      | _ => .error s!"unknown option {flag}"
    parseOptions rest o
  | [flag], _ => .error s!"unknown or incomplete option {flag}"

/-- A submission to run: its directory, whether it belongs to this repository, its source. -/
structure Target where
  name : String
  dir : System.FilePath
  isLocal : Bool
  source : Json
  /-- Why the submission could not be checked out. -/
  error : Option String := none
  /-- The name of the registry entry; `none` for `--path`. -/
  registryName : Option String := none

/--
The manifest of a target. For a registry entry its name must be the entry's,
and the registry's name is the one used for the image, the results and the site.
-/
def Target.manifest (o : Options) (t : Target) : IO Manifest := do
  let m ← loadManifest t.dir o.assetCfg.limits
  IO.ofExcept (checkRegistryName t.registryName m)
  return { m with name := t.registryName.getD m.name }

def targets (o : Options) : IO (Array Target) := do
  if !o.paths.isEmpty then
    return o.paths.map fun (p : String) => { name := p, dir := p, isLocal := true, source := Json.mkObj [("path", Json.str p)] }
  let entries ← match parseRegistry (← IO.FS.readFile o.registry) with
    | .ok es => pure es
    | .error e => throw (IO.userError s!"{o.registry}: {e}")
  let entries := if o.only.isEmpty then entries else entries.filter (o.only.contains ·.name)
  for n in o.only do
    if !entries.any (·.name == n) then throw (IO.userError s!"no registry entry {n}")
  let root ← IO.currentDir
  entries.mapM fun e => do
    let source := match e.source with
      | .path p => Json.mkObj [("path", Json.str p)]
      | .repo url rev => Json.mkObj [("repo", Json.str url), ("rev", Json.str rev)]
    let isLocal := e.source matches .path _
    try
      return { name := e.name, dir := ← entryDir root o.cache e, isLocal, source
               registryName := some e.name }
    catch err =>
      return { name := e.name, dir := ".", isLocal, source, error := some (toString err)
               registryName := some e.name }

/-! ## Markdown -/

def get (j : Json) (path : List String) : Json :=
  path.foldl (fun j k => (j.getObjVal? k).toOption.getD .null) j

def fmt (j : Json) : String :=
  match j with
  | .null => "–"
  | .str s => s
  | .num n => toString n
  | .bool b => toString b
  | j => j.compress

def row (cells : List String) : String := "| " ++ " | ".intercalate cells ++ " |"

def table (header : List String) (rows : Array (List String)) : String :=
  "\n".intercalate ([row header, row (header.map fun _ => "---")] ++ rows.toList.map row)

def openCell (j : Json) : String :=
  let c := get j ["correct"]
  let n := get j ["positions"]
  if n == .null then "–" else s!"{fmt c}/{fmt n}"

def diffCell (j : Json) : String :=
  if get j ["diff"] == .null then "–"
  else s!"{fmt (get j ["diff", "mean"])} ± {fmt (get j ["diff", "stderr"])}"

def markdown (res : Json) (cfg : Config) : String := Id.run do
  let subs := match get res ["submissions"] with
    | .arr xs => xs
    | _ => #[]
  let mut out := s!"Seed {cfg.seed}; game patterns {", ".intercalate cfg.games.toList}; " ++
    s!"{cfg.positions} open positions per pattern; {cfg.deals} deals per match.\n"
  out := out ++ "\n### Submissions\n\n" ++ table
    ["Submission", "Language", "Capabilities", "Games", "Lines", "gzip bytes", "Model bytes",
     "Peak memory (MB)",
     "OOM kills", "Failures"]
    (subs.map fun s =>
      [fmt (get s ["name"]), fmt (get s ["language"]),
       ", ".intercalate ((match get s ["capabilities"] with | .arr xs => xs.toList.map fmt | _ => [])),
       ", ".intercalate ((match get s ["games"] with | .arr xs => xs.toList.map fmt | _ => [])),
       fmt (get s ["code", "lines"]), fmt (get s ["code", "gzip_bytes"]),
       (if (match get s ["assets", "files"] with | .arr xs => xs.isEmpty | _ => true) then "–"
        else fmt (get s ["assets", "bytes"])),
       (match get s ["peak_memory_kb"] with
        | .num n => toString ((n.toFloat / 1024.0).round.toUInt64)
        | _ => "–"),
       fmt (get s ["oom_kills"]),
       match get s ["error"] with
       | .str e => s!"did not run: {(e.replace "|" "/").replace "\n" " "}"
       | _ => fmt (get s ["failures"])])
  let inLeague (l : String) := subs.filter fun s => get s ["leagues", l] != .null
  let openSubs := inLeague "open"
  if !openSubs.isEmpty then
    let groups := #["suit", "grand", "null"]
    out := out ++ "\n\n### Open league (double dummy, checked against the reference solver)\n\n" ++
      table (["Submission", "Correct", "Wrong", "Failed", "Median ms", "p95 ms"] ++ groups.toList)
      (openSubs.map fun s =>
        let o := get s ["leagues", "open"]
        [fmt (get s ["name"]), openCell (get o ["summary"]), fmt (get o ["summary", "wrong"]),
         fmt (get o ["summary", "failed"]), fmt (get o ["summary", "time", "median_ms"]),
         fmt (get o ["summary", "time", "p95_ms"])] ++
        groups.toList.map fun g => openCell (get o ["by_game", g]))
  for (l, title) in [("play", "Play league (contracts set by the harness)"),
      ("bidding", "Bidding league (house agent plays the cards)"), ("full", "Full league")] do
    let ss := inLeague l
    if ss.isEmpty then continue
    out := out ++ s!"\n\n### {title}\n\nPoints are Seeger-Fabian points per seat-game; Δ is the " ++
      "submission minus the house agent on the same deals and seats.\n\n"
    if l == "play" then
      out := out ++ table (["Submission", "Δ per game", "Points/game", "House points/game",
          "Invalid", "Median ms", "p95 ms"] ++ cfg.games.toList)
        (ss.map fun s =>
          let m := get s ["leagues", l]
          [fmt (get s ["name"]), diffCell m, fmt (get m ["points_per_game"]),
           fmt (get m ["house_points_per_game"]), fmt (get m ["invalid"]),
           fmt (get m ["time_play", "median_ms"]), fmt (get m ["time_play", "p95_ms"])] ++
          cfg.games.toList.map fun g => diffCell (get m ["by_game", g]))
    else
      out := out ++ table ["Submission", "Δ per game", "Points/game", "House points/game",
          "Declared (won)", "House declared (won)", "Invalid", "Median ms bidding", "Median ms play"]
        (ss.map fun s =>
          let m := get s ["leagues", l]
          [fmt (get s ["name"]), diffCell m, fmt (get m ["points_per_game"]),
           fmt (get m ["house_points_per_game"]),
           s!"{fmt (get m ["declared"])} ({fmt (get m ["declared_won"])})",
           s!"{fmt (get m ["house_declared"])} ({fmt (get m ["house_declared_won"])})",
           fmt (get m ["invalid"]), fmt (get m ["time_bidding", "median_ms"]),
           fmt (get m ["time_play", "median_ms"])])
  return out ++ "\n"

/-! ## Commands -/

/-- The asset settings with the cache under `--cache`. -/
def Options.assets (o : Options) : AssetConfig :=
  { o.assetCfg with cache := System.FilePath.mk o.cache / "assets" }

/--
Build a submission (in a container image with `--sandbox docker`, else with its
`build` command) and return how to start it.
-/
def buildSubmission (o : Options) (m : Manifest) (t : Target) : IO Command := do
  if o.sandboxed then
    if o.build then IO.eprintln s!"  build: image {imageTag m.name}"
    let ct ← buildContainer o.sandboxCfg m t.dir t.isLocal o.build
    return { run := m.run, dir := t.dir, container := some ct }
  if o.build then
    if let some b := m.build then
      IO.eprintln s!"  build: {b}"
      runTimed "sh" #["-c", b] t.dir o.sandboxCfg.buildTimeoutS
  return { run := m.run, dir := t.dir }

/--
Put the assets of a submission into place, then build it, and return how to
start it, with the assets.
-/
def prepare (o : Options) (m : Manifest) (t : Target) : IO (Command × Array PlacedAsset) := do
  if !m.assets.isEmpty then IO.eprintln s!"  assets: {m.assets.size} file(s)"
  let assets ← placeAssets o.assets (← IO.currentDir) t.dir t.isLocal m
  return (← buildSubmission o m t, assets)

/-- The image a submission ran in: tag, id and pinned base image. -/
def imageJson (cmd : Command) : List (String × Json) :=
  match cmd.container with
  | some ct => [("image", Json.mkObj [("tag", Json.str ct.image),
      ("id", if ct.imageId.isEmpty then .null else Json.str ct.imageId),
      ("base", match ct.base with | some b => Json.str b | none => .null)])]
  | none => []

def runOne (o : Options) (t : Target) (graded : IO (Array Graded)) : IO Json := do
  let m ← t.manifest o
  IO.eprintln s!"== {m.name} ({t.dir})"
  let t0 ← IO.monoMsNow
  let (cmd, assets) ← prepare o m t
  let buildMs := (← IO.monoMsNow) - t0
  let code ← codeSize t.dir m.code t.isLocal (m.assets.map (·.path))
  let transcript := o.transcripts.map fun d => System.FilePath.mk d / s!"{m.name}.jsonl"
  if let some d := o.transcripts then IO.FS.createDirAll d
  let stats ← Stats.new transcript
  -- the first process answers the handshake and the open league; the match leagues start a
  -- fresh process for every seat of every game
  let (c, hello) ← Client.start "main" cmd o.cfg.limits stats
  let sub ← Submission.new cmd o.cfg.limits stats
  let base : List (String × Json) :=
    [("name", Json.str m.name), ("author", Json.str m.author), ("language", Json.str m.language),
     ("source", t.source), ("build_seconds", Lean.toJson (buildMs / 1000)),
     ("code", Json.mkObj [("files", Lean.toJson code.files), ("lines", Lean.toJson code.lines),
       ("gzip_bytes", Lean.toJson code.gzipBytes)]),
     ("assets", assetsJson assets)] ++ imageJson cmd
  match hello with
  | .error e =>
    IO.eprintln s!"  handshake failed: {e}"
    let _ ← c.close
    return Json.mkObj (base ++ [("error", Json.str e), ("capabilities", Json.arr #[]),
      ("games", Json.arr #[])])
  | .ok hello =>
    let mut leagues : List (String × Json) := []
    try
      -- the open league first, while the first process still runs
      let order := o.cfg.leagues.filter (· == "open") ++ o.cfg.leagues.filter (· != "open")
      for l in order do
        if !capableOf hello l then continue
        IO.eprintln s!"  {l} league"
        let r ← if l == "open" then runOpen c hello (← graded) else do
          let _ ← c.close
          runMatch sub hello o.cfg l
        leagues := leagues ++ [(l, r)]
    finally
      let _ ← c.close
      sub.closeAll
    let inOrder := o.cfg.leagues.toList.filterMap fun l => (leagues.lookup l).map (l, ·)
    return Json.mkObj (base ++
      [("capabilities", Lean.toJson hello.capabilities), ("games", Lean.toJson hello.games),
       ("peak_memory_kb", Lean.toJson (← stats.peakKb.get)),
       ("oom_kills", Lean.toJson (← stats.oomKills.get)),
       ("failures", Lean.toJson (← stats.failures.get).size),
       ("leagues", Json.mkObj inOrder)])

/-- The current time in UTC, `YYYY-MM-DDTHH:MM:SSZ`. -/
def utcNow : IO String := do
  let out ← IO.Process.output { cmd := "date", args := #["-u", "+%Y-%m-%dT%H:%M:%SZ"] }
  return out.stdout.trimAscii.toString

/-- The commit of this repository: `--commit`, else `git rev-parse HEAD`, else empty. -/
def commitOf (o : Options) : IO String := do
  if let some c := o.commit then return c
  try
    let out ← IO.Process.output { cmd := "git", args := #["rev-parse", "HEAD"], stdin := .null }
    return if out.exitCode == 0 then out.stdout.trimAscii.toString else ""
  catch _ => return ""

def runCmd (o : Options) : IO UInt32 := do
  let ts ← targets o
  let patterns ← o.cfg.games.mapM fun g => match patternOf? g with
    | some p => pure (g, p)
    | none => throw (IO.userError s!"unknown game pattern {g}")
  -- the open-league positions and their exact values, computed once when first needed
  let cache ← IO.mkRef (none : Option (Array Graded))
  let graded : IO (Array Graded) := do
    if let some g ← cache.get then return g
    let t0 ← IO.monoMsNow
    let g := gradePositions (openPositions patterns o.cfg.positions o.cfg.seed)
    IO.eprintln s!"== solved {g.size} open-league positions in {(← IO.monoMsNow) - t0} ms"
    cache.set (some g)
    return g
  let mut subs := #[]
  for t in ts do
    let failed (e : String) : IO Json := do
      IO.eprintln s!"== {t.name}: {e}"
      return Json.mkObj [("name", Json.str t.name), ("source", t.source), ("error", Json.str e),
        ("capabilities", Json.arr #[]), ("games", Json.arr #[])]
    let r ← match t.error with
      | some e => failed e
      | none => try runOne o t graded catch e => failed (toString e)
    subs := subs.push r
  let sc := o.sandboxCfg
  let sandbox := if o.sandboxed then
      Json.mkObj [("runtime", Json.str "docker"), ("cpus", Json.str sc.cpus),
        ("memory_mb", Lean.toJson sc.memoryMb), ("pids", Lean.toJson sc.pids),
        ("tmpfs_mb", Lean.toJson sc.tmpfsMb), ("build_timeout_s", Lean.toJson sc.buildTimeoutS),
        ("network", Json.str "none")]
    else Json.mkObj [("runtime", Json.str "none")]
  let res := Json.mkObj [("protocol", Lean.toJson version), ("lean", Json.str Lean.versionString),
    ("date", Json.str (← utcNow)), ("commit", Json.str (← commitOf o)),
    ("config", Json.mkObj [("leagues", Lean.toJson o.cfg.leagues), ("games", Lean.toJson o.cfg.games),
      ("positions", Lean.toJson o.cfg.positions), ("deals", Lean.toJson o.cfg.deals),
      ("seed", Lean.toJson o.cfg.seed), ("timeout_ms", Lean.toJson o.cfg.limits.requestMs),
      ("hello_timeout_ms", Lean.toJson o.cfg.limits.helloMs), ("sandbox", sandbox)]),
    ("submissions", Json.arr subs)]
  if let some f := o.json then IO.FS.writeFile f (res.pretty ++ "\n")
  let md := markdown res o.cfg
  if let some f := o.markdown then IO.FS.writeFile f md
  IO.println md
  return 0

def conformanceCmd (o : Options) : IO UInt32 := do
  let ts ← targets o
  let some t := ts[0]? | throw (IO.userError "conformance needs --path DIR or --only NAME")
  if ts.size > 1 then throw (IO.userError "conformance runs one submission at a time")
  if let some e := t.error then throw (IO.userError e)
  let m ← t.manifest o
  let (cmd, _) ← prepare o m t
  let ok ← conformance cmd o.cfg.limits (some m) o.transcript
  return if ok then 0 else 1

def main (args : List String) : IO UInt32 := do
  let (cmd, rest) := match args with
    | c :: r => (c, r)
    | [] => ("help", [])
  let o ← match parseOptions rest {} with
    | .ok o => pure o
    | .error e =>
      IO.eprintln e
      IO.eprintln usage
      return 2
  match cmd with
  | "run" => runCmd o
  | "conformance" => conformanceCmd o
  | "changed" =>
    let some base := o.base | throw (IO.userError "changed needs --base FILE")
    let read (f : String) : IO (Array Entry) := do
      match parseRegistry (← IO.FS.readFile f) with
      | .ok es => pure es
      | .error e => throw (IO.userError s!"{f}: {e}")
    -- a missing base registry: everything is new
    let old ← if ← System.FilePath.pathExists base then read base else pure #[]
    for e in changedEntries old (← read o.registry) do IO.println e.name
    return 0
  | "assets" =>
    let mut ok := true
    for t in ← targets o do
      try
        if let some e := t.error then throw (IO.userError e)
        let m ← t.manifest o
        for p in ← placeAssets o.assets (← IO.currentDir) t.dir t.isLocal m do
          IO.println s!"{t.name}\t{p.asset.path}\t{p.bytes}\t{p.asset.sha256}"
      catch e =>
        IO.eprintln s!"{t.name}: {e}"
        ok := false
    return if ok then 0 else 1
  | "list" | "fetch" =>
    let entries ← match parseRegistry (← IO.FS.readFile o.registry) with
      | .ok es => pure es
      | .error e => throw (IO.userError s!"{o.registry}: {e}")
    for e in entries do
      match e.source with
      | .path p => IO.println s!"{e.name}\t{p}"
      | .repo url rev =>
        if cmd == "fetch" then
          let dir ← fetchEntry o.cache e.name url rev
          IO.println s!"{e.name}\t{dir}"
        else IO.println s!"{e.name}\t{url}@{rev}"
    return 0
  | _ =>
    IO.println usage
    return if cmd == "help" || cmd == "--help" then 0 else 2
