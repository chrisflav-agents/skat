import Skat.League.Conformance
import Skat.League.Tournament
import Skat.League.CrossPlay
import Skat.League.Play
import Skat.League.Distill
import Skat.League.Frontier

open Lean (Json)
open Skat Skat.League Skat.Protocol

/-! `skat-league`: the harness of the Skat engine leaderboard (see the README). -/

structure Options where
  registry : String := "submissions.toml"
  only : Array String := #[]
  paths : Array String := #[]
  /-- Rule files instead of the registry (`--rules FILE`, with `--path`). -/
  rulesFiles : Array String := #[]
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
  /-- Deals per stratum by league (`tournament`, from `--plan` or `--deals-LEAGUE`). -/
  leagueDeals : Array (String × Nat) := #[]
  /-- Was `--deals` given? -/
  dealsSet : Bool := false
  chunk : Nat := 10
  boot : Nat := 1000
  /-- This shard and the number of shards (`tournament --shard K/N`). -/
  shard : Option (Nat × Nat) := none
  plan : Option String := none
  shards : Option String := none
  previous : Option String := none
  planOpts : Tournament.PlanOptions := {}
  /-- Downloads of assets; the cache is `CACHE/assets`. -/
  assetCfg : AssetConfig := {}
  /-- Was `--seed` given? -/
  seedSet : Bool := false
  /-- `play`: the engines (`NAME`, `path:DIR`, `builtin:house`) and the session. -/
  engines : Array String := #[]
  playCfg : Play.Config := {}
  noOpen : Bool := false
  /-- `crossplay`: most games without asking (`--max-games`); `crossplay`, `tournament` and `merge`:
  every game in the results (`--game-records`). -/
  maxGames : Nat := 20000
  gameRecords : Bool := false
  /-- `rules`: print the rule sets in canonical form. -/
  canonical : Bool := false
  /-- Arguments that are not options (`rules FILE ...`). -/
  files : Array String := #[]
  /-- `distill`: where to write the distilled rule sets, the bounds of the fit, whether to play
  the distilled rule sets and the house agent. -/
  skr : Option String := none
  maxLeaves : Nat := 32
  maxPositions : Nat := 4000
  replay : Bool := true
  house : Bool := true
  /-- `merge`, `tournament`: the results of `distill` to put into the results. -/
  distill : Option String := none
  /-- `frontier`: budgets, fresh and teacher deals per league, generations and mutants per
  generation of the search, and where the rule sets go. -/
  budgets : Array (String × Array Nat) := #[]
  freshDeals : Array (String × Nat) := #[]
  teacherDeals : Array (String × Nat) := #[]
  generations : Option Nat := none
  children : Option Nat := none
  significance : Option Float := none
  out : Option String := none
  /-- `merge`: the results of `frontier` to put into the results. -/
  frontier : Option String := none
deriving Inhabited

/-- Are the submissions run in containers? -/
def Options.sandboxed (o : Options) : Bool :=
  match o.sandbox with
  | some s => s == "docker"
  | none => o.paths.isEmpty && o.rulesFiles.isEmpty

def usage : String :=
  "usage: skat-league <command> [options]

commands:
  run           run the submissions of the registry (or --path DIRS) in the leagues
  conformance   run the conformance suite against one submission (--path DIR or --only NAME)
  list          list the registry
  fetch         check out the registry entries at their pinned commits
  assets        download, check and put into place the assets of the submissions
  changed       list the registry entries that are new or changed against --base FILE
  tournament    every pair of the house agent and the submissions in the match leagues,
                with ranking and ratings (--shard K/N runs one shard and writes its raw results)
  merge         merge the shards of a tournament (--shards DIR) into results with ratings
  plan          deals per league and shards of a tournament, from the last one (--previous)
  crossplay     the play league with every assignment of the participants to the seats:
                declarer and defender ratings by win/loss (with self-partner bonuses)
                and by Seeger-Fabian points (prototype)
  play          play against two engines in the browser (see docs/play.md)
  distill       the behavioural complexity of every engine (the registry, or --path / --rules,
                and the house agent): the smallest rule set that imitates its decisions
                (see docs/rules.md); writes the distilled rule sets with --skr DIR
  frontier      search the rule language for the strongest rule set within each of a ladder of
                budgets of bits per league (see docs/rules.md); writes them to --out DIR
  rules         check rule files (FILE ...) and print their complexity: rules, nodes,
                bits of their code (all, and those of the play and the bidding league),
                gzip-compressed bytes (see docs/rules.md); --canonical
                prints them in canonical form

Registry entries are built and run in containers (--sandbox docker, the default
without --path): no network, fixed CPU, memory and process limits, a read-only
filesystem with a private /tmp per process, no capabilities, a non-root user.
WARNING: with --path the default is --sandbox none: the build and run commands
run as local processes without any of these limits. Use it for your own code only.

options:
  --registry FILE    registry (default submissions.toml)
  --only A,B         only these registry entries
  --path DIR         a submission directory instead of the registry (repeatable)
  --rules FILE       a rule set (docs/rules.md) instead of the registry, named rules-<name of FILE>
                     (repeatable; with --path)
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
  --commit SHA       commit of this repository recorded in the results

tournament, merge and plan:
  --deals N          deals per game pattern (play) or in total (bidding, full) of every pair
                     (tournament default 100)
  --deals-play N, --deals-bidding N, --deals-full N   the same for one league
  --plan FILE        deals per league and job size from `plan --json`
  --chunk N          most deals per job (default 10)
  --boot N           bootstrap replicates of the ratings (default 1000)
  --shard K/N        run shard K (from 0) of N and write its raw results to --json
  --shards DIR       the raw results of all shards (merge)
  --game-records     put every game into the JSON results (tournament, merge); the raw results
                     of a shard always have them
  --previous FILE    results of the last tournament (plan)
  --target-se X      aim for this standard error of a pair's mean difference (plan)
  --se-ratio X       ... or this fraction of the median gap between ratings (default 0.25)
  --min-se X         but never below X points per game (default 1)
  --min-deals N, --max-deals N   bounds of the deals per league (default 30, 2000)
  --deal-seconds X   seconds per deal of a pair without a previous tournament (default 30)
  --shard-hours X    time budget of a shard (default 4), less the builds and the open league
  --build-seconds X  seconds to build a submission without a previous tournament (default 300)
  --open-seconds X   seconds of the open league of a submission without a previous tournament (default 120)
  --max-shards N     most shards (default 32)

crossplay (also --games, --seed, --parallel, --boot, --json, --markdown):
  --deals N          deals per game pattern; every deal is played k³ times for the k
                     participants of the pattern (default 20)
  --max-games N      refuse to start more games than this (default 20000); every game
                     starts a fresh process (a container for registry entries) per seat
  --game-records     keep every game in the JSON results

distill (also --leagues, --games, --seed, --parallel, --json, --markdown, the sandbox options):
  --deals N          deals per game pattern (play) or in total (bidding, full) of the
                     engine against the house agent (default 8 per pattern, 48)
  --deals-play N, --deals-bidding N, --deals-full N   the same for one league
  --max-leaves N     most rules per section of a distilled rule set (default 32, at most 256)
  --max-positions N  most decisions per section and league (default 4000)
  --skr DIR          write the distilled rule sets to DIR/ENGINE-LEAGUE-qLEVEL.skr
  --no-replay        do not play the distilled rule sets
  --no-house         leave out the house agent
  merge and tournament take --distill FILE: its results go into the complexity of the leagues

frontier (also --leagues, --games, --seed, --parallel, --json, --markdown, --max-leaves,
--max-positions); runs no submission, only rule sets and the house agent:
  --deals N          training deals per game pattern (play) or in total (bidding, full) of the
                     matches that score the search (default 24 per pattern, 128)
  --deals-play N, --deals-bidding N, --deals-full N   the same for one league
  --fresh-deals-play N, --fresh-deals-bidding N, --fresh-deals-full N   deals of the final
                     evaluation, of their own seeds (default 32 per pattern, 96)
  --teacher-deals-play N, --teacher-deals-bidding N   deals of the solver-labelled card play
                     (per pattern, default 16) and of the house agent's bidding (default 48)
  --budgets-play L, --budgets-bidding L, --budgets-full L   budgets in bits, comma separated
                     (default 8,16,...,1024 in the play and bidding leagues, 16,...,2048 in full)
  --generations N    generations of the search per budget (default 24)
  --children N       mutants per generation (default 4)
  --significance X   a mutant replaces the current rule set if it is better by more than X
                     standard errors of their paired difference on the training deals (default 1)
  --rules FILE       a landmark: a seed of every budget it fits and evaluated on the fresh
                     deals (repeatable; default the classics rules/minimal.skr, rules/trump-out.skr,
                     rules/classic.skr, rules/club-player.skr)
  --out DIR          the rule sets as DIR/LEAGUE-BUDGET.skr and the results as
                     DIR/frontier.json unless --json (default rules/frontier)
  merge and tournament take --frontier FILE: its results, checked (every rule set must parse,
                     enter its league and have the bits it says within its budget; what does
                     not is left out, and a file that is not such results is), go into the
                     results and the site

play:
  --engine SPEC      an engine: a registry name, path:DIR, rules:FILE or builtin:house (repeatable, at most
                     two; --path DIR is path:DIR; missing engines are house agents)
  --mode M           full (auction, skat and play, the default) or play (games set up as in
                     the play league, from --games in turn)
  --deals N          deals of the session (default: until you quit)
  --seed N           the deals (default: random)
  --port N           port on 127.0.0.1 (default: any free port)
  --human-timeout S  the house agent answers for you after S seconds (default: no limit)
  --no-open          do not open the browser
  --web DIR          the page: index.html, play.js, play.css (default web/play)"

def splitList (s : String) : Array String :=
  ((s.splitOn ",").map (·.trimAscii.toString) |>.filter (· ≠ "")).toArray

/-- A non-negative number such as `0.25` or `4`. -/
def floatOf? (s : String) : Option Float :=
  match Lean.Json.parse s with
  | .ok (.num n) => if n.mantissa ≥ 0 then some n.toFloat else none
  | _ => none

/-- `K/N` with `K < N`. -/
def shardOf? (s : String) : Option (Nat × Nat) :=
  match s.splitOn "/" with
  | [k, n] => do
    let k ← k.toNat?
    let n ← n.toNat?
    if k < n then some (k, n) else none
  | _ => none

def parseOptions : List String → Options → Except String Options
  | [], o => .ok o
  | "--no-build" :: rest, o => parseOptions rest { o with build := false }
  | "--quiet" :: rest, o => parseOptions rest { o with cfg.limits.stderr := false }
  | "--no-open" :: rest, o => parseOptions rest { o with noOpen := true }
  | "--game-records" :: rest, o => parseOptions rest { o with gameRecords := true }
  | "--canonical" :: rest, o => parseOptions rest { o with canonical := true }
  | "--no-replay" :: rest, o => parseOptions rest { o with replay := false }
  | "--no-house" :: rest, o => parseOptions rest { o with house := false }
  | flag :: value :: rest, o => do
    let num : Except String Nat := match value.toNat? with
      | some n => .ok n
      | none => .error s!"{flag} expects a number"
    let flt : Except String Float := match floatOf? value with
      | some x => .ok x
      | none => .error s!"{flag} expects a number"
    let o ← match flag with
      | "--registry" => pure { o with registry := value }
      | "--only" => pure { o with only := splitList value }
      | "--path" => pure { o with paths := o.paths.push value }
      | "--rules" => pure { o with rulesFiles := o.rulesFiles.push value }
      | "--leagues" => pure { o with cfg.leagues := splitList value }
      | "--games" => pure { o with cfg.games := splitList value }
      | "--positions" => do pure { o with cfg.positions := ← num }
      | "--deals" => do
        let n ← num
        pure { o with cfg.deals := n, dealsSet := true, planOpts.defaultDeals := n }
      | "--seed" => do pure { o with cfg.seed := ← num, seedSet := true }
      | "--engine" => pure { o with engines := o.engines.push value }
      | "--mode" =>
        if value == "full" || value == "play" then pure { o with playCfg.mode := value }
        else .error "--mode expects full or play"
      | "--port" => do
        let n ← num
        if n < 65536 then pure { o with playCfg.port := n.toUInt16 } else .error "--port expects a port"
      | "--human-timeout" => do pure { o with playCfg.humanTimeoutMs := (← num) * 1000 }
      | "--web" => pure { o with playCfg.webDir := value }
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
      | "--deals-play" => do pure { o with leagueDeals := o.leagueDeals.push ("play", ← num) }
      | "--deals-bidding" => do pure { o with leagueDeals := o.leagueDeals.push ("bidding", ← num) }
      | "--deals-full" => do pure { o with leagueDeals := o.leagueDeals.push ("full", ← num) }
      | "--chunk" => do pure { o with chunk := max 1 (← num), planOpts.chunk := max 1 (← num) }
      | "--boot" => do pure { o with boot := ← num }
      | "--max-games" => do pure { o with maxGames := ← num }
      | "--shard" => match shardOf? value with
        | some p => pure { o with shard := some p }
        | none => .error "--shard expects K/N with K < N"
      | "--plan" => pure { o with plan := some value }
      | "--shards" => pure { o with shards := some value }
      | "--previous" => pure { o with previous := some value }
      | "--target-se" => do pure { o with planOpts.targetSe := some (← flt) }
      | "--se-ratio" => do pure { o with planOpts.seRatio := ← flt }
      | "--min-se" => do pure { o with planOpts.minSe := ← flt }
      | "--min-deals" => do pure { o with planOpts.minDeals := ← num }
      | "--max-deals" => do pure { o with planOpts.maxDeals := ← num }
      | "--deal-seconds" => do pure { o with planOpts.dealSeconds := ← flt }
      | "--shard-hours" => do pure { o with planOpts.shardHours := ← flt }
      | "--build-seconds" => do pure { o with planOpts.buildSeconds := ← flt }
      | "--open-seconds" => do pure { o with planOpts.openSeconds := ← flt }
      | "--max-shards" => do pure { o with planOpts.maxShards := max 1 (← num) }
      | "--skr" => pure { o with skr := some value }
      | "--max-leaves" => do pure { o with maxLeaves := min Distill.maxLeavesBound (max 1 (← num)) }
      | "--max-positions" => do pure { o with maxPositions := max 1 (← num) }
      | "--distill" => pure { o with distill := some value }
      | "--frontier" => pure { o with frontier := some value }
      | "--out" => pure { o with out := some value }
      | "--generations" => do pure { o with generations := some (← num) }
      | "--children" => do pure { o with children := some (max 1 (← num)) }
      | "--significance" => do pure { o with significance := some (← flt) }
      | "--budgets-play" | "--budgets-bidding" | "--budgets-full" =>
        let bs := (splitList value).filterMap (·.toNat?)
        if bs.isEmpty || bs.size != (splitList value).size then .error s!"{flag} expects numbers, comma separated"
        else pure { o with budgets := o.budgets.push (((flag.drop 10).toString), bs) }
      | "--fresh-deals-play" | "--fresh-deals-bidding" | "--fresh-deals-full" => do
        pure { o with freshDeals := o.freshDeals.push (((flag.drop 14).toString), ← num) }
      | "--teacher-deals-play" | "--teacher-deals-bidding" => do
        pure { o with teacherDeals := o.teacherDeals.push (((flag.drop 16).toString), ← num) }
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
  /-- A rule set: its file, relative to `dir`. -/
  rules : Option String := none

/--
The manifest of a target. For a registry entry its name must be the entry's,
and the registry's name is the one used for the image, the results and the site.
-/
def Target.manifest (o : Options) (t : Target) : IO Manifest := do
  let m ← loadManifest t.dir o.assetCfg.limits
  IO.ofExcept (checkRegistryName t.registryName m)
  return { m with name := t.registryName.getD m.name }

/-- The name of a rule set given by `--rules FILE`: `rules-` and the file's stem, as in the
registry (`rules/classic.skr` is `rules-classic`). -/
def rulesNameOf (file : String) : String :=
  "rules-" ++ ((System.FilePath.mk file).fileStem.getD file)

/-- Refuse participants of the same name, or of the house agent's: their results and games
would be mixed up. -/
def checkNames (names : Array String) : IO Unit := do
  for i in [0:names.size] do
    let n := names[i]!
    if n == Tournament.houseName then throw (IO.userError s!"a participant may not be named {n}")
    if (names.extract 0 i).contains n then throw (IO.userError s!"two participants are named {n}")

def targets (o : Options) : IO (Array Target) := do
  if !o.paths.isEmpty || !o.rulesFiles.isEmpty then
    let rules := o.rulesFiles.map fun (p : String) =>
      { name := rulesNameOf p, dir := ".", isLocal := true
        source := Json.mkObj [("path", Json.str p)], rules := some p : Target }
    checkNames (rules.map (·.name))
    return o.paths.map (fun (p : String) => { name := p, dir := p, isLocal := true, source := Json.mkObj [("path", Json.str p)] }) ++
      rules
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
      if let some f := e.rules then
        let dir ← match e.source with
          | .path _ => pure root
          | .repo .. => entryDir root o.cache e
        let source := match e.source with
          | .path _ => source
          | .repo .. => source.setObjVal! "file" (Json.str f)
        return { name := e.name, dir, isLocal, source, registryName := some e.name, rules := some f }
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

/-- A target, built and started: its fields in the results and the client of its handshake. -/
structure Started where
  base : List (String × Json)
  client : Client
  hello : Except String Hello
  stats : Stats
  cmd : Command

def startTarget (o : Options) (t : Target) : IO Started := do
  let m ← t.manifest o
  IO.eprintln s!"== {m.name} ({t.dir})"
  let t0 ← IO.monoMsNow
  let (cmd, assets) ← prepare o m t
  let buildMs := (← IO.monoMsNow) - t0
  let code ← codeSize t.dir m.code t.isLocal (m.assets.map (·.path))
  let transcript := o.transcripts.map fun d => System.FilePath.mk d / s!"{m.name}.jsonl"
  if let some d := o.transcripts then IO.FS.createDirAll d
  let stats ← Stats.new transcript
  let (c, hello) ← Client.start "main" cmd o.cfg.limits stats
  let base : List (String × Json) :=
    [("name", Json.str m.name), ("author", Json.str m.author), ("language", Json.str m.language),
     ("source", t.source), ("build_seconds", Lean.toJson (buildMs / 1000)),
     ("code", Json.mkObj [("files", Lean.toJson code.files), ("lines", Lean.toJson code.lines),
       ("gzip_bytes", Lean.toJson code.gzipBytes)]),
     ("assets", assetsJson assets)] ++ imageJson cmd
  return { base, client := c, hello, stats, cmd }

/-- A rule set, loaded: its fields in the results, the rules and the handshake it stands for. -/
structure LoadedRules where
  name : String
  base : List (String × Json)
  rules : RuleSet.RuleSet
  hello : Hello
  stats : Stats

/--
Load the rule set of a target: parse it and measure it, the bits of its code
(`Skat.RuleSet.bits`) and the size of its file as for the code of a submission.
-/
def loadRules (t : Target) (file : String) : IO LoadedRules := do
  if !t.isLocal && !(← staysInside t.dir file) then
    throw (IO.userError s!"rule file {file} leaves the repository")
  let (rs, text) ← loadRuleFile (t.dir / file)
  let name := t.registryName.getD t.name
  IO.eprintln s!"== {name} (rules {t.dir / file})"
  let code ← codeSize t.dir #[file] t.isLocal
  let info := RuleSet.metadata text
  let base : List (String × Json) :=
    [("name", Json.str name), ("author", Json.str ((info.lookup "author").getD "")),
     ("language", Json.str "rules"), ("kind", Json.str "rules"), ("source", t.source),
     ("build_seconds", Lean.toJson (0 : Nat)),
     ("code", Json.mkObj [("files", Lean.toJson code.files), ("lines", Lean.toJson code.lines),
       ("gzip_bytes", Lean.toJson code.gzipBytes)]),
     ("complexity", rulesComplexityJson rs), ("assets", assetsJson #[])]
  return { name, base, rules := rs, hello := rulesHello name rs, stats := ← Stats.new }

/-- A tournament entrant for a loaded rule set. -/
def LoadedRules.entrant (r : LoadedRules) (o : Options) : IO Tournament.Entrant := do
  return { name := r.name, hello := r.hello, rules := some r.rules
           sub := ← Submission.new { run := "", dir := "." } o.cfg.limits r.stats
           tallies := ← Tournament.matchLeagues.mapM fun l => do return (l, ← Tally.new) }

/-- The fields of a rule set's results after its leagues. -/
def LoadedRules.fields (r : LoadedRules) (leagues : List (String × Json)) : Json :=
  Json.mkObj (r.base ++
    [("capabilities", Lean.toJson r.hello.capabilities), ("games", Lean.toJson r.hello.games),
     ("peak_memory_kb", Lean.toJson (0 : Nat)), ("oom_kills", Lean.toJson (0 : Nat)),
     ("failures", Lean.toJson (0 : Nat)), ("leagues", Json.mkObj leagues)])

/-- The match leagues of a rule set against the house agent (it cannot enter the open league). -/
def runRules (o : Options) (t : Target) (file : String) : IO Json := do
  let r ← loadRules t file
  let mut leagues : List (String × Json) := []
  for l in o.cfg.leagues do
    if l == "open" || !capableOf r.hello l then continue
    IO.eprintln s!"  {l} league"
    let res ← runMatchWith (fun tally bidding play => rulesFactory r.name r.rules r.stats tally bidding play)
      r.stats (pure ()) r.hello o.cfg l
    leagues := leagues ++ [(l, res)]
  return r.fields leagues

def runOne (o : Options) (t : Target) (graded : IO (Array Graded)) : IO Json := do
  if let some f := t.rules then return ← runRules o t f
  let ⟨base, c, hello, stats, cmd⟩ ← startTarget o t
  -- the first process answers the handshake and the open league; the match leagues start a
  -- fresh process for every seat of every game
  let sub ← Submission.new cmd o.cfg.limits stats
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

def sandboxJson (o : Options) : Json :=
  let sc := o.sandboxCfg
  if o.sandboxed then
    Json.mkObj [("runtime", Json.str "docker"), ("cpus", Json.str sc.cpus),
      ("memory_mb", Lean.toJson sc.memoryMb), ("pids", Lean.toJson sc.pids),
      ("tmpfs_mb", Lean.toJson sc.tmpfsMb), ("build_timeout_s", Lean.toJson sc.buildTimeoutS),
      ("network", Json.str "none")]
  else Json.mkObj [("runtime", Json.str "none")]

/-- The open-league positions and their exact values, computed once when first needed. -/
def gradedPositions (o : Options) : IO (IO (Array Graded)) := do
  let patterns ← o.cfg.games.mapM fun g => match patternOf? g with
    | some p => pure (g, p)
    | none => throw (IO.userError s!"unknown game pattern {g}")
  let cache ← IO.mkRef (none : Option (Array Graded))
  return do
    if let some g ← cache.get then return g
    let t0 ← IO.monoMsNow
    let g := gradePositions (openPositions patterns o.cfg.positions o.cfg.seed)
    IO.eprintln s!"== solved {g.size} open-league positions in {(← IO.monoMsNow) - t0} ms"
    cache.set (some g)
    return g

def runCmd (o : Options) : IO UInt32 := do
  let ts ← targets o
  let graded ← gradedPositions o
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
  checkNames (subs.map fun s => Tournament.strOf (get s ["name"]))
  let sandbox := sandboxJson o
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

/-! ## Tournaments -/

/-- The settings of a tournament from the options and `--plan`. -/
def settingsOf (o : Options) : IO Tournament.Settings := do
  let mut deals := o.leagueDeals
  let mut chunk := o.chunk
  if let some f := o.plan then
    let p ← IO.ofExcept (Json.parse (← IO.FS.readFile f))
    for (l, n) in fields (get p ["deals"]) do
      if !deals.any (·.1 == l) then deals := deals.push (l, Tournament.natOf n)
    if let some c := (get p ["chunk"]).getNat?.toOption then chunk := max 1 c
  return { leagues := o.cfg.leagues, games := o.cfg.games, deals
           defaultDeals := if o.dealsSet then o.cfg.deals else 100
           seed := o.cfg.seed, chunk, boot := o.boot }
where fields (j : Json) : List (String × Json) := match j with
  | .obj kvs => kvs.toList
  | _ => []

def fmtF (x : Float) : String := toString (round2 x)

/-- The ranking and the ratings of a tournament as Markdown tables. -/
def tournamentMarkdown (res : Json) : String := Id.run do
  let mut out := ""
  for (l, title) in [("play", "Play league"), ("bidding", "Bidding league"), ("full", "Full league")] do
    let lg := get res ["tournament", "leagues", l]
    if lg == .null then continue
    out := out ++ s!"\n\n### {title}: ranking\n\nCopeland score: opponents beaten minus opponents lost to, " ++
      "by the 95% interval of the mean difference. Nash: expected points per seat-game against the " ++
      "equilibrium mix of the participants.\n\n" ++
      table ["Rank", "Participant", "Copeland", "Won", "Lost", "Equal", "Undecided", "Nash", "95% interval", "Share of the mix"]
        ((Tournament.arrOf (get lg ["ranking"])).map fun r =>
          [fmt (get r ["rank"]), fmt (get r ["name"]), fmt (get r ["copeland"]), fmt (get r ["wins"]),
           fmt (get r ["losses"]), fmt (get r ["equal"]), fmt (get r ["undecided"]), fmt (get r ["nash", "score"]),
           s!"[{fmt (get r ["nash", "ci_low"])}, {fmt (get r ["nash", "ci_high"])}]", fmt (get r ["nash", "weight"])])
    let ratings := match get lg ["ratings"] with | .arr xs => xs | _ => #[]
    let sorted := ratings.qsort fun a b => Tournament.floatOf (get a ["rating"]) > Tournament.floatOf (get b ["rating"])
    out := out ++ s!"\n\n### {title}: ratings\n\nPoints per seat-game better than the house agent, " ++
      s!"{fmt (get lg ["deals_per_stratum"])} deals per pair and game type, 95% bootstrap intervals.\n\n" ++
      table ["Rank", "Participant", "Rating", "95% interval", "s.e.", "Deals"]
        (sorted.zipIdx.map fun (r, k) =>
          [toString (k + 1), fmt (get r ["name"]), fmt (get r ["rating"]),
           s!"[{fmt (get r ["ci_low"])}, {fmt (get r ["ci_high"])}]", fmt (get r ["stderr"]),
           fmt (get r ["deals"])])
    let cx := get lg ["complexity"]
    let pts := Tournament.arrOf (get cx ["points"])
    if pts.any (get · ["kind"] == Json.str "rules") then
      out := out ++ s!"\n\n### {title}: complexity\n\nBits: exact code length of the sections a rule set plays in this league (docs/rules.md); " ++
        "for other submissions 8 × the gzip-compressed bytes of their source (marked ~). Δ best: the " ++
        s!"mean difference to the best engine, {fmt (get cx ["best_engine"])}, on the same deals. " ++
        "Frontier: no other rule set has at " ++
        "most the bits and at least the rating.\n\n" ++
        table ["Participant", "Kind", "Bits", "Rating", "Δ best", "Frontier (rule sets)"]
          ((pts.qsort fun a b => Tournament.floatOf (get a ["bits"]) < Tournament.floatOf (get b ["bits"])).map fun r =>
            [fmt (get r ["name"]), fmt (get r ["kind"]),
             (if get r ["exact"] == Json.bool true || get r ["bits"] == .null then "" else "~") ++ fmt (get r ["bits"]),
             fmt (get r ["rating"]),
             (if get r ["vs_best"] == .null then "–" else
               s!"{fmt (get r ["vs_best", "mean"])} ± {fmt (get r ["vs_best", "stderr"])}"),
             if get r ["pareto_rules"] == Json.bool true then "yes" else ""])
  return out

/-- The largest results of `frontier` that `merge` reads. -/
def frontierMaxBytes : Nat := 4 * 1024 * 1024

/-- The results of `skat-league frontier` in `f`, checked (`Frontier.checked`): only rule sets
that parse, enter their league and have the bits they say, within their budget. -/
def readFrontier (f : String) : IO (Except String Json) := do
  try
    let size := (← System.FilePath.metadata f).byteSize
    if size > frontierMaxBytes.toUInt64 then return .error s!"{size} bytes, at most {frontierMaxBytes}"
    match Json.parse (← IO.FS.readFile f) with
    | .error e => return .error e
    | .ok j => match Frontier.checked j with
      | some fr => return .ok fr
      | none => return .error "not the results of skat-league frontier"
  catch e => return .error (toString e)

def mergeAndWrite (o : Options) (shards : Array Json) : IO UInt32 := do
  let distill ← match o.distill with
    | some f => IO.ofExcept (Json.parse (← IO.FS.readFile f))
    | none => pure .null
  if distill != .null && Tournament.strOf (get distill ["kind"]) != "distill" then
    throw (IO.userError "--distill expects the results of skat-league distill")
  let res ← match Tournament.merge shards o.gameRecords distill with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"merge: {e}")
  let res ← match o.frontier with
    | some f => do
      match ← readFrontier f with
      | .ok fr => pure (res.setObjVal! "frontier" fr)
      | .error e => IO.eprintln s!"merge: leaving out the frontier of {f}: {e}"; pure res
    | none => pure res
  if let some f := o.json then IO.FS.writeFile f (res.pretty ++ "\n")
  let c := get res ["config"]
  let strs (k : String) : Array String := match get c [k] with
    | .arr xs => xs.filterMap fun x => (x.getStr?).toOption
    | _ => #[]
  let cfg := { o.cfg with deals := Tournament.natOf (get c ["deals"]), games := strs "games"
                          positions := Tournament.natOf (get c ["positions"])
                          seed := Tournament.natOf (get c ["seed"]) }
  let md := markdown res cfg ++ tournamentMarkdown res ++ "\n"
  if let some f := o.markdown then IO.FS.writeFile f md
  IO.println md
  return 0

/--
Build and start every target that is not a rule set (its handshake), and load every rule set:
the started submissions (or why not), the rule sets, and the results of rule sets that failed to load.
-/
def startAll (o : Options) (ts : Array Target) :
    IO (Array (Target × Option Started × Option String) × Array LoadedRules × Array Json) := do
  let mut started : Array (Target × Option Started × Option String) := #[]
  let mut ruleSets : Array LoadedRules := #[]
  let mut ruleErrors : Array Json := #[]
  for t in ts do
    if let (some f, none) := (t.rules, t.error) then
      try ruleSets := ruleSets.push (← loadRules t f)
      catch e =>
        IO.eprintln s!"== {t.name}: {e}"
        ruleErrors := ruleErrors.push (Json.mkObj [("name", Json.str (t.registryName.getD t.name)),
          ("source", t.source), ("kind", Json.str "rules"), ("error", Json.str (toString e)),
          ("capabilities", Json.arr #[]), ("games", Json.arr #[])])
      continue
    match t.error with
    | some e => started := started.push (t, none, some e)
    | none =>
      try
        let st ← startTarget o t
        match st.hello with
        | .ok _ => started := started.push (t, some st, none)
        | .error e =>
          IO.eprintln s!"  handshake failed: {e}"
          let _ ← st.client.close
          started := started.push (t, some st, some e)
      catch e => started := started.push (t, none, some (toString e))
  return (started, ruleSets, ruleErrors)

def tournamentCmd (o : Options) : IO UInt32 := do
  let s ← settingsOf o
  for l in s.leagues do
    if !#["open", "play", "bidding", "full"].contains l then throw (IO.userError s!"unknown league {l}")
  let (shard, shards) := o.shard.getD (0, 1)
  let ts ← targets o
  let graded ← gradedPositions o
  -- every shard builds and starts every submission: the jobs depend on their handshakes
  let (started, ruleSets, ruleErrors) ← startAll o ts
  let mut entrants : Array Tournament.Entrant := #[]
  for (_, st, err) in started do
    let (some st, none) := (st, err) | continue
    let .ok hello := st.hello | continue
    let name := Tournament.strOf (get (Json.mkObj st.base) ["name"])
    entrants := entrants.push { name, hello, sub := ← Submission.new st.cmd o.cfg.limits st.stats
                                tallies := ← Tournament.matchLeagues.mapM fun l => do return (l, ← Tally.new) }
  for r in ruleSets do entrants := entrants.push (← r.entrant o)
  checkNames (entrants.map (·.name))
  let all := Tournament.jobs s (entrants.map fun e => (e.name, e.hello))
  let mine := Tournament.shardJobs all shard shards
  IO.eprintln s!"== shard {shard} of {shards}: {mine.size} of {all.size} jobs"
  let mut outs : Array Tournament.JobOut := #[]
  let mut counters : Array (String × String × Tournament.LeagueCounters) := #[]
  try
    -- the open league with the process of the handshake
    for j in mine do
      if j.league != "open" then continue
      let some (_, some st, none) := started.find? fun (x : Target × Option Started × Option String) =>
          x.2.1.any fun (st : Started) => Tournament.strOf (get (Json.mkObj st.base) ["name"]) == j.a | continue
      let .ok hello := st.hello | continue
      IO.eprintln s!"  open league: {j.a}"
      let t0 ← IO.monoNanosNow
      let r ← runOpen st.client hello (← graded)
      outs := outs.push { job := j, openResult := r, seconds := ((← IO.monoNanosNow) - t0).toFloat / 1.0e9 }
    for (_, st, _) in started do
      if let some st := st then let _ ← st.client.close
    for l in Tournament.matchLeagues do
      let js := mine.filter (·.league == l)
      let befores ← entrants.mapM fun e => do return (← e.sub.stats.times.get).size
      if !js.isEmpty then
        IO.eprintln s!"  {l} league: {js.size} jobs"
        outs := outs ++ (← Tournament.runLeague s l js entrants o.cfg.parallel)
        for e in entrants do e.sub.closeAll
      for (e, before) in entrants.zip befores do
        counters := counters.push (e.name, l, ← Tournament.countersOf e l before)
  finally
    for (_, st, _) in started do
      if let some st := st then let _ ← st.client.close
    for e in entrants do e.sub.closeAll
  let mut subs := #[]
  for (t, st, err) in started do
    let base := (st.map (·.base)).getD [("name", Json.str t.name), ("source", t.source)]
    match err, st with
    | none, some st =>
      let .ok hello := st.hello | continue
      let name := Tournament.strOf (get (Json.mkObj base) ["name"])
      subs := subs.push (Json.mkObj (base ++
        [("capabilities", Lean.toJson hello.capabilities), ("games", Lean.toJson hello.games),
         ("peak_memory_kb", Lean.toJson (← st.stats.peakKb.get)),
         ("oom_kills", Lean.toJson (← st.stats.oomKills.get)),
         ("failures", Lean.toJson (← st.stats.failures.get).size),
         ("leagues", Json.mkObj ((counters.filter (·.1 == name)).toList.map fun (_, l, c) => (l, c.json)))]))
    | e, _ =>
      subs := subs.push (Json.mkObj (base ++ [("error", Json.str (e.getD "no handshake")),
        ("capabilities", Json.arr #[]), ("games", Json.arr #[])]))
  for r in ruleSets do
    subs := subs.push (r.fields ((counters.filter (·.1 == r.name)).toList.map fun (_, l, c) => (l, c.json)))
  subs := subs ++ ruleErrors
  let cfg := Json.mkObj (s.json ++ [("positions", Lean.toJson o.cfg.positions),
    ("timeout_ms", Lean.toJson o.cfg.limits.requestMs), ("hello_timeout_ms", Lean.toJson o.cfg.limits.helloMs),
    ("sandbox", sandboxJson o)])
  let out := Json.mkObj [("kind", Json.str "tournament-shard"), ("shard", Lean.toJson shard),
    ("shards", Lean.toJson shards), ("protocol", Lean.toJson version), ("lean", Json.str Lean.versionString),
    ("date", Json.str (← utcNow)), ("commit", Json.str (← commitOf o)), ("config", cfg),
    ("submissions", Json.arr subs), ("jobs", Json.arr (outs.map (·.json)))]
  if o.shard.isSome then
    let some f := o.json | throw (IO.userError "tournament --shard needs --json FILE")
    IO.FS.writeFile f (out.compress ++ "\n")
    IO.eprintln s!"== wrote shard {shard} of {shards} to {f}"
    return 0
  mergeAndWrite o #[out]

/-- `rules FILE ...`: parse rule files and print their complexity. -/
def rulesCmd (o : Options) : IO UInt32 := do
  if o.files.isEmpty then throw (IO.userError "rules needs rule files")
  let mut ok := true
  IO.println "| Rule set | Rules | Nodes | Bits | Play | Bidding | gzip bytes |\n| --- | --- | --- | --- | --- | --- | --- |"
  for f in o.files do
    try
      let (rs, _) ← loadRuleFile f
      let code ← codeSize "." #[f] true
      if o.canonical then IO.eprintln s!"{f}:\n{rs.render}"
      let inLeague (l : String) (there : Bool) : String := if there then toString (rs.leagueBits l) else "–"
      IO.println s!"| {f} | {rs.ruleCount} | {rs.nodes} | {rs.bits} | {inLeague "play" rs.play.isSome} | {inLeague "bidding" rs.game.isSome} | {code.gzipBytes} |"
    catch e =>
      IO.eprintln (toString e)
      ok := false
  return if ok then 0 else 1

def mergeCmd (o : Options) : IO UInt32 := do
  let some dir := o.shards | throw (IO.userError "merge needs --shards DIR")
  let mut shards := #[]
  for e in ← System.FilePath.readDir dir do
    if e.fileName.endsWith ".json" then
      shards := shards.push (← IO.ofExcept (Json.parse (← IO.FS.readFile e.path)))
  mergeAndWrite o shards

def planCmd (o : Options) : IO UInt32 := do
  let entries ← match parseRegistry (← IO.FS.readFile o.registry) with
    | .ok es => pure es
    | .error e => throw (IO.userError s!"{o.registry}: {e}")
  let chosen := if o.only.isEmpty then entries else entries.filter (o.only.contains ·.name)
  let (n, ruleSets) := if !o.paths.isEmpty || !o.rulesFiles.isEmpty then
      (o.paths.size + o.rulesFiles.size, o.rulesFiles.size)
    else (chosen.size, (chosen.filter (·.rules.isSome)).size)
  let previous ← match o.previous with
    | some f =>
      if ← System.FilePath.pathExists f then
        match Json.parse (← IO.FS.readFile f) with
        | .ok j => pure (if get j ["kind"] == Json.str "tournament" then j else .null)
        | .error e => IO.eprintln s!"ignoring {f}: {e}"; pure .null
      else pure .null
    | none => pure .null
  let opts := { o.planOpts with parallel := o.cfg.parallel }
  let p := Tournament.plan opts o.cfg.leagues o.cfg.games n previous ruleSets
  if let some f := o.json then IO.FS.writeFile f (p.compress ++ "\n")
  IO.println p.pretty
  return 0

def conformanceCmd (o : Options) : IO UInt32 := do
  let ts ← targets o
  let some t := ts[0]? | throw (IO.userError "conformance needs --path DIR or --only NAME")
  if ts.size > 1 then throw (IO.userError "conformance runs one submission at a time")
  if let some e := t.error then throw (IO.userError e)
  if let some f := t.rules then
    -- a rule set conforms if it parses: the referee interprets it
    let r ← loadRules t f
    IO.println s!"PASS {r.name}: a rule set of {r.rules.ruleCount} rules, {r.rules.bits} bits, capabilities {r.hello.capabilities.toList}"
    return 0
  let m ← t.manifest o
  let (cmd, _) ← prepare o m t
  let ok ← conformance cmd o.cfg.limits (some m) o.transcript
  return if ok then 0 else 1

/-! ## Cross-play -/

/-- The cross-play ratings as Markdown tables: the win model, then the points model. -/
def crossplayMarkdown (res : Json) : String := Id.run do
  let cell (r : Json) : String :=
    if r == .null then "–" else s!"{fmt (get r ["rating"])} [{fmt (get r ["ci_low"])}, {fmt (get r ["ci_high"])}]"
  let rowsOf (m : Json) : Array Json :=
    let rows := match get m ["ratings"] with | .arr xs => xs | _ => #[]
    rows.qsort fun a b =>
      Tournament.floatOf (get a ["overall", "rating"]) > Tournament.floatOf (get b ["overall", "rating"])
  let failed (m : Json) : Option String := match get m ["error"] with
    | .str e => some s!"\n\n{e}."
    | _ => none
  let boot := fmt (get res ["config", "boot"])
  let part (title : String) (rs : Json) : String :=
    let win := get rs ["win"]
    let points := get rs ["points"]
    let fixed := if get win ["house_self_fixed"] == .bool true then
      " The house agent's self-partner bonus is fixed at 0 (fewer than three participants)." else ""
    let winPart := (failed win).getD <|
      s!"\n\nWin/loss (logit of the declarer's winning chance), {fmt (get win ["informative_deals"])} " ++
      s!"informative deals, {fmt (get win ["replicates"])} of {boot} bootstrap replicates.{fixed} " ++
      "Pair rating: the tournament's rating (points per seat-game) from the pair games among these.\n\n" ++
      table ["Participant", "Overall", "Declarer", "Defender", "Self-partner bonus", "Pair rating", "Games"]
        ((rowsOf win).map fun r => [fmt (get r ["name"]), cell (get r ["overall"]), cell (get r ["declarer"]),
          cell (get r ["defender"]), cell (get r ["self_partner"]), cell (get r ["pair"]), fmt (get r ["games"])])
    let pointsPart := (failed points).getD <|
      s!"\n\nSeeger-Fabian margin (declarer minus a defender) per game, residual s.d. " ++
      s!"{fmt (get points ["residual_sd"])}, {fmt (get points ["replicates"])} of {boot} bootstrap replicates.\n\n" ++
      table ["Participant", "Overall", "Declarer", "Defender", "Games"]
        ((rowsOf points).map fun r => [fmt (get r ["name"]), cell (get r ["overall"]), cell (get r ["declarer"]),
          cell (get r ["defender"]), fmt (get r ["games"])])
    s!"\n\n### {title}\n\n{fmt (get rs ["deals"])} deals, {fmt (get rs ["games"])} games." ++ winPart ++ pointsPart
  let mut out := s!"## Cross-play: play league\n\n{fmt (get res ["config", "deals"])} deals per game type, " ++
    "each with every assignment of the participants to the seats. Ratings are better than the house agent " ++
    "(see `Skat/League/CrossPlay.lean`), with 95% bootstrap intervals over deals; 0.1 on the logit scale " ++
    "is about 2 percentage points of winning chance at 75%."
  let names (j : Json) : String := match j with
    | .arr xs => ", ".intercalate (xs.map fmt).toList
    | _ => ""
  match get res ["strata"] with
  | .obj kvs =>
    for (st, x) in kvs.toList do
      let left := names (get x ["left_out"])
      out := out ++ s!"\n\n- {st}: {names (get x ["participants"])}" ++
        (if left.isEmpty then "" else s!"; left out (support only part of the pattern): {left}")
  | _ => pure ()
  let subs := match get res ["submissions"] with | .arr xs => xs | _ => #[]
  if !subs.isEmpty then
    out := out ++ "\n\n### Submissions\n\nInvalid or missing answers and delegated decisions were played by " ++
      "the house agent.\n\n" ++
      table ["Submission", "Invalid", "Delegated", "Failures", "OOM kills", "Median ms", "p95 ms", "Error"]
        (subs.map fun x => [fmt (get x ["name"]), fmt (get x ["invalid"]), fmt (get x ["delegated"]),
          fmt (get x ["failures"]), fmt (get x ["oom_kills"]), fmt (get x ["time_play", "median_ms"]),
          fmt (get x ["time_play", "p95_ms"]), fmt (get x ["error"])])
  out := out ++ part "All game types" (get res ["ratings"])
  match get res ["by_game"] with
  | .obj kvs => for (st, rs) in kvs.toList do out := out ++ part st rs
  | _ => pure ()
  return out ++ "\n"

def crossplayCmd (o : Options) : IO UInt32 := do
  let unknown := CrossPlay.unknownGames o.cfg.games
  if !unknown.isEmpty then throw (IO.userError s!"crossplay: unknown game patterns {unknown.toList}")
  let s : CrossPlay.Settings := { games := o.cfg.games, deals := if o.dealsSet then o.cfg.deals else 20
                                  seed := o.cfg.seed, boot := o.boot, records := o.gameRecords }
  -- the submissions that take part, the answers before the games (the handshake), and the others
  let mut entrants : Array (Tournament.Entrant × Nat) := #[]
  let mut absent : Array Json := #[]
  for t in ← targets o do
    let missing (e : String) : Json := Json.mkObj [("name", Json.str t.name), ("error", Json.str e)]
    if let some e := t.error then
      IO.eprintln s!"== {t.name}: {e}"
      absent := absent.push (missing e)
      continue
    try
      if let some f := t.rules then
        let r ← loadRules t f
        if !capableOf r.hello "play" then
          IO.eprintln "  no play capability: left out"
          absent := absent.push (Json.mkObj [("name", Json.str r.name), ("error", Json.str "no play capability")])
          continue
        entrants := entrants.push (← r.entrant o, 0)
        continue
      let st ← startTarget o t
      let _ ← st.client.close
      let name := Tournament.strOf (get (Json.mkObj st.base) ["name"])
      let missing (e : String) : Json := Json.mkObj [("name", Json.str name), ("error", Json.str e)]
      match st.hello with
      | .error e =>
        IO.eprintln s!"  handshake failed: {e}"
        absent := absent.push (missing s!"handshake failed: {e}")
      | .ok hello =>
        if !capableOf hello "play" then
          IO.eprintln "  no play capability: left out"
          absent := absent.push (missing "no play capability")
          continue
        entrants := entrants.push ({ name, hello, sub := ← Submission.new st.cmd o.cfg.limits st.stats
                                     tallies := #[("play", ← Tally.new)] }, (← st.stats.times.get).size)
    catch e =>
      IO.eprintln s!"== {t.name}: {e}"
      absent := absent.push (missing (toString e))
  let closeAll : IO Unit := do for (e, _) in entrants do e.sub.closeAll
  try checkNames (entrants.map (·.1.name)) catch e => closeAll; throw e
  let ps := Tournament.participants "play" (entrants.map fun (e, _) => (e.name, e.hello))
  let names := ps.map (·.name)
  let plans := CrossPlay.strata s.games ps
  if plans.isEmpty then
    IO.eprintln "crossplay: no game type has two participants (the house agent and a submission that supports all of its pattern)"
    closeAll
    return 1
  for p in plans do
    if !p.leftOut.isEmpty then
      IO.eprintln s!"  {p.name}: left out, they support only part of the pattern: {", ".intercalate (p.leftOut.map (names[·]!)).toList}"
  let planned := CrossPlay.plannedGames plans s.deals
  IO.eprintln s!"== crossplay: {planned} games ({plans.size} game types, {s.deals} deals each)"
  if planned > o.maxGames then
    IO.eprintln s!"crossplay: {planned} games are more than --max-games {o.maxGames}; raise it to play them"
    closeAll
    return 1
  let (plans, games) ← try
      CrossPlay.run s ps (CrossPlay.entrantFactory ps (entrants.map (·.1))) o.cfg.parallel
    finally closeAll
  -- what the harness counted: answers the house agent gave instead, failures, memory
  let mut subs : Array Json := #[]
  for (e, before) in entrants do
    let c ← Tournament.countersOf e "play" before
    if c.invalid > 0 || c.delegated > 0 then
      IO.eprintln s!"crossplay: {e.name}: {c.invalid} invalid or missing answers, {c.delegated} delegated, played by the house agent"
    subs := subs.push (Json.mkObj [("name", Json.str e.name), ("invalid", Lean.toJson c.invalid),
      ("invalid_examples", Json.arr c.invalidExamples), ("delegated", Lean.toJson c.delegated),
      ("time_play", c.play.timing), ("failures", Lean.toJson (← e.sub.stats.failures.get).size),
      ("oom_kills", Lean.toJson (← e.sub.stats.oomKills.get)),
      ("peak_memory_kb", Lean.toJson (← e.sub.stats.peakKb.get))])
  let res := CrossPlay.report s names plans games (subs ++ absent)
  if let some f := o.json then IO.FS.writeFile f (res.compress ++ "\n")
  let md := crossplayMarkdown res
  if let some f := o.markdown then IO.FS.writeFile f md
  IO.println md
  for m in ["win", "points"] do
    if let .str e := get res ["ratings", m, "error"] then IO.eprintln s!"crossplay: {m} model: {e}"
  return 0

/-! ## Distillation -/

/-- The results of `distill` as Markdown: per engine and league the bits at each level, the
agreement of every section at the primary level and the differences to the house agent. -/
def distillMarkdown (res : Json) : String := Id.run do
  let primary := Distill.levelKey Distill.levels[0]!
  let mut rows : Array (List String) := #[]
  for e in Tournament.arrOf (get res ["engines"]) do
    let name := fmt (get e ["name"])
    if get e ["error"] != .null then
      rows := rows.push [name, "–", s!"error: {fmt (get e ["error"])}", "", "", "", ""]
      continue
    let leagues := match get e ["leagues"] with | .obj kvs => kvs.toList | _ => []
    for (l, lg) in leagues do
      let bits := Distill.levels.toList.map fun q =>
        let x := get lg ["levels", Distill.levelKey q]
        (if get x ["reached"] == .bool true then "" else "> ") ++ fmt (get x ["bits"])
      let secs := match get lg ["sections"] with | .obj kvs => kvs.toList | _ => []
      let agree := ", ".intercalate (secs.map fun (k, sec) =>
        let pt := get sec ["levels", primary]
        let ci := match get pt ["test_ci"] with
          | .arr #[lo, hi] => s!" [{fmt lo}, {fmt hi}]"
          | _ => ""
        s!"{k} {fmt (get pt ["test"])}{ci} ({fmt (get pt ["rules"])} rules)")
      let d (j : Json) : String := if j == .null then "–" else s!"{fmt (get j ["mean"])} ± {fmt (get j ["stderr"])}"
      rows := rows.push ([name, l] ++ bits ++ [agree, d (get lg ["engine", "diff"]), d (get lg ["levels", primary, "diff"])])
  let header := ["Engine", "League"] ++ Distill.levels.toList.map (fun q => s!"Bits at {Distill.levelKey q}%") ++
    [s!"Agreement at {primary}% (test deals, 95% interval)", "Engine Δ/game", "Distilled Δ/game"]
  -- the step summary of the distill job shows it: every cell as text
  return "## Behavioural complexity\n\n" ++ table header (rows.map (·.map Distill.mdEsc))

/-- `distill`: the behavioural complexity of the engines (`Skat.League.Distill`). -/
def distillCmd (o : Options) : IO UInt32 := do
  let leagues := o.cfg.leagues.filter (· != "open")
  for l in leagues do
    if !Tournament.matchLeagues.contains l then throw (IO.userError s!"unknown league {l}")
  let base : Distill.Settings := {}
  let deals := base.deals.map fun (l, n) =>
    (l, ((o.leagueDeals.find? (·.1 == l)).map (·.2)).getD (if o.dealsSet then o.cfg.deals else n))
  let s : Distill.Settings := { leagues, games := o.cfg.games, deals, seed := o.cfg.seed
                                parallel := o.cfg.parallel, maxPositions := o.maxPositions
                                fit := { maxLeaves := o.maxLeaves }, play := o.replay }
  let ts ← targets o
  let (started, ruleSets, ruleErrors) ← startAll o ts
  -- the handshake's process is not needed: every seat of every game is a fresh one
  for (_, st, _) in started do
    if let some st := st then let _ ← st.client.close
  let mut engines : Array (Distill.Engine × List (String × Json)) := #[]
  if o.house then engines := engines.push (← Distill.houseEngine, [])
  for (_, st, err) in started do
    let (some st, none) := (st, err) | continue
    let .ok hello := st.hello | continue
    let name := Tournament.strOf (get (Json.mkObj st.base) ["name"])
    let sub ← Submission.new st.cmd o.cfg.limits st.stats
    engines := engines.push ({ name, kind := "program", hello, stats := st.stats, closeAll := sub.closeAll
                               factory := fun tally b p seed => do
                                 seatAgent sub hello tally seed (← AI.houseAgent seed) b p }, [])
  for r in ruleSets do
    let exact := Json.mkObj ((leagues.filter (capableOf r.hello)).toList.map fun l => (l, Lean.toJson (r.rules.leagueBits l)))
    engines := engines.push ({ name := r.name, kind := "rules", hello := r.hello, stats := r.stats
                               factory := fun tally b p => rulesFactory r.name r.rules r.stats tally b p },
                             [("exact_bits", exact)])
  checkNames ((engines.map (·.1.name)).filter (· != Tournament.houseName))
  if let some d := o.skr then IO.FS.createDirAll d
  let skr (name league level text : String) : IO Unit := do
    if let some d := o.skr then
      IO.FS.writeFile (System.FilePath.mk d / s!"{Distill.fileStem name}-{league}-q{level}.skr") text
  let mut out : Array Json := #[]
  let started0 ← utcNow
  let commit ← commitOf o
  -- the results so far: written after every engine, so that a run cut short keeps the engines done
  let resultsOf (out : Array Json) : Json :=
    Json.mkObj [("kind", Json.str "distill"), ("protocol", Lean.toJson Protocol.version),
      ("lean", Json.str Lean.versionString), ("date", Json.str started0), ("commit", Json.str commit),
      ("config", (s.json.setObjVal! "sandbox" (sandboxJson o))), ("engines", Json.arr out)]
  let write (out : Array Json) : IO Unit := do
    if let some f := o.json then
      -- write, then rename: a run killed while writing leaves the last complete file
      IO.FS.writeFile s!"{f}.tmp" ((resultsOf out).pretty ++ "\n")
      IO.FS.rename s!"{f}.tmp" f
  for (e, extra) in engines do
    IO.eprintln s!"== distilling {e.name}"
    try
      let j ← Distill.distill e s skr
      out := out.push (Json.mkObj (match j with | .obj kvs => kvs.toList ++ extra | _ => extra))
    catch err =>
      IO.eprintln s!"  {e.name}: {err}"
      out := out.push (Json.mkObj [("name", Json.str e.name), ("kind", Json.str e.kind), ("error", Json.str (toString err))])
    finally e.closeAll
    write out
  for (t, _, err) in started do
    if let some e := err then
      out := out.push (Json.mkObj [("name", Json.str (t.registryName.getD t.name)), ("kind", Json.str "program"),
        ("error", Json.str e)])
  for r in ruleErrors do
    out := out.push (Json.mkObj [("name", get r ["name"]), ("kind", Json.str "rules"), ("error", get r ["error"])])
  let res := resultsOf out
  write out
  let md := distillMarkdown res ++ "\n"
  if let some f := o.markdown then IO.FS.writeFile f md
  IO.println md
  return 0

/-! ## The searched frontier -/

/-- The classic rule sets: the landmarks of `frontier` without `--rules`. -/
def classicRules : Array String :=
  #["rules/minimal.skr", "rules/trump-out.skr", "rules/classic.skr", "rules/club-player.skr"]

/-- `frontier`: the strongest rule sets within budgets of bits (`Skat.League.Frontier`). -/
def frontierCmd (o : Options) : IO UInt32 := do
  let leagues := o.cfg.leagues.filter (· != "open")
  for l in leagues do
    if !Tournament.matchLeagues.contains l then throw (IO.userError s!"unknown league {l}")
  let base : Frontier.Settings := {}
  let pick (given : Array (String × Nat)) (defaults : Array (String × Nat)) : Array (String × Nat) :=
    defaults.map fun (l, n) => (l, ((given.find? (·.1 == l)).map (·.2)).getD n)
  let deals := base.deals.map fun (l, n) =>
    (l, ((o.leagueDeals.find? (·.1 == l)).map (·.2)).getD (if o.dealsSet then o.cfg.deals else n))
  let budgets := base.budgets.map fun (l, bs) => (l, ((o.budgets.find? (·.1 == l)).map (·.2)).getD bs)
  let s : Frontier.Settings := { leagues, games := o.cfg.games, budgets, deals
                                 freshDeals := pick o.freshDeals base.freshDeals
                                 teacherDeals := pick o.teacherDeals base.teacherDeals
                                 seed := o.cfg.seed, parallel := o.cfg.parallel
                                 generations := o.generations.getD base.generations
                                 children := o.children.getD base.children
                                 significance := o.significance.getD base.significance
                                 maxPositions := o.maxPositions, fit := { maxLeaves := o.maxLeaves } }
  let files := if o.rulesFiles.isEmpty then classicRules else o.rulesFiles
  let landmarks ← files.mapM fun (f : String) => do
    let (rs, _) ← loadRuleFile f
    pure (rulesNameOf f, rs)
  checkNames (landmarks.map (·.1))
  let dir := o.out.getD "rules/frontier"
  IO.FS.createDirAll dir
  let jsonFile := o.json.getD (System.FilePath.mk dir / "frontier.json").toString
  let started ← utcNow
  let commit ← commitOf o
  let memo ← AI.HouseMemo.new
  let resultsOf (done : List (String × Json)) : Json :=
    Json.mkObj [("kind", Json.str "frontier"), ("protocol", Lean.toJson Protocol.version),
      ("lean", Json.str Lean.versionString), ("date", Json.str started), ("commit", Json.str commit),
      ("config", s.json.setObjVal! "landmarks" (Lean.toJson (landmarks.map (·.1)))),
      ("leagues", Json.mkObj done)]
  -- write, then rename: a run cut short leaves the last complete file
  let write (j : Json) : IO Unit := do
    IO.FS.writeFile s!"{jsonFile}.tmp" (j.pretty ++ "\n")
    IO.FS.rename s!"{jsonFile}.tmp" jsonFile
  let mut done : List (String × Json) := []
  for l in leagues do
    IO.eprintln s!"== the frontier of the {l} league"
    let j ← Frontier.searchLeague memo s l landmarks
      (write := fun f text => IO.FS.writeFile (System.FilePath.mk dir / f) text)
      (progress := fun j => write (resultsOf (done ++ [(l, j)])))
    done := done ++ [(l, j)]
    write (resultsOf done)
  IO.eprintln s!"house agent: {← memo.hits.get} cards remembered, {← memo.misses.get} searched"
  let md := Frontier.markdown (resultsOf done)
  if let some f := o.markdown then IO.FS.writeFile f md
  IO.println md
  return 0

/-! ## Playing in the browser -/

/--
Build and start an engine of `play`: `builtin:house`, `path:DIR` or a registry name.
Registry entries run in containers unless `--sandbox none`, directories as local
processes unless `--sandbox docker`, as for `run`. Its processes are added to
`aborts` before they start.
-/
def playEngine (o : Options) (aborts : Play.Aborts) (spec : String) : IO Play.Engine := do
  if spec == "builtin:house" then return .builtin "house agent" AI.houseAgent
  if spec.startsWith "builtin:" then throw (IO.userError s!"unknown built-in engine {spec}; there is builtin:house")
  let ts ← if spec.startsWith "path:" then
      targets { o with paths := #[(spec.drop 5).toString] }
    else if spec.startsWith "rules:" then
      targets { o with paths := #[], rulesFiles := #[(spec.drop 6).toString] }
    else targets { o with paths := #[], only := #[spec] }
  let some t := ts[0]? | throw (IO.userError s!"no engine {spec}")
  if let some e := t.error then throw (IO.userError s!"{spec}: {e}")
  if let some f := t.rules then
    let r ← loadRules t f
    return .builtin r.name (rulesFactory r.name r.rules r.stats (← Tally.new) true true)
  let o := { o with sandbox := some (o.sandbox.getD (if t.registryName.isSome then "docker" else "none")) }
  let m ← t.manifest o
  IO.eprintln s!"== {m.name} ({t.dir}, sandbox {o.sandbox.get!})"
  let (cmd, _) ← prepare o m t
  let stats ← Stats.new
  let c ← Client.new "main" cmd o.cfg.limits stats
  aborts.add c.abort
  let hello ← c.connect
  let _ ← c.close
  match hello with
  | .error e => throw (IO.userError s!"{m.name}: handshake failed: {e}")
  | .ok hello =>
    let sub ← Submission.new cmd o.cfg.limits stats
    aborts.add sub.abortAll
    return .submission m.name sub hello

/-- Open `url` in the browser of the desktop; a failure is only reported. -/
def openBrowser (url : String) : IO Unit := do
  let cmd := if System.Platform.isOSX then "open" else "xdg-open"
  try
    let child ← IO.Process.spawn { cmd, args := #[url], stdin := .null, stdout := .null, stderr := .null }
    let _ ← IO.asTask (prio := .dedicated) child.wait
  catch _ => IO.eprintln s!"could not start {cmd}: open the URL yourself"

/-- Start the engines and the session, and run it; every process is added to `aborts` first. -/
def playSession (o : Options) (specs : Array String) (aborts : Play.Aborts) : IO UInt32 := do
  let engines ← specs.mapM (playEngine o aborts)
  let seed ← if o.seedSet then pure o.cfg.seed else do
    let b ← IO.getRandomBytes 4
    pure (b.toList.foldl (fun acc x => 256 * acc + x.toNat) 0)
  let deals := if o.dealsSet then o.cfg.deals else 0
  let cfg := { o.playCfg with games := o.cfg.games, deals, seed }
  let session ← Play.create cfg engines
  aborts.add session.abort
  IO.println s!"Play against {" and ".intercalate (engines.map (·.name)).toList} at\n\n  {session.url}\n"
  IO.println "(only this URL with its token is accepted; press Ctrl-C to stop)"
  (← IO.getStdout).flush
  if !o.noOpen then openBrowser session.url
  let summary ← try session.run catch e =>
    aborts.abort
    throw e
  let names := Play.names engines
  IO.println <| s!"{summary.deals} deal(s); Seeger-Fabian points: " ++
    ", ".intercalate ((names.zip summary.points).toList.map fun (n, p) => s!"{n} {p}")
  if summary.invalid > 0 then
    IO.println s!"{summary.invalid} engine answer(s) were replaced by the house agent's"
  return 0

def playCmd (o : Options) : IO UInt32 := do
  let specs := o.engines ++ o.paths.map ("path:" ++ ·)
  if specs.size > 2 then throw (IO.userError "play: at most two engines")
  let specs := specs ++ (List.replicate (2 - specs.size) "builtin:house").toArray
  -- armed before the first engine starts: an interrupt during a handshake stops it too
  let aborts ← Play.Aborts.new
  let disarm ← aborts.stopOnSignals
  try playSession o specs aborts finally disarm

def main (args : List String) : IO UInt32 := do
  let (cmd, rest) := match args with
    | c :: r => (c, r)
    | [] => ("help", [])
  -- `rules FILE ... [options]`
  let files := if cmd == "rules" then (rest.takeWhile (!·.startsWith "-")).toArray else #[]
  let rest := rest.drop files.size
  let o ← match parseOptions rest { files } with
    | .ok o => pure o
    | .error e =>
      IO.eprintln e
      IO.eprintln usage
      return 2
  match cmd with
  | "run" => runCmd o
  | "conformance" => conformanceCmd o
  | "tournament" => tournamentCmd o
  | "merge" => mergeCmd o
  | "plan" => planCmd o
  | "crossplay" => crossplayCmd o
  | "play" => playCmd o
  | "rules" => rulesCmd o
  | "distill" => distillCmd o
  | "frontier" => frontierCmd o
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
        -- a rule set has no assets
        if t.rules.isSome then continue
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
          let dir ← entryDir (← IO.currentDir) o.cache e
          IO.println s!"{e.name}\t{dir}"
        else IO.println s!"{e.name}\t{url}@{rev}"
    return 0
  | _ =>
    IO.println usage
    return if cmd == "help" || cmd == "--help" then 0 else 2
