import Lean.Data.Json
import Skat.League.Manifest

/-!
# Containers for untrusted submissions

With `--sandbox docker` every submission is built into a container image and
every process of it runs in a container of its own:

* no network (`--network none`);
* fixed CPU, memory (without swap) and process limits;
* a read-only root filesystem, with a private `tmpfs` at `/tmp` as the only
  writable place: every seat of every game is a container of its own, so seat
  processes share no files;
* all capabilities dropped, `no-new-privileges`, Docker's default seccomp
  profile, and a non-root user.

The harness talks to `docker run -i` over stdin and stdout exactly as to a
local process, so the protocol does not change. A process is stopped with
`docker kill` (which reaches everything in the container, unlike signals to a
process group), its container is inspected for an out-of-memory kill and then
removed.

The image is built from the submission's own `Dockerfile` (`dockerfile` in
`skat-submission.toml`) or from a Dockerfile the harness writes for a base
image of its allow-list (`image`, or guessed from `language`): it copies the
build context (`context`, by default the submission directory) to
`/submission`, runs `build` in the submission directory and starts `run`
there. The build may use the network (to fetch dependencies) and is bounded by
a time limit.

Any Docker-compatible command line works as `runtime` (e.g. `podman`); the tests
use a mock.
-/

namespace Skat.League

structure SandboxConfig where
  /-- Program with Docker's command line (`docker`, `podman`, a mock). -/
  runtime : String := "docker"
  /-- CPUs per container (`--cpus`). -/
  cpus : String := "1"
  /-- Memory per container in MiB, swap included (`--memory`, `--memory-swap`). -/
  memoryMb : Nat := 2048
  /-- Processes and threads per container (`--pids-limit`). -/
  pids : Nat := 256
  /-- Size of the private `/tmp` in MiB. -/
  tmpfsMb : Nat := 256
  /-- Time limit of a build in seconds. -/
  buildTimeoutS : Nat := 1800
  /-- User and group the programs run as. -/
  user : String := "65534:65534"
deriving Inhabited, Repr

/-- How a process is run: a local process, or a container of `image`. -/
structure Container where
  config : SandboxConfig
  image : String
  /-- Working directory in the container; `none` keeps the image's `WORKDIR`. -/
  workdir : Option String
deriving Inhabited

/-! ## Base images -/

/-- Commands that install Lean's toolchain manager; `lake` installs the toolchain of `lean-toolchain`. -/
def leanSetup : String :=
  "RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git \\
    && rm -rf /var/lib/apt/lists/*
ENV ELAN_HOME=/opt/elan PATH=/opt/elan/bin:$PATH
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \\
    | sh -s -- -y --no-modify-path --default-toolchain none && chmod -R a+rX /opt/elan
"

/-- The allow-list of base images: name, image, extra Dockerfile lines. -/
def baseImages : List (String × String × String) :=
  [("python", "python:3.12-slim", ""),
   ("lean", "debian:bookworm-slim", leanSetup),
   ("rust", "rust:1.83-slim", ""),
   ("c", "gcc:14", ""),
   ("cpp", "gcc:14", ""),
   ("haskell", "haskell:9.6", ""),
   ("go", "golang:1.23", ""),
   ("java", "eclipse-temurin:21-jdk", "")]

/-- The base image a manifest asks for: `image`, else a guess from `language`. -/
def baseImageOf (m : Manifest) : Except String String := do
  if let some i := m.image then
    if baseImages.any (·.1 == i) then return i
    throw s!"unknown image {i.quote} (one of {", ".intercalate (baseImages.map (·.1))}, or a dockerfile)"
  -- the first word of the language, without a version: "Python 3" and "python3" are python
  let word := ((m.language.toLower.splitOn " ").headD "").toList.reverse.dropWhile Char.isDigit
  let guess := [("python", "python"), ("lean", "lean"), ("rust", "rust"), ("c++", "cpp"),
    ("cpp", "cpp"), ("c", "c"), ("haskell", "haskell"), ("go", "go"), ("golang", "go"), ("java", "java")]
  match guess.lookup (String.ofList word.reverse) with
  | some i => return i
  | none => throw s!"no base image for language {m.language.quote}: give image or dockerfile"

/--
The Dockerfile of a base image: the context goes to `/submission`, `build` runs
in the submission directory `/submission/REL`.
-/
def dockerfileFor (base : String) (build : Option String) (rel : String) : Except String String := do
  let some (_, image, setup) := baseImages.find? (·.1 == base) | throw s!"unknown image {base}"
  let dir := if rel.isEmpty then "/submission" else s!"/submission/{rel}"
  let buildLine := match build with
    | some b => s!"RUN [\"sh\", \"-c\", {(Lean.Json.str b).compress}]\n"
    | none => ""
  return s!"FROM {image}\n{setup}COPY . /submission\nWORKDIR {dir}\n{buildLine}" ++
    "RUN chmod -R a+rX /submission\n"

/-- Docker image names are lower case: `skat-league/NAME-HASH`. -/
def imageTag (name : String) : String :=
  let h := (hash name).toNat % (16 ^ 8)
  let hex := String.ofList (Nat.toDigits 16 h)
  s!"skat-league/{name.toLower}-{hex}"

/-! ## Running -/

/-- Label of every container the harness starts (`docker rm -f $(docker ps -aq --filter label=skat-league)`). -/
def containerLabel : String := "skat-league"

/--
The arguments of `docker run` for one process: `name` names the container,
`cidfile` receives its id, `marker` is put into the environment.
-/
def runArgs (c : Container) (name cidfile marker run : String) : Array String :=
  let cfg := c.config
  -- `--pull never`: an image that was not built here must not come from a registry
  #["run", "-i", "--pull", "never", "--name", name, "--label", containerLabel, "--cidfile", cidfile,
    "--network", "none",
    "--cpus", cfg.cpus,
    "--memory", s!"{cfg.memoryMb}m", "--memory-swap", s!"{cfg.memoryMb}m",
    "--pids-limit", toString cfg.pids,
    "--read-only", "--tmpfs", s!"/tmp:rw,nosuid,nodev,size={cfg.tmpfsMb}m",
    "--cap-drop", "ALL", "--security-opt", "no-new-privileges",
    "--ipc", "private", "--user", cfg.user,
    "-e", "HOME=/tmp", "-e", "TMPDIR=/tmp", "-e", s!"SKAT_LEAGUE_PROCESS={marker}"] ++
  (match c.workdir with
   | some w => #["--workdir", w]
   | none => #[]) ++
  #["--entrypoint", "sh", c.image, "-c", run]

/-- Run the runtime, returning stdout; errors are ignored (`none`). -/
def runtimeOutput (cfg : SandboxConfig) (args : Array String) : IO (Option String) := do
  try
    let out ← IO.Process.output { cmd := cfg.runtime, args, stdin := .null }
    return if out.exitCode == 0 then some out.stdout else none
  catch _ => return none

/--
Peak memory (kB) of a running container, from its cgroup (`memory.peak` of
cgroup v2 with the systemd or cgroupfs driver, or `memory.max_usage_in_bytes`
of cgroup v1); 0 if unknown.
-/
def containerPeakKb (cidfile : System.FilePath) : IO Nat := do
  let id ← try (·.trimAscii.toString) <$> IO.FS.readFile cidfile catch _ => pure ""
  if id.isEmpty then return 0
  for f in [s!"/sys/fs/cgroup/system.slice/docker-{id}.scope/memory.peak",
            s!"/sys/fs/cgroup/docker/{id}/memory.peak",
            s!"/sys/fs/cgroup/memory/docker/{id}/memory.max_usage_in_bytes"] do
    if let some n ← (try (·.trimAscii.toString.toNat?) <$> IO.FS.readFile f catch _ => pure none) then
      return n / 1024
  return 0

/-! ## Building -/

/--
Run a program, killing it (and its process group) after `timeoutS` seconds;
`stdin` is written to its standard input.
-/
def runTimed (cmd : String) (args : Array String) (dir : Option System.FilePath) (timeoutS : Nat)
    (stdin : String := "") (quiet : Bool := false) : IO Unit := do
  let out : IO.Process.Stdio := if quiet then .null else .inherit
  let child ← IO.Process.spawn
    { cmd, args, cwd := dir, setsid := true, stdin := .piped, stdout := out, stderr := out }
  let (h, child) ← child.takeStdin
  h.putStr stdin
  h.flush
  -- the last use of `h` closes it: the program sees the end of its input
  let waiter ← IO.asTask (prio := .dedicated) child.wait
  let deadline := (← IO.monoMsNow) + 1000 * timeoutS
  repeat
    if ← IO.hasFinished waiter then break
    if (← IO.monoMsNow) ≥ deadline then
      try child.kill (force := true) catch _ => pure ()
      let _ ← IO.wait waiter
      throw (IO.userError s!"`{cmd} {" ".intercalate args.toList}` took longer than {timeoutS} s")
    IO.sleep 50
  match ← IO.wait waiter with
  | .ok 0 => pure ()
  | .ok code => throw (IO.userError s!"`{cmd} {" ".intercalate args.toList}` failed with exit code {code}")
  | .error e => throw e

/-- The relative path from `base` to `dir` (both existing), if `dir` lies inside `base`. -/
def relativeTo (base dir : System.FilePath) : IO (Option String) := do
  let b := (← IO.FS.realPath base).toString
  let d := (← IO.FS.realPath dir).toString
  if d == b then return some ""
  let b' := if b.endsWith "/" then b else b ++ "/"
  return (d.dropPrefix? b').map (·.toString)

/--
Build the image of a submission in `dir` and return how to run it. `isLocal`
allows a context or Dockerfile outside the directory (for the examples of this
repository); `build := false` only works out the image name.
-/
def buildContainer (cfg : SandboxConfig) (m : Manifest) (dir : System.FilePath) (isLocal : Bool)
    (build : Bool := true) : IO Container := do
  for p in [m.context] ++ m.dockerfile.toList do
    if !isLocal && !(← staysInside dir p) then
      throw (IO.userError s!"{p} leaves the submission directory")
  let context := dir / m.context
  let tag := imageTag m.name
  match m.dockerfile with
  | some f =>
    if build then
      runTimed cfg.runtime #["build", "-t", tag, "-f", (dir / f).toString, context.toString] none
        cfg.buildTimeoutS
    return { config := cfg, image := tag, workdir := none }
  | none =>
    let base ← IO.ofExcept (baseImageOf m)
    let some rel ← relativeTo context dir
      | throw (IO.userError s!"the submission directory is not inside its context {m.context}")
    let file ← IO.ofExcept (dockerfileFor base m.build rel)
    if build then
      runTimed cfg.runtime #["build", "-t", tag, "-f", "-", context.toString] none cfg.buildTimeoutS
        (stdin := file)
    let workdir := if rel.isEmpty then "/submission" else s!"/submission/{rel}"
    return { config := cfg, image := tag, workdir := some workdir }

end Skat.League
