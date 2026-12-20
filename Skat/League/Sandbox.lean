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
there. The build may use the network by design (to fetch dependencies; only
the containers that play run without it) and is bounded by a time limit.

The harness's base images are pinned by digest and the elan binary the Lean
image installs is checked against its SHA-256; the digests of the images are
recorded with the results. An image is refused if it declares a `VOLUME`
(Docker would mount a writable anonymous volume there despite `--read-only`),
and a Dockerfile is refused if it tries to pick its own BuildKit frontend with
a `syntax` directive (the frontend is an image that runs during the build).
Every build passes a frontend pinned by digest (`BUILDKIT_SYNTAX`), which
BuildKit follows before any directive.
Containers are removed together with their anonymous volumes (`docker rm -f -v`).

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
  /-- Id of the built image (`sha256:...`); empty if unknown or not built. -/
  imageId : String := ""
  /-- The pinned base image of the harness's Dockerfile; `none` for the submission's own Dockerfile. -/
  base : Option String := none
deriving Inhabited

/-! ## Base images -/

/-- The elan release the Lean image installs. -/
def elanVersion : String := "v4.5.0"

/-- SHA-256 of the elan binary of `elanVersion`, per architecture (`uname -m`). -/
def elanSha256 : List (String × String) :=
  [("x86_64", "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4"),
   ("aarch64", "bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695")]

/--
Commands that install Lean's toolchain manager; `lake` installs the toolchain of
`lean-toolchain`. The elan binary of the pinned release is checked against its
SHA-256 before it runs.
-/
def leanSetup : String :=
  let cases := elanSha256.map fun (a, h) => s!"      {a}) sha={h} ;; \\\n"
  s!"RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git \\
    && rm -rf /var/lib/apt/lists/*
ENV ELAN_HOME=/opt/elan PATH=/opt/elan/bin:$PATH
RUN arch=\"$(uname -m)\" && case \"$arch\" in \\
{String.join cases}      *) echo \"no elan binary for $arch\"; exit 1 ;; \\
    esac \\
    && curl -sSfL https://github.com/leanprover/elan/releases/download/{elanVersion}/elan-$arch-unknown-linux-gnu.tar.gz \\
      -o /tmp/elan.tar.gz \\
    && echo \"$sha  /tmp/elan.tar.gz\" | sha256sum -c - \\
    && tar -xzf /tmp/elan.tar.gz -C /tmp \\
    && /tmp/elan-init -y --no-modify-path --default-toolchain none \\
    && rm /tmp/elan.tar.gz /tmp/elan-init && chmod -R a+rX /opt/elan
"

/--
The allow-list of base images: name, image (`name:tag@sha256:digest`, the digest
of the multi-platform index), extra Dockerfile lines.
-/
def baseImages : List (String × String × String) :=
  [("python", "python:3.12-slim@sha256:d348349087e79cfc52b4a3eda389c62ff9cee8f71f01cafb9e0f4e3e7eb70c14", ""),
   ("lean", "debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c",
     leanSetup),
   ("rust", "rust:1.83-slim@sha256:540c902e99c384163b688bbd8b5b8520e94e7731b27f7bd0eaa56ae1960627ab", ""),
   ("c", "gcc:14@sha256:88d9a01a358648badc61610626de8e576d67aaa619f013159442fdb304cac595", ""),
   ("cpp", "gcc:14@sha256:88d9a01a358648badc61610626de8e576d67aaa619f013159442fdb304cac595", ""),
   ("haskell", "haskell:9.6@sha256:adba20678db75a4ef90b943bc05520cb20d30837e81f7446e20817f9dcca09a7", ""),
   ("go", "golang:1.23@sha256:60deed95d3888cc5e4d9ff8a10c54e5edc008c6ae3fba6187be6fb592e19e8c0", ""),
   ("java", "eclipse-temurin:21-jdk@sha256:a23dfdaf46f0fed2a5332565fe504fc02cfe0149ca68f6a58722ab96020cf68d",
     "")]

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
A `RUN` line that checks the assets after the build: in place (not dropped by a
`.dockerignore`) and unchanged. Paths and hashes are plain characters
(`validAssetPath`), so they need no quoting.
-/
def assetCheck (assets : Array Asset) : String :=
  if assets.isEmpty then "" else
  let lines := " ".intercalate (assets.toList.map fun a => s!"'{a.sha256}  {a.path}'")
  let cmd := s!"printf '%s\\n' {lines} | sha256sum -c --strict -"
  s!"RUN [\"sh\", \"-c\", {(Lean.Json.str cmd).compress}]\n"

/--
The Dockerfile of a base image: the context goes to `/submission`, `build` runs
in the submission directory `/submission/REL`, then the assets are checked.
-/
def dockerfileFor (base : String) (build : Option String) (rel : String) (assets : Array Asset := #[]) :
    Except String String := do
  let some (_, image, setup) := baseImages.find? (·.1 == base) | throw s!"unknown image {base}"
  let dir := if rel.isEmpty then "/submission" else s!"/submission/{rel}"
  let buildLine := match build with
    | some b => s!"RUN [\"sh\", \"-c\", {(Lean.Json.str b).compress}]\n"
    | none => ""
  return s!"FROM {image}\n{setup}COPY . /submission\nWORKDIR {dir}\n{buildLine}" ++
    assetCheck assets ++ "RUN chmod -R a+rX /submission\n"

/--
The image of a submission: `skat-league/NAME-HASH`, with `NAME` lower case and
every character other than `a-z`, `0-9` and `-` replaced by `-`; the hash of the
exact name keeps different names apart.
-/
def imageTag (name : String) : String :=
  let h := (hash name).toNat % (16 ^ 8)
  let hex := String.ofList (Nat.toDigits 16 h)
  let safe := name.toLower.map fun c => if c.isLower || c.isDigit || c == '-' then c else '-'
  s!"skat-league/{safe}-{hex}"

/--
The BuildKit frontend of every build, pinned by digest. It is passed as the build
argument `BUILDKIT_SYNTAX`, which BuildKit's Dockerfile frontend follows before
it looks at a `syntax` directive in the Dockerfile.
-/
def dockerfileFrontend : String :=
  "docker/dockerfile:1@sha256:572cebbc2b15e6f84c077742952674889cb63cd5e9b80abdffcbe587b6f19183"

/--
White space as Go's `unicode.IsSpace` (which BuildKit uses) has it, together with
the byte order mark and the zero-width characters U+180E and U+200B–U+200D.
-/
def isBlank (c : Char) : Bool :=
  c.isWhitespace || c == '\x0B' || c == '\x0C' || c == '\u0085' || c == '\u00A0' ||
  c == '\u1680' || c == '\u180E' || ('\u2000' ≤ c && c ≤ '\u200D') || c == '\u2028' ||
  c == '\u2029' || c == '\u202F' || c == '\u205F' || c == '\u3000' || c == '\uFEFF'

/--
Does a Dockerfile try to choose its BuildKit frontend? BuildKit
(`parser.DetectSyntax`) drops a byte order mark and a `#!` line, then accepts a
`syntax` directive as a `#` comment, as a `//` comment, or as the key of a JSON
object that is the whole file. The check is deliberately blunt: refused is every
`#` or `//` comment line before the first instruction that contains `syntax` in
any case, and a file whose first line that is neither blank nor a comment starts
with `{`. White space is `isBlank`. The build passes `dockerfileFrontend` anyway,
so a directive that got through would not be followed.
-/
def hasSyntaxDirective (dockerfile : String) : Bool :=
  let rec go : List String → Bool
    | [] => false
    | line :: rest =>
      let l := (line.dropWhile isBlank).toString
      if l.isEmpty then go rest
      else if l.startsWith "#" || l.startsWith "//" then
        (l.toLower.splitOn "syntax").length > 1 || go rest
      else l.startsWith "{"
  go (dockerfile.splitOn "\n")

/-! ## Running -/

/-- Label of every container the harness starts (`docker rm -f -v $(docker ps -aq --filter label=skat-league)`). -/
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
Run a program, killing it with `SIGKILL` after `timeoutS` seconds; `stdin` is
written to its standard input. Only the process itself is signalled, not its
process group or its children.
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
Check a freshly built image: it must not declare a `VOLUME` (an anonymous volume
would be a writable place despite `--read-only`, and outlive the container).
Returns the id of the image.
-/
def checkImage (cfg : SandboxConfig) (tag : String) : IO String := do
  let some vols ← runtimeOutput cfg #["image", "inspect", "--format", "{{json .Config.Volumes}}", tag]
    | throw (IO.userError s!"cannot inspect the image {tag}")
  let vols := vols.trimAscii.toString
  if vols != "null" then
    let _ ← runtimeOutput cfg #["image", "rm", "-f", tag]
    throw (IO.userError s!"the image declares volumes {vols}: VOLUME is not allowed")
  let some id ← runtimeOutput cfg #["image", "inspect", "--format", "{{.Id}}", tag]
    | throw (IO.userError s!"cannot inspect the image {tag}")
  return id.trimAscii.toString

/--
Build the image of a submission in `dir` and return how to run it. `isLocal`
allows a context or Dockerfile outside the directory (for the examples of this
repository); `build := false` only works out the image name. The image is
named after `name` (the registry's name of the submission).
-/
def buildContainer (cfg : SandboxConfig) (m : Manifest) (dir : System.FilePath) (isLocal : Bool)
    (build : Bool := true) (name : String := m.name) : IO Container := do
  for p in [m.context] ++ m.dockerfile.toList do
    if !isLocal && !(← staysInside dir p) then
      throw (IO.userError s!"{p} leaves the submission directory")
  let context := dir / m.context
  let tag := imageTag name
  let buildArgs := #["build", "-t", tag, "--build-arg", s!"BUILDKIT_SYNTAX={dockerfileFrontend}"]
  match m.dockerfile with
  | some f =>
    if hasSyntaxDirective (← IO.FS.readFile (dir / f)) then
      throw (IO.userError s!"{f}: a `syntax` directive (a BuildKit frontend of its own) is not allowed")
    if !build then return { config := cfg, image := tag, workdir := none }
    runTimed cfg.runtime (buildArgs ++ #["-f", (dir / f).toString, context.toString]) none
      cfg.buildTimeoutS
    return { config := cfg, image := tag, workdir := none, imageId := ← checkImage cfg tag }
  | none =>
    let base ← IO.ofExcept (baseImageOf m)
    let some rel ← relativeTo context dir
      | throw (IO.userError s!"the submission directory is not inside its context {m.context}")
    let file ← IO.ofExcept (dockerfileFor base m.build rel m.assets)
    let workdir := if rel.isEmpty then "/submission" else s!"/submission/{rel}"
    let baseImage := (baseImages.find? (·.1 == base)).map (·.2.1)
    let ct : Container := { config := cfg, image := tag, workdir := some workdir, base := baseImage }
    if !build then return ct
    runTimed cfg.runtime (buildArgs ++ #["-f", "-", context.toString]) none cfg.buildTimeoutS
      (stdin := file)
    return { ct with imageId := ← checkImage cfg tag }

end Skat.League
