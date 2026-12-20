import Lean.Data.Json
import Skat.League.Manifest

/-!
# Assets: pinned files of GitHub releases

A submission may declare `assets` in its `skat-submission.toml`: files such as
trained network weights that do not belong in its repository. Each one is a
GitHub release download pinned by its SHA-256 (see `Asset` and `parseAssets`,
which check the manifest strictly). Before the build, outside the
submission's control, the harness

* downloads every asset with `curl` (`fetchUrl`): HTTPS only, every redirect
  followed by hand and only to `github.com` or GitHub's release storage
  (`allowedHosts`), with connect and transfer timeouts and the size cap;
* checks its size and SHA-256 and keeps it in a cache by its hash
  (`CACHE/assets/SHA256`), so an asset is downloaded once for all runs and
  submissions;
* copies it to its `path` in the submission directory (read-only), refusing a
  path that is in the repository (tracked by Git), already exists with other
  content or leads through a symbolic link.

The build context is the submission directory or a directory around it, so
the files end up in the image; the harness's image checks after `build` that
they are unchanged (`Sandbox.dockerfileFor`). Directories of this repository
may name a file of this repository instead of a URL (`Asset.isLocalSource`).
-/

namespace Skat.League

open Lean (Json)

structure AssetConfig where
  /-- Program with curl's command line (the tests use a wrapper). -/
  curl : String := "curl"
  /-- Directory of the downloaded files, by hash. -/
  cache : System.FilePath := ".league/assets"
  limits : AssetLimits := {}
  /-- Time limit to connect, per request, in seconds. -/
  connectTimeoutS : Nat := 30
  /-- Time limit of a request, in seconds. -/
  maxTimeS : Nat := 900
deriving Inhabited

/--
The hosts a download may reach: `github.com` and the storage GitHub redirects
release downloads to (`release-assets.githubusercontent.com`, before 2025
`objects.githubusercontent.com`).
-/
def allowedHosts : List String :=
  ["github.com", "release-assets.githubusercontent.com", "objects.githubusercontent.com"]

/-- Redirects followed per download. -/
def maxRedirects : Nat := 5

/--
The host of an `https://` URL: up to the first `/`, `?` or `#`; `none` for any
other scheme and for a host with user information (`@`) or a port (`:`).
-/
def httpsHost (url : String) : Option String := do
  let rest ← (url.dropPrefix? "https://").map (·.toString)
  let host := String.ofList (rest.toList.takeWhile fun c => c != '/' && c != '?' && c != '#')
  if host.isEmpty || host.any (fun c => c == '@' || c == ':' || c == '\\') then none
  else some host.toLower

/-- May a download go to `url`: HTTPS to one of `allowedHosts`? -/
def allowedUrl (url : String) : Bool :=
  match httpsHost url with
  | some h => allowedHosts.contains h
  | none => false

/-- SHA-256 of a file (`sha256sum`), lower-case hex. -/
def sha256File (f : System.FilePath) : IO String := do
  let out ← IO.Process.output { cmd := "sha256sum", args := #["-b", "--", f.toString], stdin := .null }
  if out.exitCode != 0 then throw (IO.userError s!"sha256sum {f}: {out.stderr.trimAscii}")
  return ((out.stdout.splitOn " ").headD "").toLower

private def fileSize (f : System.FilePath) : IO Nat := return (← f.metadata).byteSize.toNat

/--
Download `url` to `dest` with at most `maxBytes` bytes. Redirects are not left
to curl: every hop is checked against `allowedHosts` before it is requested.
`-q` keeps curl from reading a `.curlrc`; `--proto =https` refuses any other
protocol. A cap of 0 fails without a request: curl reads `--max-filesize 0`
as no limit at all.
-/
def fetchUrl (cfg : AssetConfig) (url : String) (dest : System.FilePath) (maxBytes : Nat)
    (why : String := "the limit") : IO Unit := do
  if maxBytes == 0 then
    throw (IO.userError s!"{url}: no bytes left to download ({why})")
  let mut url := url
  for _ in [0:maxRedirects + 1] do
    unless allowedUrl url do
      throw (IO.userError s!"{url}: downloads may only go to {", ".intercalate allowedHosts} over HTTPS")
    let args := #["-q", "--proto", "=https", "--silent", "--show-error", "--globoff",
      "--connect-timeout", toString cfg.connectTimeoutS, "--max-time", toString cfg.maxTimeS,
      "--max-filesize", toString maxBytes, "--output", dest.toString,
      "--write-out", "%{http_code} %{redirect_url}", "--url", url]
    let out ← IO.Process.output { cmd := cfg.curl, args, stdin := .null }
    if out.exitCode == 63 then
      throw (IO.userError s!"{url}: more than {maxBytes} bytes ({why})")
    if out.exitCode != 0 then
      throw (IO.userError s!"{url}: download failed (curl exit code {out.exitCode}): {out.stderr.trimAscii}")
    let (code, next) := match (out.stdout.trimAscii.toString.splitOn " ") with
      | c :: r => (c, " ".intercalate r)
      | [] => ("", "")
    if code == "200" then
      if (← fileSize dest) > maxBytes then
        throw (IO.userError s!"{url}: more than {maxBytes} bytes ({why})")
      return
    if ["301", "302", "303", "307", "308"].contains code && !next.isEmpty then
      url := next
      continue
    throw (IO.userError s!"{url}: HTTP status {code}")
  throw (IO.userError s!"{url}: more than {maxRedirects} redirects")

/-- An asset in place: the declaration and the size of the file. -/
structure PlacedAsset where
  asset : Asset
  bytes : Nat
deriving Inhabited

/--
The file of an asset in the cache, downloaded (or, for a local source, copied
from `root`, this repository) and checked first if needed. `isLocal`: the
submission is a directory of this repository; a download stops after `budget`
bytes (what is left of the total cap).
-/
def fetchAsset (cfg : AssetConfig) (root : System.FilePath) (isLocal : Bool) (a : Asset)
    (budget : Nat := cfg.limits.maxTotalBytes) : IO System.FilePath := do
  if a.isLocalSource && !isLocal then
    throw (IO.userError (s!"{a.url} is not a GitHub release download (files of this repository " ++
      "are only allowed for its own directories)"))
  let lim := cfg.limits
  let maxBytes := min budget (min lim.maxFileBytes (a.size.getD lim.maxFileBytes))
  let why :=
    if maxBytes == budget && budget < min lim.maxFileBytes (a.size.getD lim.maxFileBytes) then
      s!"what is left of the limit of {lim.maxTotalBytes} bytes in total"
    else if a.size == some maxBytes then "the declared size"
    else "the limit per asset"
  let checkSize (f : System.FilePath) : IO Unit := do
    let bytes ← fileSize f
    if bytes > cfg.limits.maxFileBytes then
      throw (IO.userError s!"{a.url}: {bytes} bytes, over the limit of {cfg.limits.maxFileBytes} bytes")
    if let some n := a.size then
      if bytes != n then throw (IO.userError s!"{a.url}: {bytes} bytes, expected size {n}")
  let cached := cfg.cache / a.sha256
  if ← cached.pathExists then
    if (← sha256File cached) == a.sha256 then
      checkSize cached
      return cached
    IO.FS.removeFile cached
  IO.FS.createDirAll cfg.cache
  let tmp := cfg.cache / s!"{a.sha256}.part-{← IO.monoNanosNow}"
  try
    if a.isLocalSource then
      let src := root / a.url
      if !(← src.pathExists) || (← src.isDir) then throw (IO.userError s!"{src}: no such file")
      if (← fileSize src) > maxBytes then
        throw (IO.userError s!"{src}: more than {maxBytes} bytes ({why})")
      IO.FS.writeBinFile tmp (← IO.FS.readBinFile src)
    else fetchUrl cfg a.url tmp maxBytes why
    checkSize tmp
    let h ← sha256File tmp
    if h != a.sha256 then
      throw (IO.userError s!"{a.url}: SHA-256 {h}, expected {a.sha256}")
    IO.FS.rename tmp cached
    return cached
  catch e =>
    try IO.FS.removeFile tmp catch _ => pure ()
    throw e

/--
Is `path` tracked by Git in the work tree around `dir`? Outside of a work tree
(or without `git`) nothing is.
-/
def trackedByGit (dir : System.FilePath) (path : String) : IO Bool := do
  try
    let args := #["-C", dir.toString, "ls-files", "--error-unmatch", "--", path]
    let out ← IO.Process.output { cmd := "git", args, stdin := .null }
    return out.exitCode == 0
  catch _ => return false

/--
Put the assets of a submission in `dir` into place. A path that leads through
a symbolic link is refused, and so is a path that is tracked by Git or exists
already, unless it is an untracked regular file with the right hash (an
earlier run on the same checkout). Every failure names the asset.
-/
def placeAssets (cfg : AssetConfig) (root dir : System.FilePath) (isLocal : Bool) (m : Manifest) :
    IO (Array PlacedAsset) := do
  if m.assets.size > cfg.limits.maxCount then
    throw (IO.userError s!"assets: more than {cfg.limits.maxCount} assets")
  let fail {α} (a : Asset) (msg : String) : IO α := throw (IO.userError s!"asset {a.path}: {msg}")
  -- the paths first, before anything is downloaded
  let mut todo := #[]
  for a in m.assets do
    unless validAssetPath a.path && (← staysInside dir a.path) do
      fail a "the path leaves the submission directory or leads through a symbolic link"
    if ← trackedByGit dir a.path then
      fail a "is in the repository (assets must not be committed)"
    let dest := dir / a.path
    match ← (try some <$> dest.symlinkMetadata catch _ => pure none) with
    | none => todo := todo.push (a, true)
    | some md =>
      if md.type == .file && (← sha256File dest) == a.sha256 then todo := todo.push (a, false)
      else fail a "exists already in the submission (assets must not be in the repository)"
  let mut files := #[]
  let mut total := 0
  for (a, missing) in todo do
    let budget := cfg.limits.maxTotalBytes - total
    let file ← try fetchAsset cfg root isLocal a budget catch e => fail a (toString e)
    let bytes ← fileSize file
    total := total + bytes
    if total > cfg.limits.maxTotalBytes then
      fail a s!"the assets take more than {cfg.limits.maxTotalBytes} bytes in total"
    files := files.push (a, missing, file, bytes)
  for (a, missing, file, _) in files do
    if !missing then continue
    let dest := dir / a.path
    if let some parent := dest.parent then IO.FS.createDirAll parent
    let out ← IO.Process.output
      { cmd := "cp", args := #["--no-dereference", "--", file.toString, dest.toString], stdin := .null }
    if out.exitCode != 0 then fail a s!"cannot copy: {out.stderr.trimAscii}"
    IO.setAccessRights dest { user := { read := true }, group := { read := true }, other := { read := true } }
  return files.map fun (a, _, _, bytes) => { asset := a, bytes }

/-- The assets of a submission in the results: total bytes and every file with its hash. -/
def assetsJson (placed : Array PlacedAsset) : Json :=
  Json.mkObj [("bytes", Lean.toJson (placed.foldl (· + ·.bytes) 0)),
    ("files", Json.arr (placed.map fun p => Json.mkObj [("path", Json.str p.asset.path),
      ("url", Json.str p.asset.url), ("sha256", Json.str p.asset.sha256),
      ("bytes", Lean.toJson p.bytes)]))]

end Skat.League
