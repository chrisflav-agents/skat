/-!
# Submissions, the registry and code size

A submission is a directory (usually the root of its author's repository) with
a `skat-submission.toml`:

```toml
name = "my-engine"
author = "Jane Doe"
language = "Rust"
protocol = 1
capabilities = ["bidding", "play"]
games = ["suit", "grand", "null"]
build = "cargo build --release"
run = "target/release/my-engine"
```

and optionally `code` (what counts for the code size), `assets` (files of
GitHub releases pinned by SHA-256, see `Skat.League.Assets`) and, for the
sandbox, `image` (a base image of the allow-list), `dockerfile` and `context`
(see `Skat.League.Sandbox`).

The registry `submissions.toml` lists the entries of the leaderboard, either
remote repositories pinned to a commit or directories of this repository:

```toml
[[submission]]
name = "my-engine"
repo = "https://github.com/jane/my-engine"
rev = "0123456789abcdef0123456789abcdef01234567"

[[submission]]
name = "reference-solver"
path = "examples/reference-solver"
```

Both files are read with a small TOML subset parser: `key = value` lines with
strings, integers, booleans, arrays of strings or of inline tables (possibly
over several lines), `[[table]]` headers and `#` comments.
-/

namespace Skat.League

/-! ## A TOML subset -/

inductive TomlValue where
  | str (s : String)
  | int (n : Int)
  | bool (b : Bool)
  | arr (xs : Array String)
  /-- An array of inline tables (`[{ k = v, ... }, ...]`) of strings, integers and booleans. -/
  | tables (ts : Array (Array (String × TomlValue)))
deriving Inhabited, Repr

abbrev TomlTable := Array (String × TomlValue)

/-- Top-level keys and the `[[name]]` tables, in order. -/
structure TomlDoc where
  top : TomlTable := #[]
  tables : Array (String × TomlTable) := #[]
deriving Inhabited

def TomlTable.get? (t : TomlTable) (k : String) : Option TomlValue := (t.find? (·.1 == k)).map (·.2)

def TomlTable.str? (t : TomlTable) (k : String) : Option String :=
  match t.get? k with
  | some (.str s) => some s
  | _ => none

def TomlTable.strs? (t : TomlTable) (k : String) : Option (Array String) :=
  match t.get? k with
  | some (.arr xs) => some xs
  | _ => none

def TomlTable.int? (t : TomlTable) (k : String) : Option Int :=
  match t.get? k with
  | some (.int n) => some n
  | _ => none

/-- Remove a `#` comment that is not inside a string. -/
private def stripComment (line : String) : String := Id.run do
  let mut inStr := false
  let mut escaped := false
  let mut out := ""
  for ch in line.toList do
    if inStr then
      if escaped then escaped := false
      else if ch == '\\' then escaped := true
      else if ch == '"' then inStr := false
    else if ch == '"' then inStr := true
    else if ch == '#' then return out
    out := out.push ch
  return out

/-- Parse a basic string starting at a quote; returns the string and the rest. -/
private def parseString (cs : List Char) : Except String (String × List Char) := do
  let '"' :: cs := cs | throw "expected a string"
  let rec go (acc : String) : List Char → Except String (String × List Char)
    | [] => throw "unterminated string"
    | '"' :: rest => pure (acc, rest)
    | '\\' :: c :: rest =>
      let c' := match c with | 'n' => '\n' | 't' => '\t' | c => c
      go (acc.push c') rest
    | c :: rest => go (acc.push c) rest
  go "" cs

private def skipWs : List Char → List Char
  | c :: rest => if c == ' ' || c == '\t' || c == '\n' || c == '\r' then skipWs rest else c :: rest
  | [] => []

/-- A bare word: up to white space, `,`, `}`, `]` or `=`. -/
private def bareWord (cs : List Char) : String × List Char :=
  let stop (c : Char) := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == ',' || c == '}' ||
    c == ']' || c == '='
  (String.ofList (cs.takeWhile (!stop ·)), cs.dropWhile (!stop ·))

private def scalarOf (t : String) : Except String TomlValue :=
  if t == "true" then pure (.bool true)
  else if t == "false" then pure (.bool false)
  else match t.toInt? with
    | some n => pure (.int n)
    | none => throw s!"unsupported value: {t}"

/-- An inline table `{ key = value, ... }` of strings, integers and booleans. -/
private def parseInlineTable (cs : List Char) : Except String (TomlTable × List Char) := do
  let '{' :: cs := cs | throw "expected {"
  let mut cs := skipWs cs
  let mut t : TomlTable := #[]
  if let '}' :: rest := cs then return (t, rest)
  let mut fuel := cs.length + 1
  while fuel > 0 do
    fuel := fuel - 1
    let (key, rest) := bareWord cs
    if key.isEmpty || !key.all (fun c => c.isAlphanum || c == '_' || c == '-') then
      throw "expected a key in an inline table"
    if t.any (·.1 == key) then throw s!"duplicate key {key} in an inline table"
    let '=' :: rest := skipWs rest | throw s!"expected = after {key}"
    let rest := skipWs rest
    let (v, rest) ← match rest with
      | '"' :: _ => do
        let (s, rest) ← parseString rest
        pure (TomlValue.str s, rest)
      | _ => do
        let (w, rest) := bareWord rest
        pure (← scalarOf w, rest)
    t := t.push (key, v)
    match skipWs rest with
    | ',' :: rest => cs := skipWs rest
    | '}' :: rest => return (t, rest)
    | _ => throw "expected , or } in an inline table"
  throw "bad inline table"

private def parseValue (src : String) : Except String TomlValue := do
  let cs := skipWs src.toList
  match cs with
  | '"' :: _ =>
    let (s, rest) ← parseString cs
    if !(skipWs rest).isEmpty then throw s!"unexpected text after string: {src}"
    return .str s
  | '[' :: rest =>
    let mut xs := #[]
    let mut ts := #[]
    let mut cs := skipWs rest
    let mut fuel := cs.length + 1
    while fuel > 0 do
      fuel := fuel - 1
      match cs with
      | ']' :: tail =>
        if !(skipWs tail).isEmpty then throw s!"unexpected text after array: {src}"
        if !xs.isEmpty && !ts.isEmpty then throw s!"an array of strings and tables: {src}"
        return if ts.isEmpty then .arr xs else .tables ts
      | '{' :: _ =>
        let (t, tail) ← parseInlineTable cs
        ts := ts.push t
        cs := skipWs tail
      | _ =>
        let (s, tail) ← parseString cs
        xs := xs.push s
        cs := skipWs tail
      match cs with
      | ',' :: tail => cs := skipWs tail
      | ']' :: _ => pure ()
      | _ => throw s!"expected , or ] in array: {src}"
    throw s!"bad array: {src}"
  | _ => scalarOf (String.ofList cs |>.trimAscii.toString)

/-- Parse a document of the TOML subset. -/
def parseToml (text : String) : Except String TomlDoc := do
  let mut doc : TomlDoc := {}
  let mut current : Option (String × TomlTable) := none
  let mut pending : Option (String × String) := none
  let mut lineNo := 0
  for raw in text.splitOn "\n" do
    lineNo := lineNo + 1
    let line := (stripComment raw).trimAscii.toString
    -- continuation of a multi-line array
    if let some (k, acc) := pending then
      let acc := acc ++ " " ++ line
      if line.endsWith "]" then
        pending := none
        let v ← parseValue acc
        match current with
        | some (n, t) => current := some (n, t.push (k, v))
        | none => doc := { doc with top := doc.top.push (k, v) }
      else pending := some (k, acc)
      continue
    if line.isEmpty then continue
    if line.startsWith "[[" && line.endsWith "]]" then
      if let some t := current then doc := { doc with tables := doc.tables.push t }
      current := some (((line.drop 2).dropEnd 2).trimAscii.toString, #[])
      continue
    if line.startsWith "[" then throw s!"line {lineNo}: only [[table]] headers are supported"
    let (key, value) ← match line.splitOn "=" with
      | k :: v :: rest => pure (k.trimAscii.toString, ("=".intercalate (v :: rest)).trimAscii.toString)
      | _ => throw s!"line {lineNo}: expected key = value"
    if key.isEmpty then throw s!"line {lineNo}: empty key"
    if value.startsWith "[" && !value.endsWith "]" then
      pending := some (key, value)
      continue
    let v ← (parseValue value).mapError (s!"line {lineNo}: " ++ ·)
    match current with
    | some (n, t) => current := some (n, t.push (key, v))
    | none => doc := { doc with top := doc.top.push (key, v) }
  if pending.isSome then throw "unterminated array"
  if let some t := current then doc := { doc with tables := doc.tables.push t }
  return doc

/-! ## Manifests -/

/--
Is `name` a valid submission name: `[A-Za-z0-9][A-Za-z0-9._-]*`? Names become
file names (transcripts, checkouts), so they must not contain `/` or be `..`.
-/
def validName (name : String) : Bool :=
  match name.toList with
  | c :: rest => c.isAlphanum && rest.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-'
  | [] => false

def checkName (where_ name : String) : Except String Unit :=
  unless validName name do
    throw s!"{where_}: invalid name {name.quote} (letters, digits, '.', '_' and '-', starting with a letter or digit)"

/-! ## Assets -/

/--
A file of a GitHub release that the harness puts into the submission directory
before the build (trained weights, opening books): `path` relative to the
submission directory, `url` a release download (or, for directories of this
repository, a file of this repository relative to its root), `sha256` its
SHA-256 and optionally `size` its size in bytes.
-/
structure Asset where
  path : String
  url : String
  sha256 : String
  size : Option Nat := none
deriving Inhabited, Repr, BEq

/-- Caps on the assets of a submission. -/
structure AssetLimits where
  /-- Bytes per file. -/
  maxFileBytes : Nat := 100 * 1024 * 1024
  /-- Bytes of all assets of a submission. -/
  maxTotalBytes : Nat := 200 * 1024 * 1024
  /-- Number of assets of a submission. -/
  maxCount : Nat := 32
deriving Inhabited, Repr

/-- A part of an asset path or release URL: letters, digits, `.`, `_`, `-`, `+`, but not `.` or `..`. -/
def validPathPart (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." && s.length ≤ 255 &&
    s.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-' || c == '+'

/--
Is `p` a plain relative path: parts of `validPathPart` separated by single `/`,
none of them `.git`? (No absolute path, no `..`, no empty part.)
-/
def validAssetPath (p : String) : Bool :=
  p.length ≤ 1024 && (p.splitOn "/").all fun part => validPathPart part && part.toLower != ".git"

/-- Is this `https://github.com/<owner>/<repo>/releases/download/<tag>/<file>`? -/
def isReleaseUrl (url : String) : Bool :=
  let ok (s : String) := !s.isEmpty && s.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.'
  match (url.dropPrefix? "https://github.com/").map (·.toString.splitOn "/") with
  | some [owner, repo, "releases", "download", tag, file] =>
    ok owner && validPathPart repo && validPathPart tag && validPathPart file
  | _ => false

/-- Is the source of an asset a file of this repository (allowed for its own directories only)? -/
def Asset.isLocalSource (a : Asset) : Bool := !isReleaseUrl a.url

private def isHex64 (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- Read and check one entry of `assets`. -/
def parseAsset (limits : AssetLimits) (i : Nat) (t : TomlTable) : Except String Asset := do
  let where_ := s!"assets[{i}]"
  for (k, _) in t do
    unless ["path", "url", "sha256", "size"].contains k do throw s!"{where_}: unknown key {k}"
  let some path := t.str? "path" | throw s!"{where_}: missing string path"
  let some url := t.str? "url" | throw s!"{where_}: missing string url"
  let some sha := t.str? "sha256" | throw s!"{where_}: missing string sha256 (the SHA-256 of the file)"
  unless validAssetPath path do
    throw (s!"{where_}: invalid path {path.quote} (relative, inside the submission directory: parts of " ++
      "letters, digits, '.', '_', '-' and '+' separated by '/', no '.', '..' or '.git')")
  unless isReleaseUrl url || validAssetPath url do
    throw (s!"{where_}: url {url.quote} is not a GitHub release download " ++
      "(https://github.com/<owner>/<repo>/releases/download/<tag>/<file>)")
  let sha := sha.toLower
  unless isHex64 sha do throw s!"{where_}: sha256 must be 64 hex digits"
  let size : Option Nat ← match t.get? "size" with
    | none => pure none
    | some (.int n) =>
      if n <= 0 then throw s!"{where_}: size must be positive (an asset is not empty)"
      else if n.toNat > limits.maxFileBytes then
        throw s!"{where_}: size {n} is over the limit of {limits.maxFileBytes} bytes per asset"
      else pure (some n.toNat)
    | some _ => throw s!"{where_}: size must be an integer (bytes)"
  return { path, url, sha256 := sha, size }

/--
Read and check `assets`: valid entries, unique paths, none inside another, at
most `maxCount`, declared sizes within the caps.
-/
def parseAssets (limits : AssetLimits) (v : Option TomlValue) : Except String (Array Asset) := do
  let ts ← match v with
    | none => pure #[]
    | some (.tables ts) => pure ts
    | some (.arr #[]) => pure #[]
    | some _ => throw "assets must be an array of inline tables { path = ..., url = ..., sha256 = ... }"
  if ts.size > limits.maxCount then throw s!"more than {limits.maxCount} assets"
  let mut out : Array Asset := #[]
  for t in ts do
    let a ← parseAsset limits out.size t
    for b in out do
      if a.path == b.path then throw s!"assets: duplicate path {a.path}"
      if a.path.startsWith (b.path ++ "/") || b.path.startsWith (a.path ++ "/") then
        throw s!"assets: {a.path} and {b.path} overlap"
    out := out.push a
  let declared := out.foldl (fun n a => n + a.size.getD 0) 0
  if declared > limits.maxTotalBytes then
    throw s!"assets: {declared} bytes in total, over the limit of {limits.maxTotalBytes}"
  return out

structure Manifest where
  name : String
  author : String
  language : String
  protocol : Nat
  capabilities : Array String
  games : Array String
  build : Option String
  run : String
  /-- Files and directories counted for the code size (default: the whole directory). -/
  code : Array String
  /-- Base image of the sandbox from the harness's allow-list (default: guessed from `language`). -/
  image : Option String := none
  /-- A Dockerfile of the submission's own, relative to its directory, instead of `image`. -/
  dockerfile : Option String := none
  /-- Build context of the image, relative to the submission directory (default `.`). -/
  context : String := "."
  /-- Files of GitHub releases put into the directory before the build. -/
  assets : Array Asset := #[]
deriving Inhabited

def Manifest.parse (text : String) (limits : AssetLimits := {}) : Except String Manifest := do
  let doc ← parseToml text
  let t := doc.top
  let req (k : String) : Except String String :=
    match t.str? k with
    | some s => pure s
    | none => throw s!"skat-submission.toml: missing string {k}"
  let reqs (k : String) : Except String (Array String) :=
    match t.strs? k with
    | some s => pure s
    | none => throw s!"skat-submission.toml: missing list {k}"
  let protocol ← match t.int? "protocol" with
    | some n => pure n.toNat
    | none => throw "skat-submission.toml: missing protocol"
  let name ← req "name"
  checkName "skat-submission.toml" name
  let assets ← (parseAssets limits (t.get? "assets")).mapError ("skat-submission.toml: " ++ ·)
  return { assets, name, author := ← req "author", language := ← req "language"
           protocol, capabilities := ← reqs "capabilities", games := ← reqs "games"
           build := t.str? "build", run := ← req "run", code := (t.strs? "code").getD #["."]
           image := t.str? "image", dockerfile := t.str? "dockerfile"
           context := (t.str? "context").getD "." }

/--
The manifest of a registry entry must give the entry's name: results, images
and the website are keyed by it, so a submission cannot pass itself off as
another one.
-/
def checkRegistryName (registryName : Option String) (m : Manifest) : Except String Unit := do
  if let some n := registryName then
    if m.name != n then
      throw s!"skat-submission.toml: name {m.name.quote} differs from the registry entry {n.quote}"

def manifestFile : String := "skat-submission.toml"

def loadManifest (dir : System.FilePath) (limits : AssetLimits := {}) : IO Manifest := do
  let path := dir / manifestFile
  unless ← path.pathExists do throw (IO.userError s!"{path} not found")
  match Manifest.parse (← IO.FS.readFile path) limits with
  | .ok m => return m
  | .error e => throw (IO.userError s!"{path}: {e}")

/-! ## The registry -/

inductive Source where
  /-- A directory of this repository. -/
  | path (dir : String)
  /-- A GitHub repository at a pinned commit. -/
  | repo (url rev : String)
deriving Inhabited

structure Entry where
  name : String
  source : Source
  /-- A rule set (`kind = "rules"`): the rule file, in the repository of `source` (`file`) or
  given by `path` itself. `none` for a program. -/
  rules : Option String := none
deriving Inhabited

private def isHex (s : String) : Bool := s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- Is this a `https://github.com/<owner>/<repo>` URL? -/
def isGitHubUrl (url : String) : Bool :=
  let ok (s : String) := !s.isEmpty && s.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.'
  match (url.dropPrefix? "https://github.com/").map (·.toString.splitOn "/") with
  | some [owner, repo] => ok owner && ok repo
  | _ => false

def parseRegistry (text : String) : Except String (Array Entry) := do
  let doc ← parseToml text
  let mut out := #[]
  for (header, t) in doc.tables do
    if header != "submission" then throw s!"unknown table [[{header}]]"
    let some name := t.str? "name" | throw "a submission without name"
    checkName "[[submission]]" name
    if out.any (·.name == name) then throw s!"duplicate submission {name}"
    let rules ← match t.str? "kind" with
      | none | some "program" => pure false
      | some "rules" => pure true
      | some k => throw s!"{name}: unknown kind {k} (program or rules)"
    match t.str? "path", t.str? "repo", t.str? "rev", t.str? "file" with
    | some p, none, none, none =>
      out := out.push { name, source := .path p, rules := if rules then some p else none }
    | none, some url, some rev, file =>
      if !isGitHubUrl url then throw s!"{name}: repo must be https://github.com/<owner>/<repo>"
      if rev.length != 40 || !isHex rev then throw s!"{name}: rev must be a full commit SHA"
      if rules && file.isNone then throw s!"{name}: a rule set in a repository needs its file"
      if let some f := file then
        if f.startsWith "/" || (f.splitOn "/").any (fun c => c.isEmpty || c == "." || c == "..") then
          throw s!"{name}: file must be a plain relative path"
      if !rules && file.isSome then throw s!"{name}: file is only for rule sets (kind = \"rules\")"
      out := out.push { name, source := .repo url rev, rules := file }
    | _, _, _, _ => throw s!"{name}: give either path, or repo and rev"
  return out

/-- Same source? -/
def Source.same : Source → Source → Bool
  | .path a, .path b => a == b
  | .repo u r, .repo u' r' => u == u' && r == r'
  | _, _ => false

/-- The entries of `new` that are not in `old` or have another source there (added or bumped). -/
def changedEntries (old new : Array Entry) : Array Entry :=
  new.filter fun e => !old.any fun o => o.name == e.name && o.source.same e.source && o.rules == e.rules

/-! ## Fetching and building -/

/-- Run git without a terminal prompt and with empty stdin, so that it never waits for input. -/
private def git (args : Array String) (dir : System.FilePath) : IO Unit := do
  let env := #[("GIT_TERMINAL_PROMPT", some "0")]
  let out ← IO.Process.output { cmd := "git", args, cwd := dir, stdin := .null, env }
  if out.exitCode != 0 then
    throw (IO.userError s!"git {" ".intercalate args.toList} failed: {out.stderr}")

/--
Check out a registry entry at its pinned commit under `cache`, without
submodules and without running anything from it. Returns the directory.
-/
def fetchEntry (cache : System.FilePath) (name url rev : String) (marker : String := manifestFile) :
    IO System.FilePath := do
  let dir := cache / s!"{name}-{rev.take 12}"
  if ← (dir / marker).pathExists then return dir
  IO.FS.createDirAll dir
  git #["init", "-q"] dir
  git #["-c", "protocol.file.allow=never", "fetch", "-q", "--depth", "1", url, rev] dir
  git #["-c", "core.hooksPath=/dev/null", "checkout", "-q", "--detach", "FETCH_HEAD"] dir
  return dir

/-- Directory of an entry, fetched if needed. `root` is this repository. -/
def entryDir (root cache : System.FilePath) (e : Entry) : IO System.FilePath :=
  match e.source with
  | .path p => pure (root / p)
  | .repo url rev => fetchEntry cache e.name url rev (e.rules.getD manifestFile)

/-! ## Code size -/

private def skippedDirs : List String :=
  [".git", ".lake", "build", "target", "node_modules", "__pycache__", "dist", ".venv"]

/-- Files larger than this are not counted (they are hardly source code). -/
def maxCodeFileBytes : UInt64 := 1024 * 1024

/--
The regular files under `p` (or `p` itself), not following symbolic links:
links, devices, pipes and sockets are skipped, and so are files larger than
`maxCodeFileBytes`.
-/
private partial def collect (p : System.FilePath) : IO (Array System.FilePath) := do
  let some md ← (try some <$> p.symlinkMetadata catch _ => pure none) | return #[]
  match md.type with
  | .dir =>
    let mut out := #[]
    for e in ← p.readDir do
      if skippedDirs.contains e.fileName then continue
      out := out ++ (← collect e.path)
    return out
  | .file => return if md.byteSize ≤ maxCodeFileBytes then #[p] else #[]
  | _ => return #[]

/--
Does `code` (relative to `dir`) stay inside `dir`: no absolute path, no `..`
and no symbolic link on the way?
-/
def staysInside (dir : System.FilePath) (code : String) : IO Bool := do
  if code.startsWith "/" then return false
  let parts := (code.splitOn "/").filter fun s => s != "" && s != "."
  if parts.contains ".." then return false
  let mut p := dir
  for part in parts do
    p := p / part
    match ← (try some <$> p.symlinkMetadata catch _ => pure none) with
    | some md => if md.type == .symlink then return false
    | none => return true
  return true

structure CodeSize where
  files : Nat
  /-- Non-blank lines of the text files. -/
  lines : Nat
  /-- Bytes of all text files, concatenated in path order and compressed with `gzip -9`. -/
  gzipBytes : Nat
deriving Inhabited

/--
Code size of a submission: the regular files named by `code` (relative to
`dir`; leaving `dir`, by `..`, an absolute path or a symbolic link, is only
allowed for directories of this repository, `isLocal`), skipping build
directories, symbolic links, binary files, files over `maxCodeFileBytes` and
the `assets` (paths relative to `dir`).
-/
def codeSize (dir : System.FilePath) (code : Array String) (isLocal : Bool)
    (assets : Array String := #[]) : IO CodeSize := do
  let mut found : Array System.FilePath := #[]
  for c in code do
    if !isLocal && !(← staysInside dir c) then
      throw (IO.userError s!"code path {c} leaves the submission directory")
    found := found ++ (← collect (dir / c))
  -- assets are not code (they count for the model size)
  let real (p : System.FilePath) : IO String := do
    try return (← IO.FS.realPath p).toString catch _ => return p.toString
  let skip ← assets.mapM fun (a : String) => real (dir / a)
  let kept ← if skip.isEmpty then pure found else found.filterM fun f => return !skip.contains (← real f)
  let files := (kept.map toString).qsort (· < ·) |>.toList.eraseDups
  let mut lines := 0
  let mut texts : Array String := #[]
  for f in files do
    let bytes ← IO.FS.readBinFile f
    let some text := String.fromUTF8? bytes | continue
    if bytes.toList.contains 0 then continue
    texts := texts.push text
    lines := lines + (text.splitOn "\n" |>.filter fun l => !l.trimAscii.isEmpty).length
  let child ← IO.Process.spawn
    { cmd := "gzip", args := #["-9", "-n", "-c"], stdin := .piped, stdout := .piped, stderr := .null }
  let (stdin, child) ← child.takeStdin
  let reader ← IO.asTask (prio := .dedicated) child.stdout.readBinToEnd
  for t in texts do stdin.putStr t
  stdin.flush
  let out ← IO.ofExcept reader.get
  let _ ← child.wait
  return { files := texts.size, lines, gzipBytes := out.size }

end Skat.League
