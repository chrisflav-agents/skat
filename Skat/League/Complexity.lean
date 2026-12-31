import Lean.Data.Json

/-!
# Complexity against strength

For a league of a tournament, every participant with a complexity becomes a
point: x its description length in bits, y its rating (points per seat-game
better than the house agent).

* A rule set's bits are exact: the length of the code of the sections it plays
  in the league (`Skat.RuleSet.leagueBits`: `play` in the play league, `game`,
  `hand` and `discard` in the bidding league, everything in the full league),
  `complexity.league_bits` in its results.
* Any other submission gets a side figure: 8 × the gzip-compressed bytes of its
  declared source files (`code.gzip_bytes`), an upper bound of its description
  length of another kind, the same in every league. The house agent and
  submissions that declare no code files have none.

Every point also has its difference to the **best engine** of the league (the
participant with the highest rating that is not a rule set, the house agent
included) on the same duplicate deals: the mean difference of their pair. A
rule set is on the **Pareto frontier** (`pareto_rules`) if no other rule set
has at most its bits and at least its rating, one of them strictly. There is no
frontier across kinds: the bits of rule sets and the gzip figure of programs
measure different things.

With the results of `skat-league distill` every participant that was distilled
also gets its **behavioural** complexity: the bits of the smallest rule set that
imitates its decisions (`behaviouralOf`), in the same code as the exact bits
but a measure of another kind (what the engine does, not what it is), never
on the frontier of the rule sets.
-/

namespace Skat.League.Complexity

open Lean (Json)

private def get (j : Json) (path : List String) : Json :=
  path.foldl (fun j k => (j.getObjVal? k).toOption.getD .null) j

private def arrOf (j : Json) : Array Json := match j with | .arr xs => xs | _ => #[]

private def strOf (j : Json) : String := (j.getStr?).toOption.getD ""

private def num? (j : Json) : Option Float := match j with
  | .num n => some n.toFloat
  | _ => none

private def round2 (x : Float) : Float := (x * 100.0).round / 100.0

/-- The name of the house agent among the participants. -/
def houseName : String := "house agent"

/-- A point of the chart. -/
structure Point where
  name : String
  /-- `rules`, `program` or `house`. -/
  kind : String
  bits : Option Float
  rating : Float
  lo : Float
  hi : Float
deriving Inhabited

/-- Which points no other point dominates (fewer or equal bits and higher or equal rating,
one strictly). Points without bits are never on the frontier. -/
def frontier (ps : Array Point) : Array Bool :=
  ps.map fun p => match p.bits with
    | none => false
    | some b => !ps.any fun q => match q.bits with
      | none => false
      | some c => c ≤ b && q.rating ≥ p.rating && (c < b || q.rating > p.rating)

/-- The kind of a submission in the results (`program` unless it says `rules`). -/
def kindOf (sub : Json) : String :=
  match get sub ["kind"] with
  | .str k => k
  | _ => "program"

/--
Bits of a submission in `league`: exact for a rule set (the sections it plays
there; results without `league_bits` have only the total), else 8 × gzip bytes
of the code, if it declares code files.
-/
def bitsOf (sub : Json) (league : String) : Option Float :=
  if kindOf sub == "rules" then
    (num? (get sub ["complexity", "league_bits", league])).orElse fun _ => num? (get sub ["complexity", "bits"])
  else if (num? (get sub ["code", "files"])).getD 0.0 == 0.0 then none
  else (num? (get sub ["code", "gzip_bytes"])).map (8.0 * ·)

/-- The mean difference `a − b` of a pair of the league, with its interval. -/
def pairDiff (lg : Json) (a b : String) : Option (Float × Float × Float × Float) := do
  let pairs := arrOf (get lg ["pairs"])
  if let some p := pairs.find? (fun p => strOf (get p ["a"]) == a && strOf (get p ["b"]) == b) then
    return (← num? (get p ["mean"]), (num? (get p ["stderr"])).getD 0.0,
      (num? (get p ["ci_low"])).getD 0.0, (num? (get p ["ci_high"])).getD 0.0)
  let p ← pairs.find? fun p => strOf (get p ["a"]) == b && strOf (get p ["b"]) == a
  let m ← num? (get p ["mean"])
  return (-m, (num? (get p ["stderr"])).getD 0.0, -((num? (get p ["ci_high"])).getD 0.0),
    -((num? (get p ["ci_low"])).getD 0.0))

/-- The points of league `l` (results `lg`) of a tournament, `subs` the submissions of the results. -/
def points (l : String) (lg : Json) (subs : Array Json) : Array Point :=
  (arrOf (get lg ["ratings"])).filterMap fun r => do
    let name := strOf (get r ["name"])
    let rating ← num? (get r ["rating"])
    let sub := subs.find? (fun s => strOf (get s ["name"]) == name)
    let kind := if name == houseName then "house" else (sub.map kindOf).getD "program"
    return { name, kind, bits := if kind == "house" then none else sub.bind (bitsOf · l), rating
             lo := (num? (get r ["ci_low"])).getD rating, hi := (num? (get r ["ci_high"])).getD rating }

/-- The best engine: the highest rating that is not a rule set. -/
def bestEngine (ps : Array Point) : Option Point :=
  ps.foldl (fun acc p => if p.kind == "rules" then acc else match acc with
    | some b => if p.rating > b.rating then some p else some b
    | none => some p) none

/--
The behavioural complexity of participant `name` in league `l` from the results
of `skat-league distill` (`Skat.League.Distill`), at its primary level of
agreement: the bits of the distilled rule set, whether it reaches the level, the
lowest agreement of its sections on the test deals (`agreement`), and the differences to
the house agent of the engine and of the distilled rule set on the same deals.

`agreement_ci` combines the 95% intervals `[loᵢ, hiᵢ]` of the sections (each already the lowest
bounds of its kinds) as `[min loᵢ, min hiᵢ]`: if every section's interval holds its true
agreement `pᵢ`, then `min loᵢ ≤ min pᵢ ≤ min hiᵢ`, so the band holds the lowest agreement with
probability at least `1 − 0.05 m` for `m` the number of kinds of decision with samples, summed
over all sections (`agreement_ci_kinds`; a section's own interval is already the lowest bound of
its kinds, each a 95% interval, so every kind is one more event of the union bound; not an exact
95% interval). Sections without decisions (`test_ci` null) and kinds without samples do not count.
-/
def behaviouralOf (distill : Json) (name l : String) : Json := Id.run do
  let some e := (arrOf (get distill ["engines"])).find? (fun e => strOf (get e ["name"]) == name) | return .null
  let lg := get e ["leagues", l]
  let primary := strOf (get distill ["config", "primary"])
  let lv := get lg ["levels", primary]
  if lv == .null then return .null
  let secs : List Json := match get lg ["sections"] with | .obj kvs => kvs.toList.map (fun (_, v) => v) | _ => []
  let lowest (f : Json → Option Float) : Option Float := secs.foldl (fun m sec => match f (get sec ["levels", primary]) with
    | some a => some (match m with | some b => min a b | none => a)
    | none => m) none
  let agreement := lowest fun pt => num? (get pt ["test"])
  let kindsOf (sec : Json) : Nat :=
    let pt := get sec ["levels", primary]
    match get pt ["by_kind"] with
    | .obj kvs => (kvs.toList.filter fun (_, v) => v != .null).length
    | _ => if get pt ["test_ci"] == .null then 0 else 1
  let kinds := secs.foldl (fun n sec => n + kindsOf sec) 0
  let ci : Json := match lowest (fun pt => (arrOf (get pt ["test_ci"]))[0]? >>= num?),
      lowest (fun pt => (arrOf (get pt ["test_ci"]))[1]? >>= num?) with
    | some lo, some hi => Lean.toJson #[lo, hi]
    | _, _ => .null
  return Json.mkObj [("bits", get lv ["bits"]), ("level", Json.str primary), ("reached", get lv ["reached"]),
    ("rules", get lv ["rules"]), ("agreement", match agreement with | some a => Lean.toJson a | none => .null),
    ("agreement_ci", ci), ("agreement_ci_kinds", Lean.toJson kinds),
    ("engine_diff", get lg ["engine", "diff"]), ("distilled_diff", get lv ["diff"])]

/-- `j` with only the fields `keys` (those there). -/
private def only (j : Json) (keys : List String) : Json :=
  Json.mkObj (keys.filterMap fun k => (j.getObjVal? k).toOption.map (k, ·))

private def mapObj (j : Json) (f : Json → Json) : Json :=
  match j with
  | .obj kvs => Json.mkObj (kvs.toList.map fun (k, v) => (k, f v))
  | _ => .null

/--
The results of `skat-league distill` as the published results keep them: what the site renders
and the complexity block reads (`behaviouralOf`), without the rest (the agreement on the
training and validation deals of every point of the curves, the timings, the sandbox): per
engine its name, kind and error; per league the engine's difference, per section its samples,
the curve (leaves, bits, test agreement) and the levels; per level the rule set (bits,
reached, rules, text) and its difference.
-/
def publishedDistill (d : Json) : Json :=
  let point (pt : Json) : Json := only pt ["leaves", "rules", "bits", "test", "test_ci", "by_kind", "reached"]
  let sec (sec : Json) : Json := Json.mkObj [("samples", get sec ["samples"]),
    ("curve", Json.arr ((arrOf (get sec ["curve"])).map fun pt => only pt ["leaves", "bits", "test"])),
    ("levels", mapObj (get sec ["levels"]) point)]
  let league (lg : Json) : Json := Json.mkObj [("engine", only (get lg ["engine"]) ["diff"]),
    ("sections", mapObj (get lg ["sections"]) sec),
    ("levels", mapObj (get lg ["levels"]) fun x => only x ["bits", "reached", "rules", "text", "diff"])]
  let engine (e : Json) : Json :=
    let base := only e ["name", "kind", "error", "exact_bits"]
    if get e ["leagues"] == .null then base else base.setObjVal! "leagues" (mapObj (get e ["leagues"]) league)
  Json.mkObj [("kind", get d ["kind"]), ("date", get d ["date"]), ("commit", get d ["commit"]),
    ("config", only (get d ["config"]) ["seed", "deals", "max_leaves", "levels", "primary"]),
    ("engines", Json.arr ((arrOf (get d ["engines"])).map engine))]

/-- The complexity block of league `l` (results `lg`): the best engine and every point; with
the results of `distill`, every point's behavioural complexity (`behaviouralOf`). -/
def json (l : String) (lg : Json) (subs : Array Json) (distill : Json := .null) : Json := Id.run do
  let ps := points l lg subs
  let rulesOnly := frontier (ps.map fun p => if p.kind == "rules" then p else { p with bits := none })
  let best := bestEngine ps
  let rows := ps.zipIdx.map fun (p, k) =>
    let vsBest : Json := match best with
      | some b =>
        if b.name == p.name then .null else
        match pairDiff lg p.name b.name with
        | some (m, se, lo, hi) => Json.mkObj [("mean", Lean.toJson (round2 m)),
            ("stderr", Lean.toJson (round2 se)), ("ci_low", Lean.toJson (round2 lo)),
            ("ci_high", Lean.toJson (round2 hi))]
        | none => .null
      | none => .null
    let sub := subs.find? (fun s => strOf (get s ["name"]) == p.name)
    Json.mkObj [("name", Json.str p.name), ("kind", Json.str p.kind),
      ("bits", match p.bits with | some b => Lean.toJson b | none => .null),
      ("exact", Json.bool (p.kind == "rules")),
      ("gzip_bytes", (sub.map (get · ["code", "gzip_bytes"])).getD .null),
      ("rules", (sub.map (get · ["complexity", "rules"])).getD .null),
      ("rating", Lean.toJson (round2 p.rating)), ("ci_low", Lean.toJson (round2 p.lo)),
      ("ci_high", Lean.toJson (round2 p.hi)), ("vs_best", vsBest),
      ("pareto_rules", Json.bool rulesOnly[k]!), ("behavioural", behaviouralOf distill p.name l)]
  return Json.mkObj [("best_engine", match best with | some b => Json.str b.name | none => .null),
    ("points", Json.arr rows)]

end Skat.League.Complexity
