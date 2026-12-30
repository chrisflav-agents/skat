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

/-- The complexity block of league `l` (results `lg`): the best engine and every point. -/
def json (l : String) (lg : Json) (subs : Array Json) : Json := Id.run do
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
      ("pareto_rules", Json.bool rulesOnly[k]!)]
  return Json.mkObj [("best_engine", match best with | some b => Json.str b.name | none => .null),
    ("points", Json.arr rows)]

end Skat.League.Complexity
