import Skat.League.Tournament

/-!
# Cross-play ratings

A tournament (`Skat.League.Tournament`) plays every pair of participants: one
alone against two copies of the other. A participant therefore always defends
next to a copy of itself. Copies of an engine can share conventions that mean
nothing to anyone else (engines trained in self-play learn such conventions
easily), and the pair ratings reward them, although they say nothing about how
the engine defends next to another partner.

Cross-play plays every deal of the play league with **every assignment of the
participants to the three seats**, copies included: `n³` games per deal for `n`
participants. Every participant declares against every pair of defenders and
defends next to every partner. The pair matches of the tournament are among
these games, so the pair ratings can be computed from the same games
(`pairStrata`) and compared.

Every run fits two models to the same games. Both have a fixed effect per
deal and game type, which absorbs the cards as in a duplicate match, so only
the differences between the games of a deal count. Both have the house agent
at 0. For a game with declarer `x` and defenders `y` and `z`:

**Win model** (listed first). The declarer's chance to win is

`logit P(win) = μ d + dec x - def y - def z - [y = z] · self y`

* `dec x`: how much better `x` wins as declarer than the house agent;
* `def y`: how much `y` lowers the declarer's chances as one of the
  defenders, next to any partner;
* `self y`: how much two copies of `y` lower them on top of `2 · def y`, the
  part of the defence that needs a partner that is a copy (shared conventions).

The logit scale saturates: a game can be lost only once, so two weak defenders
cost less than twice one in points, which a points model with a self term
mistakes for a self-partner bonus (a random player's comes out large). On the
logit scale it does not. The self-partner bonuses are identified with at least
three participants (from the mixed pairs of defenders); with fewer, the house
agent's bonus is fixed at 0 as well and the result says so (`house_self_fixed`). Deals the declarer wins (or loses)
in every lineup tell nothing and are left out (`informative_deals`). The fit is
the maximum likelihood by Newton's method, the deal effects eliminated by the
Schur complement (`fitWin`). It does not exist when a participant always wins
or always loses (few deals); then the win model reports that instead.

**Points model.** The declarer's **margin** `m`, the Seeger-Fabian points of
the declarer minus those of one defender (both defenders score the same), is

`m = μ d + dec x - def y - def z + ε`

with `dec` and `def` in margin points per game, fitted by least squares with
every deal's means taken out (`dealNormal`). It has no self-partner term for the
reason above. The tournament's pair ratings (points per seat-game) are computed
from the pair games among the same games (`pairStrata`) for comparison and
reported with the win model.

In both models **overall** is `(dec + 2 · def) / 3`, as a participant declares
in a third of its seats: better than the house agent, with foreign partners.
The uncertainty comes from the same seeded bootstrap over deals as the
tournament's ratings: the deals of every game type are resampled with
replacement and both models are fitted again. Replicates whose fit fails are
left out and counted (`replicates`). The two models and the pair ratings use
separate bootstrap streams, so no paired difference between them is reported.

**Game types.** A game type is played by the participants that support all of
its pattern; those that support only part of it are left out of it and listed
(`left_out`). So the participants do not depend on their order, and the pair
games among them are the games of the tournament's pair matches, whose pattern
(`Tournament.pairPattern`) is then the whole pattern too.

**Cost.** A game type with `k` participants costs `k³` games per deal
(`plannedGames`), every game a fresh process per seat of a submission.
-/

namespace Skat.League.CrossPlay

open Lean (Json)
open Protocol AI

structure Settings where
  games : Array String := #["suit", "grand", "null"]
  /-- Deals per game type. -/
  deals : Nat := 20
  seed : Nat := 1
  /-- Bootstrap replicates. -/
  boot : Nat := 1000
  /-- Keep every game in the results (`game_records`, `n³ · deals` per game type). -/
  records : Bool := false
deriving Inhabited

/-! ## Games -/

/-- One game of a deal: the participants by seat and the points of the seats. -/
structure GameOut where
  /-- The game type (stratum). -/
  stratum : String
  deal : Nat
  /-- Participant (index) by seat: forehand, middlehand, rearhand. -/
  seats : Array Nat
  /-- Seat of the declarer. -/
  declarer : Nat
  /-- Seeger-Fabian points by seat. -/
  points : Array Int
deriving Inhabited, BEq, Repr

/-- The participant who declared. -/
def GameOut.decl (g : GameOut) : Nat := g.seats[g.declarer]!

/-- The defending participants: the seat after the declarer first. -/
def GameOut.defenders (g : GameOut) : Nat × Nat :=
  (g.seats[(g.declarer + 1) % 3]!, g.seats[(g.declarer + 2) % 3]!)

/-- Points of the declarer minus those of a defender. -/
def GameOut.margin (g : GameOut) : Float :=
  Float.ofInt (g.points[g.declarer]! - g.points[(g.declarer + 1) % 3]!)

def GameOut.json (g : GameOut) : Json :=
  Json.arr (#[Json.str g.stratum, Lean.toJson g.deal] ++ g.seats.map Lean.toJson ++
    #[Lean.toJson g.declarer] ++ g.points.map Lean.toJson)

/-- A game type of a run: its pattern, the participants that play it and those left out of it
because they support only part of its pattern (indices into the participants). -/
structure Plan where
  name : String
  pattern : Pattern
  members : Array Nat
  leftOut : Array Nat := #[]
deriving Inhabited

/-- The game names that are not patterns. -/
def unknownGames (games : Array String) : Array String := games.filter fun g => (patternOf? g).isNone

/-- Does the submission support every kind of the pattern? -/
def supportsAll (h : Hello) (p : Pattern) : Bool :=
  match restrict h p with
  | some q => q.kinds.size == p.kinds.size
  | none => false

/-- The game types with at least two participants that support all of the pattern (the house
agent supports everything); participants that support part of it are left out of it. -/
def strata (games : Array String) (ps : Array Tournament.Participant) : Array Plan :=
  games.filterMap fun g => do
    let p ← patternOf? g
    let members := ps.zipIdx.filterMap fun (q, k) =>
      match q.hello with
      | none => some k
      | some h => if supportsAll h p then some k else none
    let leftOut := ps.zipIdx.filterMap fun (q, k) =>
      match q.hello with
      | some h => if (restrict h p).isSome && !supportsAll h p then some k else none
      | none => none
    if members.size < 2 then none else some { name := g, pattern := p, members, leftOut }

/-- Games of a run: `k³` per deal for a game type with `k` participants. -/
def plannedGames (plans : Array Plan) (deals : Nat) : Nat :=
  plans.foldl (fun acc p => acc + p.members.size ^ 3 * deals) 0

/-- Every assignment of the participants `ms` to the three seats, copies included. -/
def lineups (ms : Array Nat) : Array (Array Nat) :=
  ms.flatMap fun a => ms.flatMap fun b => ms.map fun c => #[a, b, c]

/-! ## Bootstrap -/

/-- A rating with the bootstrap replicates of it. -/
def rated (point : Float) (reps : Array Float) : Rating.Rated :=
  let xs := reps.qsort (· < ·)
  if xs.isEmpty then { rating := point, stderr := 0.0, lo := point, hi := point }
  else { rating := point, stderr := Rating.stdDev xs, lo := Rating.quantile xs 0.025
         hi := Rating.quantile xs 0.975 }

/-- Coefficients by column: `dec k` at `k`, `def k` at `n + k` and (win model) `self k` at
`2n + k`; `none` for a participant without games. -/
abbrev Coefs := Array (Option Float)

def overallOf (n : Nat) (c : Coefs) (k : Nat) : Option Float := do
  let d ← (c[k]?).join
  let f ← (c[n + k]?).join
  return (d + 2.0 * f) / 3.0

/-- The components of every participant: declarer, defender, self-partner bonus, overall. -/
structure Components where
  dec : Option Rating.Rated
  dfn : Option Rating.Rated
  self : Option Rating.Rated
  overall : Option Rating.Rated
deriving Inhabited

/-- Bootstrap weights: the deals of every stratum resampled with replacement, as multiplicities. -/
def resampleWeights (sizes : Array Nat) (g : Rng) : Array (Array Float) × Rng := Id.run do
  let mut g := g
  let mut out := #[]
  for size in sizes do
    let mut w := Array.replicate size 0.0
    for _ in [0:size] do
      let (k, g') := g.below (max 1 size)
      g := g'
      w := w.modify k (· + 1.0)
    out := out.push w
  return (out, g)

/-- The point estimates with the intervals of `boot` refits on resampled deals (seeded). -/
def bootstrap (n : Nat) (sizes : Array Nat) (point : Coefs) (refit : Array (Array Float) → Option Coefs)
    (boot seed : Nat) : Array Components × Nat := Id.run do
  let cols := point.size
  let mut reps : Array (Array Float) := Array.replicate (cols + n) #[]
  let mut g := Rng.ofSeed seed
  let mut used := 0
  for _ in [0:boot] do
    let (w, g') := resampleWeights sizes g
    g := g'
    let some c := refit w | continue
    used := used + 1
    for col in [0:cols] do
      if let some x := c[col]! then reps := reps.modify col (·.push x)
    for k in [0:n] do
      if let some x := overallOf n c k then reps := reps.modify (cols + k) (·.push x)
  let comp (col : Nat) : Option Rating.Rated :=
    if col < cols then point[col]!.map (rated · reps[col]!) else none
  return ((List.range n).toArray.map fun k =>
    { dec := comp k, dfn := comp (n + k), self := comp (2 * n + k)
      overall := (overallOf n point k).map (rated · reps[cols + k]!) }, used)

/-- The result of a model with its bootstrap. -/
structure Result where
  components : Array Components
  games : Nat
  /-- Bootstrap replicates whose fit succeeded. -/
  replicates : Nat := 0
  /-- Win model: the house agent's self-partner bonus is fixed at 0. -/
  houseSelfFixed : Bool := false
  /-- Win model: deals with both won and lost games. -/
  informativeDeals : Nat := 0
  /-- Points model: standard deviation of the residuals. -/
  residualSd : Float := 0.0
deriving Inhabited

/-! ## Win model -/

/-- Did the declarer win? (A won game scores at least 50, a lost one at most -50.) -/
def GameOut.won (g : GameOut) : Bool := g.points[g.declarer]! > 0

/-- The games of a deal with the same declarer and (unordered) defenders, and the declarer's wins. -/
structure Cell where
  x : Nat
  y : Nat
  z : Nat
  games : Float
  wins : Float
deriving Inhabited, Repr

def dealCells (gs : Array GameOut) : Array Cell := Id.run do
  let mut out : Array Cell := #[]
  for g in gs do
    let (y0, z0) := g.defenders
    let (y, z) := (min y0 z0, max y0 z0)
    let w := if g.won then 1.0 else 0.0
    match out.findIdx? fun c => c.x == g.decl && c.y == y && c.z == z with
    | some i => out := out.modify i fun c => { c with games := c.games + 1.0, wins := c.wins + w }
    | none => out := out.push { x := g.decl, y, z, games := 1.0, wins := w }
  return out

/-- Did the declarer both win and lose games of the deal? Only then does it tell anything. -/
def informative (cs : Array Cell) : Bool :=
  let w := cs.foldl (fun a c => a + c.wins) 0.0
  let n := cs.foldl (fun a c => a + c.games) 0.0
  w > 0.0 && w < n

/-- The columns of a cell with their values. -/
def Cell.columns (n : Nat) (c : Cell) : Array (Nat × Float) :=
  #[(c.x, 1.0), (n + c.y, -1.0), (n + c.z, -1.0)] ++ (if c.y == c.z then #[(2 * n + c.y, -1.0)] else #[])

def sigmoid (t : Float) : Float := 1.0 / (1.0 + Float.exp (-t))

/-- The anchors of the win model: the house agent's `dec` and `def`, with `houseSelf` its `self`. -/
def winFixed (n : Nat) (houseSelf : Bool) : Array Nat :=
  if houseSelf then #[0, n, 2 * n] else #[0, n]

/--
Maximum likelihood of the win model: deals weighted by `w` (0 leaves a deal out;
uninformative deals are left out anyway), the columns `fixed` at 0. Newton's
method with the deal effects eliminated by the Schur complement, steps capped at
±3. `none` if the system is singular or does not converge, as when the maximum
likelihood does not exist because a participant always wins or always loses
(separation, in small samples); a prior would make up a number there.
-/
def fitWin (n : Nat) (deals : Array (Array Cell)) (w : Array Float) (fixed : Array Nat) : Option Coefs := Id.run do
  let m := 3 * n
  let w := (deals.zip w).map fun (cs, x) => if informative cs then x else 0.0
  let mut used := Array.replicate m false
  for (cs, x) in deals.zip w do
    if x == 0.0 then continue
    for c in cs do
      for (k, _) in c.columns n do used := used.set! k true
  let free := (List.range m).toArray.filter fun c => !fixed.contains c && used[c]!
  let pos : Array (Option Nat) := (List.range m).toArray.map fun c => free.findIdx? (· == c)
  let p := free.size
  let clip (t : Float) : Float := max (-3.0) (min 3.0 t)
  let mut beta := Array.replicate m 0.0
  let mut mu := deals.map fun cs =>
    let wins := cs.foldl (fun a c => a + c.wins) 0.0
    let games := cs.foldl (fun a c => a + c.games) 0.0
    let q := max 0.01 (min 0.99 (wins / max 1.0 games))
    Float.log (q / (1.0 - q))
  for _ in [0:100] do
    let mut a := Array.replicate p (Array.replicate p 0.0)
    let mut b := Array.replicate p 0.0
    let mut gd := Array.replicate deals.size 0.0
    let mut hd := Array.replicate deals.size 0.0
    let mut hdb : Array (Array Float) := Array.replicate deals.size (Array.replicate p 0.0)
    for d in [0:deals.size] do
      let wd := w[d]!
      if wd == 0.0 then continue
      for c in deals[d]! do
        let cols := c.columns n
        let q := sigmoid (mu[d]! + cols.foldl (fun acc (k, v) => acc + v * beta[k]!) 0.0)
        let g := wd * (c.wins - c.games * q)
        let h := wd * c.games * q * (1.0 - q)
        gd := gd.modify d (· + g)
        hd := hd.modify d (· + h)
        for (k, v) in cols do
          let some i := pos[k]! | continue
          b := b.modify i (· + v * g)
          hdb := hdb.modify d fun r => r.modify i (· + v * h)
          for (l, u) in cols do
            let some j := pos[l]! | continue
            a := a.modify i fun r => r.modify j (· + v * u * h)
    for d in [0:deals.size] do
      let h := hd[d]!
      if h ≤ 1e-12 then continue
      let r := hdb[d]!
      a := (a.zip r).map fun (row, ri) => (row.zip r).map fun (x, rj) => x - ri * rj / h
      b := (b.zip r).map fun (x, ri) => x - ri * gd[d]! / h
    let some step := Rating.solve a b | return none
    let step := step.map clip
    let mut delta := 0.0
    for i in [0:p] do
      beta := beta.modify free[i]! (· + step[i]!)
      delta := max delta step[i]!.abs
    for d in [0:deals.size] do
      let h := hd[d]!
      if h ≤ 1e-12 then continue
      let dm := clip ((gd[d]! - (hdb[d]!.zip step).foldl (fun acc (x, s) => acc + x * s) 0.0) / h)
      mu := mu.modify d (· + dm)
      delta := max delta dm.abs
    if beta.any (·.abs > 30.0) then return none
    if delta < 1e-9 then
      return some ((List.range m).toArray.map fun c =>
        if fixed.contains c then some 0.0 else pos[c]!.map fun _ => beta[c]!)
  return none

/-- The win model on the deals of every stratum (`strata[s][d]`: the cells of deal `d`). -/
def rateWin (n : Nat) (strata : Array (Array (Array Cell))) (boot seed : Nat) : Option Result := do
  let deals := strata.flatten
  let ones := strata.map (·.map fun _ => 1.0)
  -- with fewer than three participants the house agent's bonus is not identified
  let players := ((deals.filter informative).flatMap (·.map (·.x))).toList.eraseDups.length
  let houseSelf := players < 3
  let point ← fitWin n deals ones.flatten (winFixed n houseSelf)
  let refit (w : Array (Array Float)) := fitWin n deals w.flatten (winFixed n houseSelf)
  let (components, replicates) := bootstrap n (strata.map (·.size)) point refit boot seed
  return { components, replicates
           games := (deals.foldl (fun (a : Float) (cs : Array Cell) => a + cs.foldl (fun a c => a + c.games) 0.0) 0.0).toUInt64.toNat
           houseSelfFixed := houseSelf, informativeDeals := (deals.filter informative).size }

/-! ## Points model -/

/-- The columns of a game in the points model: `dec k` at `k`, `def k` at `n + k`. -/
def features (n : Nat) (g : GameOut) : Array Float := Id.run do
  let (y, z) := g.defenders
  let mut x := Array.replicate (2 * n) 0.0
  x := x.modify g.decl (· + 1.0)
  x := x.modify (n + y) (· - 1.0)
  x := x.modify (n + z) (· - 1.0)
  return x

/-- The normal equations of some games: `XᵀX`, `Xᵀy`, `yᵀy` and the number of games. -/
structure Normal where
  a : Array (Array Float)
  b : Array Float
  yy : Float := 0.0
  games : Nat := 0
  deals : Nat := 0
deriving Inhabited

def Normal.zero (m : Nat) : Normal :=
  { a := Array.replicate m (Array.replicate m 0.0), b := Array.replicate m 0.0 }

/-- `p + w · q` (the counts of `q` added once). -/
def Normal.addScaled (p q : Normal) (w : Float := 1.0) : Normal :=
  { a := (p.a.zip q.a).map fun (r, s) => (r.zip s).map fun (x, y) => x + w * y
    b := (p.b.zip q.b).map fun (x, y) => x + w * y
    yy := p.yy + w * q.yy, games := p.games + q.games, deals := p.deals + q.deals }

/-- The normal equations of the games of one deal, with the deal's means taken out. -/
def dealNormal (n : Nat) (gs : Array GameOut) : Normal := Id.run do
  let m := 2 * n
  let xs := gs.map (features n)
  let ys := gs.map (·.margin)
  let k := (max 1 gs.size).toFloat
  let mx := (List.range m).toArray.map fun c => xs.foldl (fun acc x => acc + x[c]!) 0.0 / k
  let my := ys.foldl (· + ·) 0.0 / k
  let mut out := { Normal.zero m with deals := 1 }
  for (x, y) in xs.zip ys do
    let dx := (x.zip mx).map fun (u, v) => u - v
    let dy := y - my
    out := { out with
      a := (out.a.zip dx).map fun (row, u) => (row.zip dx).map fun (r, v) => r + u * v
      b := (out.b.zip dx).map fun (r, u) => r + u * dy
      yy := out.yy + dy * dy, games := out.games + 1 }
  return out

/-- Least squares, the house agent's columns at 0; `none` if singular. -/
def solveNormal (n : Nat) (t : Normal) : Option Coefs := do
  let fixed := #[0, n]
  let free := (List.range (2 * n)).toArray.filter fun c => !fixed.contains c && t.a[c]![c]! > 1e-9
  let x ← Rating.solve (free.map fun r => free.map fun c => t.a[r]![c]!) (free.map (t.b[·]!))
  return (List.range (2 * n)).toArray.map fun c =>
    if fixed.contains c then some 0.0 else (free.findIdx? (· == c)).map (x[·]!)

/-- Standard deviation of the residuals (deal effects and coefficients fitted). -/
def residualSd (n : Nat) (t : Normal) (coef : Coefs) : Float :=
  let beta := coef.map (·.getD 0.0)
  let params := (coef.filter (·.isSome)).size - 2
  let ab := t.a.map fun row => (row.zip beta).foldl (fun acc (r, x) => acc + r * x) 0.0
  let quad := (beta.zip ab).foldl (fun acc (x, y) => acc + x * y) 0.0
  let lin := (beta.zip t.b).foldl (fun acc (x, y) => acc + x * y) 0.0
  let rss := max 0.0 (t.yy - 2.0 * lin + quad)
  let dof := t.games - t.deals - params
  if dof == 0 || n == 0 then 0.0 else Float.sqrt (rss / dof.toFloat)

/-- The points model on the deals of every stratum (`strata[s][d]`: the normal equations of deal `d`). -/
def ratePoints (n : Nat) (strata : Array (Array Normal)) (boot seed : Nat) : Option Result := do
  let sum (w : Array (Array Float)) : Normal :=
    (strata.zip w).foldl (init := Normal.zero (2 * n)) fun t (ds, ws) =>
      (ds.zip ws).foldl (init := t) fun t (d, x) => if x == 0.0 then t else t.addScaled d x
  let total := sum (strata.map (·.map fun _ => 1.0))
  let point ← solveNormal n total
  let (components, replicates) := bootstrap n (strata.map (·.size)) point (fun w => solveNormal n (sum w)) boot seed
  return { components, replicates, games := total.games, residualSd := residualSd n total point }

/-! ## The pair ratings of the same games -/

/--
The pair match of `i` and `j` within the games of a deal, as in the tournament:
points per seat-game of `i` minus those of `j` over the six games where one of
them sits alone against two copies of the other; `none` if a game is missing.
-/
def pairDiff (gs : Array GameOut) (i j : Nat) : Option Float := do
  let sel := gs.filter fun g => g.seats.all (fun s => s == i || s == j) &&
    g.seats.contains i && g.seats.contains j
  if sel.size != 6 then none
  let sum (who : Nat) : Int × Nat := sel.foldl (init := (0, 0)) fun (p, c) g =>
    (g.seats.zip g.points).foldl (init := (p, c)) fun (p, c) (s, x) =>
      if s == who then (p + x, c + 1) else (p, c)
  let (pi, ci) := sum i
  let (pj, cj) := sum j
  return Float.ofInt pi / (max 1 ci).toFloat - Float.ofInt pj / (max 1 cj).toFloat

/-- The tournament's strata of pair results, from the games of every deal of every stratum. -/
def pairStrata (members : Array (Array Nat)) (deals : Array (Array (Array GameOut))) :
    Array Rating.Stratum :=
  (members.zip deals).map fun (ms, ds) =>
    let prs := ms.flatMap fun a => (ms.filter (· < a)).filterMap fun b =>
      let diffs := ds.filterMap (pairDiff · a b)
      if diffs.size != ds.size || diffs.isEmpty then none else some (a, b, diffs)
    { deals := ds.size, pairs := prs }

/-! ## Report -/

def ratedJson (r : Option Rating.Rated) : Json :=
  match r with
  | some r => Json.mkObj [("rating", Lean.toJson (round2 r.rating)), ("stderr", Lean.toJson (round2 r.stderr)),
      ("ci_low", Lean.toJson (round2 r.lo)), ("ci_high", Lean.toJson (round2 r.hi))]
  | none => .null

/-- Ratings of the participants from the games of the given strata, in both models. -/
def ratingsJson (s : Settings) (names : Array String) (sts : Array (String × Array Nat))
    (gs : Array GameOut) (seed : Nat) : Json := Id.run do
  let n := names.size
  let gs := gs.filter fun g => sts.any (·.1 == g.stratum)
  let deals := sts.map fun (st, _) =>
    (List.range s.deals).toArray.filterMap fun i =>
      let d := gs.filter fun g => g.stratum == st && g.deal == i
      if d.isEmpty then none else some d
  let pairs := Rating.rate n (pairStrata (sts.map (·.2)) deals) s.boot (seed + 1)
  let played (k : Nat) : Nat := gs.foldl (fun acc g => if g.seats.contains k then acc + 1 else acc) 0
  let rows (r : Result) (extra : Nat → List (String × Json)) : Json :=
    Json.arr ((List.range n).toArray.filterMap fun k =>
      if played k == 0 then none else
      let c := r.components[k]!
      some (Json.mkObj ([("name", Json.str names[k]!), ("games", Lean.toJson (played k)),
        ("overall", ratedJson c.overall), ("declarer", ratedJson c.dec), ("defender", ratedJson c.dfn)] ++
        extra k)))
  let failed := Json.mkObj [("error", Json.str "the model cannot be fitted to these games")]
  let cells := deals.map (·.map dealCells)
  let anyInformative := cells.any (·.any informative)
  let win := if !anyInformative then Json.mkObj [("error", Json.str
      "no informative deals: the declarer won (or lost) every game of every deal")] else
    match rateWin n cells s.boot seed with
    | some r => Json.mkObj [("ratings", rows r fun k => [("self_partner", ratedJson r.components[k]!.self),
          ("pair", ratedJson (pairs[k]?.join))]),
        ("informative_deals", Lean.toJson r.informativeDeals), ("replicates", Lean.toJson r.replicates),
        ("house_self_fixed", Lean.toJson r.houseSelfFixed)]
    | none => Json.mkObj [("error", Json.str
        "no finite estimate: a participant always wins or always loses in these games (too few deals)")]
  let points := match ratePoints n (deals.map (·.map (dealNormal n))) s.boot (seed + 2) with
    | some r => Json.mkObj [("ratings", rows r fun _ => []),
        ("residual_sd", Lean.toJson (round2 r.residualSd)), ("replicates", Lean.toJson r.replicates)]
    | none => failed
  return Json.mkObj [("games", Lean.toJson gs.size),
    ("deals", Lean.toJson (deals.foldl (fun a ds => a + ds.size) 0)), ("win", win), ("points", points)]

/--
The results of a cross-play run: the game types with their participants, the
ratings pooled and by game type, `submissions` (the counters of every
submission, from the harness) and with `records` every game.
-/
def report (s : Settings) (names : Array String) (plans : Array Plan) (gs : Array GameOut)
    (submissions : Array Json := #[]) : Json :=
  let seed := (Tournament.fnv s!"{s.seed}/crossplay/bootstrap").toNat
  let sts := plans.map fun p => (p.name, p.members)
  Json.mkObj ([("kind", Json.str "crossplay"),
    ("config", Json.mkObj [("games", Lean.toJson s.games), ("deals", Lean.toJson s.deals),
      ("seed", Lean.toJson s.seed), ("boot", Lean.toJson s.boot)]),
    ("participants", Lean.toJson names),
    ("strata", Json.mkObj (plans.toList.map fun p => (p.name, Json.mkObj [
      ("participants", Lean.toJson (p.members.map (names[·]!))),
      ("left_out", Lean.toJson (p.leftOut.map (names[·]!)))]))),
    ("submissions", Json.arr submissions),
    ("ratings", ratingsJson s names sts gs seed),
    ("by_game", if sts.size ≤ 1 then Json.mkObj [] else
      Json.mkObj (sts.toList.map fun (st, ms) =>
        (st, ratingsJson s names #[(st, ms)] gs (seed + 3 + (Tournament.fnv st).toNat % 1000000))))] ++
    (if s.records then [("game_records", Json.arr (gs.map (·.json)))] else []))

/-! ## Running -/

/--
Play every deal of every stratum with every lineup of its participants; agents
come from `factory k` for participant `k` (the seat `k` agent of a deal gets the
seed `7 · dealSeed + k`, as in the tournament). The deals are the play league's
deals of the tournament with the same seed. Returns the game types and the games.
-/
def run (s : Settings) (ps : Array Tournament.Participant) (factory : Nat → IO AgentFactory)
    (parallel : Nat) : IO (Array Plan × Array GameOut) := do
  let plans := strata s.games ps
  let items := plans.flatMap fun p => (List.range s.deals).toArray.map fun i => (p, i)
  let done ← IO.mkRef 0
  let res ← Tournament.pool items parallel fun (p, i) => do
    let setup := setupFor p.pattern (Tournament.dealOf s.seed "play" p.name i)
    let seed := Tournament.dealSeed s.seed "play" p.name i
    let mut out : Array GameOut := #[]
    for lu in lineups p.members do
      let mk (k : Nat) : IO Agent := do (← factory lu[k]!) (seed * 7 + k)
      let agents : Vector Agent 3 := #v[← mk 0, ← mk 1, ← mk 2]
      let r ← playSetup agents setup
      out := out.push { stratum := p.name, deal := i, seats := lu, declarer := setup.declarer.val
                        points := r.tournamentPoints }
    let n ← done.modifyGet fun n => (n + 1, n + 1)
    if n % 10 == 0 || n == items.size then
      IO.eprintln s!"  crossplay: {n}/{items.size} deals"
    return out
  return (plans, res.flatten)

/-- The factory of the participants of the play league: the house agent and the entrants. -/
def entrantFactory (ps : Array Tournament.Participant) (entrants : Array Tournament.Entrant) (k : Nat) : IO AgentFactory := do
  let some p := ps[k]? | throw (IO.userError s!"no participant {k}")
  if p.hello.isNone then return houseAgent
  let some e := entrants.find? (·.name == p.name) | throw (IO.userError s!"unknown participant {p.name}")
  let some tally := (e.tallies.find? (·.1 == "play")).map (·.2) | throw (IO.userError "no tally for play")
  return e.factory tally false true

end Skat.League.CrossPlay
