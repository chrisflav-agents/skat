import Skat.Rng

/-!
# Ratings from duplicate results

A tournament plays every pair of participants (the house agent and the
submissions of a league) against each other in duplicate matches. For a pair
`(i, j)` and a deal `k`, `d` is the Seeger-Fabian points per seat-game of `i`
minus those of `j`, over all six seatings of the deal.

**Model.** `d = r i - r j + ε` with independent zero-mean noise: the
score-difference analogue of Bradley-Terry (Thurstone-Mosteller with the score
difference observed instead of only its sign). The ratings `r` minimise the
sum of squared residuals over every observed deal, with the house agent fixed
at `r 0 = 0`; a rating is then in points per seat-game better than the house
agent. With the house agent as the only opponent, the rating is exactly the
mean difference against it.

**Uncertainty.** A seeded bootstrap over deals: the deals of each stratum
(game type of the play league, or all deals of the bidding and full leagues)
are resampled with replacement, the same deals for every pair (pairs share
deals, so their results are correlated, and resampling whole deals keeps
that), and the ratings are fitted again. The standard error is the standard
deviation of the replicates, the 95% interval their 2.5% and 97.5%
percentiles (nearest rank). Everything depends on the data and the seed only.
-/

namespace Skat.League.Rating

/-- Results of the pairs on the deals of one stratum. -/
structure Stratum where
  /-- Deals of the stratum. -/
  deals : Nat
  /-- `(i, j, diffs)`: per deal, `i` minus `j`; `diffs.size == deals`. -/
  pairs : Array (Nat × Nat × Array Float)
deriving Inhabited

/-- The sufficient statistics of a pair: deals and mean difference. -/
structure PairMean where
  i : Nat
  j : Nat
  n : Nat
  mean : Float
deriving Inhabited, Repr

def mean (xs : Array Float) : Float := xs.foldl (· + ·) 0.0 / (max 1 xs.size).toFloat

/-- Sample standard deviation (0 for fewer than two values). -/
def stdDev (xs : Array Float) : Float :=
  if xs.size < 2 then 0.0 else
  let m := mean xs
  Float.sqrt (xs.foldl (fun acc x => acc + (x - m) * (x - m)) 0.0 / (xs.size - 1).toFloat)

/-- Standard error of the mean. -/
def stdError (xs : Array Float) : Float := stdDev xs / Float.sqrt (max 1 xs.size).toFloat

/--
Solve `a x = b` by Gaussian elimination with partial pivoting; `none` if `a`
is (numerically) singular.
-/
def solve (a : Array (Array Float)) (b : Array Float) : Option (Array Float) := Id.run do
  let n := b.size
  let mut m := (a.zip b).map fun (row, v) => row.push v
  for col in [0:n] do
    let mut piv := col
    for r in [col+1:n] do
      if m[r]![col]!.abs > m[piv]![col]!.abs then piv := r
    if m[piv]![col]!.abs < 1e-12 then return none
    m := m.swapIfInBounds col piv
    let p := m[col]!
    for r in [0:n] do
      if r == col then continue
      let f := m[r]![col]! / p[col]!
      if f == 0.0 then continue
      m := m.modify r fun row => (row.zip p).map fun (x, y) => x - f * y
  return some ((List.range n).toArray.map fun k => m[k]![n]! / m[k]![k]!)

/-- The participants connected to participant 0 by pairs with at least one deal. -/
def connected (m : Nat) (pairs : Array PairMean) : Array Bool := Id.run do
  let mut seen := (Array.replicate m false).set! 0 true
  let mut changed := true
  while changed do
    changed := false
    for p in pairs do
      if p.n == 0 then continue
      if seen[p.i]! != seen[p.j]! then
        seen := (seen.set! p.i true).set! p.j true
        changed := true
  return seen

/--
Least-squares ratings of `m` participants from pair means weighted by their
deals, participant 0 fixed at 0. Participants without a path of pairs to
participant 0 get `none`.
-/
def fit (m : Nat) (pairs : Array PairMean) : Array (Option Float) := Id.run do
  if m == 0 then return #[]
  let conn := connected m pairs
  -- unknowns: the connected participants except 0
  let idx := (List.range m).toArray.filter fun k => k != 0 && conn[k]!
  let pos (k : Nat) : Option Nat := idx.findIdx? (· == k)
  let size := idx.size
  let mut a := Array.replicate size (Array.replicate size 0.0)
  let mut b := Array.replicate size 0.0
  for p in pairs do
    if p.n == 0 || p.i == p.j then continue
    let w := p.n.toFloat
    -- w (r i - r j - mean)^2: gradient rows of i and j
    for (k, s) in [(p.i, 1.0), (p.j, -1.0)] do
      let some row := pos k | continue
      b := b.modify row (· + s * w * p.mean)
      for (l, t) in [(p.i, 1.0), (p.j, -1.0)] do
        let some c := pos l | continue
        a := a.modify row fun r => r.modify c (· + s * t * w)
  let x := (solve a b).getD (Array.replicate size 0.0)
  return (List.range m).toArray.map fun k =>
    if k == 0 then some 0.0
    else match pos k with
      | some r => some x[r]!
      | none => none

/-- The pair means of the strata, one per pair (pairs of several strata pooled). -/
def pairMeans (strata : Array Stratum) : Array PairMean := Id.run do
  let mut out : Array (Nat × Nat × Nat × Float) := #[]
  for s in strata do
    for (i, j, ds) in s.pairs do
      let sum := ds.foldl (· + ·) 0.0
      out := match out.findIdx? fun (a, b, _, _) => a == i && b == j with
        | some k => out.modify k fun (a, b, n, t) => (a, b, n + ds.size, t + sum)
        | none => out.push (i, j, ds.size, sum)
  return out.map fun (i, j, n, t) => { i, j, n, mean := t / (max 1 n).toFloat }

/-- The `q`-quantile (nearest rank) of a sorted array. -/
def quantile (xs : Array Float) (q : Float) : Float :=
  if xs.isEmpty then 0.0
  else
    let k := (q * xs.size.toFloat).ceil.toUInt64.toNat
    xs[(min xs.size (max 1 k)) - 1]!

/-- A rating with its uncertainty. -/
structure Rated where
  rating : Float
  stderr : Float
  lo : Float
  hi : Float
deriving Inhabited, Repr

/-- Resample the deals of every stratum (the same deals for all its pairs). -/
def resample (strata : Array Stratum) (g : Rng) : Array Stratum × Rng := Id.run do
  let mut g := g
  let mut out := #[]
  for s in strata do
    let mut picks := #[]
    for _ in [0:s.deals] do
      let (k, g') := g.below (max 1 s.deals)
      g := g'
      picks := picks.push k
    out := out.push { s with pairs := s.pairs.map fun (i, j, ds) => (i, j, picks.map (ds[·]!)) }
  return (out, g)

/--
Ratings of `m` participants (0 is the reference) with bootstrap standard errors
and 95% intervals from `boot` replicates, seeded by `seed`.
-/
def rate (m : Nat) (strata : Array Stratum) (boot seed : Nat) : Array (Option Rated) := Id.run do
  let point := fit m (pairMeans strata)
  let mut reps : Array (Array Float) := Array.replicate m #[]
  let mut g := Rng.ofSeed seed
  for _ in [0:boot] do
    let (s, g') := resample strata g
    g := g'
    let r := fit m (pairMeans s)
    for k in [0:m] do
      if let some x := r[k]! then reps := reps.modify k (·.push x)
  return (List.range m).toArray.map fun k => (point[k]!).map fun x =>
    let xs := reps[k]!.qsort (· < ·)
    if xs.isEmpty then { rating := x, stderr := 0.0, lo := x, hi := x }
    else { rating := x, stderr := stdDev xs, lo := quantile xs 0.025, hi := quantile xs 0.975 }

/-! ## How many deals -/

/--
Deals for a target standard error of a pair's mean difference: `(sd / target)²`,
rounded up and clamped to `[lo, hi]`.
-/
def dealsFor (sd target : Float) (lo hi : Nat) : Nat :=
  if target ≤ 0.0 || sd ≤ 0.0 then lo
  else
    let n := ((sd / target) * (sd / target)).ceil
    let n := if n > hi.toFloat then hi else n.toUInt64.toNat
    max lo (min hi n)

/-- Median of the gaps between neighbouring ratings (0 for fewer than two). -/
def typicalGap (ratings : Array Float) : Float :=
  let xs := ratings.qsort (· < ·)
  let gaps := ((List.range (xs.size - 1)).toArray.map fun k => xs[k+1]! - xs[k]!).qsort (· < ·)
  if gaps.isEmpty then 0.0
  else if gaps.size % 2 == 1 then gaps[gaps.size / 2]!
  else (gaps[gaps.size / 2 - 1]! + gaps[gaps.size / 2]!) / 2.0

end Skat.League.Rating
