/-!
# Random numbers

A small, fast SplitMix64 generator. The core library's `StdGen` works on `Nat`,
which is far too slow for sampling thousands of card distributions per move.
-/

namespace Skat

/-- SplitMix64 pseudo random number generator. -/
structure Rng where
  state : UInt64
deriving Inhabited, Repr

namespace Rng

def ofSeed (seed : Nat) : Rng := ⟨UInt64.ofNat seed ^^^ 0x853C49E6748FEA9B⟩

/-- Return the next 64 random bits. -/
@[inline] def next (g : Rng) : UInt64 × Rng :=
  let s := g.state + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

/-- A uniformly distributed number in `[0, n)`. Requires `n > 0`. -/
@[inline] def below (g : Rng) (n : Nat) : Nat × Rng :=
  let (x, g) := g.next
  ((x >>> 11).toNat % n, g)

/-- A uniformly distributed float in `[0, 1)`. -/
@[inline] def unit (g : Rng) : Float × Rng :=
  let (x, g) := g.next
  ((x >>> 11).toFloat / 9007199254740992.0, g)

/-- Split off an independent generator, e.g. for a parallel task. -/
def split (g : Rng) : Rng × Rng :=
  let (a, g) := g.next
  (⟨a ^^^ 0x6A09E667F3BCC909⟩, g)

/-- Fisher-Yates shuffle. -/
def shuffle {α : Type} (g : Rng) (xs : Array α) : Array α × Rng := Id.run do
  let mut xs := xs
  let mut g := g
  let n := xs.size
  for k in [0:n] do
    let i := n - 1 - k
    let (j, g') := g.below (i + 1)
    g := g'
    xs := xs.swapIfInBounds i j
  return (xs, g)

end Rng

end Skat