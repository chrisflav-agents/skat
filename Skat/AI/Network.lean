/-!
# Small neural networks

Fully connected networks with rectified linear units, trained outside Lean
(see `scripts/`) and evaluated here.

Weights file: for every layer the weight matrix (inputs × outputs) and then the
bias, each as two little-endian `UInt32` dimensions followed by the entries as
little-endian `Float64`s, row-major.
-/

namespace Skat.AI

structure Layer where
  inputs : Nat
  outputs : Nat
  weights : FloatArray
  bias : FloatArray
deriving Inhabited

structure Network where
  layers : Array Layer
deriving Inhabited

instance : Repr Network := ⟨fun m _ => s!"<network, {m.layers.size} layers>"⟩

namespace Network

/-- Little-endian unsigned integer of `n` bytes at `pos`. -/
private def readLE (b : ByteArray) (pos n : Nat) : UInt64 := Id.run do
  let mut x : UInt64 := 0
  for k in [0:n] do
    x := x ||| ((b.get! (pos + k)).toUInt64 <<< (8 * k).toUInt64)
  return x

private def readMatrix (b : ByteArray) (pos : Nat) :
    Except String (Nat × Nat × FloatArray × Nat) := do
  if pos + 8 > b.size then throw "truncated weights file"
  let rows := (readLE b pos 4).toNat
  let cols := (readLE b (pos + 4) 4).toNat
  let n := rows * cols
  let start := pos + 8
  if start + 8 * n > b.size then throw "truncated weights file"
  let mut a := FloatArray.emptyWithCapacity n
  for i in [0:n] do
    a := a.push (Float.ofBits (readLE b (start + 8 * i) 8))
  return (rows, cols, a, start + 8 * n)

def parse (b : ByteArray) : Except String Network := do
  let mut layers := #[]
  let mut pos := 0
  while pos < b.size do
    let (rows, cols, weights, p) ← readMatrix b pos
    let (_, bcols, bias, p) ← readMatrix b p
    if bcols != cols then throw "bias does not match the layer"
    layers := layers.push { inputs := rows, outputs := cols, weights, bias }
    pos := p
  return { layers }

initialize cache : IO.Ref (Array (String × Network)) ← IO.mkRef #[]

/-- Load a weights file, once per path. -/
def load (path : String) : IO Network := do
  if let some (_, m) := (← cache.get).find? (·.1 == path) then return m
  let m ← IO.ofExcept (parse (← IO.FS.readBinFile path))
  cache.modify (·.push (path, m))
  return m

/-- Apply the network; rectified linear units on all but the last layer. -/
def forward (m : Network) (x : FloatArray) : FloatArray := Id.run do
  let mut x := x
  for li in [0:m.layers.size] do
    let l := m.layers[li]!
    let mut y := l.bias
    for i in [0:l.inputs] do
      let xi := x[i]!
      if xi == 0.0 then continue
      let row := i * l.outputs
      for j in [0:l.outputs] do
        y := y.set! j (y[j]! + xi * l.weights[row + j]!)
    if li + 1 < m.layers.size then
      for j in [0:l.outputs] do
        if y[j]! < 0.0 then y := y.set! j 0.0
    x := y
  return x

end Network

/-- Append a one-hot encoding of `v` (capped at `n - 1`) with `n` entries. -/
def pushOneHot (x : FloatArray) (v n : Nat) : FloatArray := Id.run do
  let mut x := x
  for i in [0:n] do x := x.push (if i == min v (n - 1) then 1.0 else 0.0)
  return x

/-- Bid value buckets of the network inputs. -/
def bidEdges : Array Nat := #[1, 19, 21, 25, 31, 37, 49, 61, 100]

/-- Append a bid value as a bucket one-hot (10 entries) and the value / 100. -/
def pushBid (x : FloatArray) (b : Nat) : FloatArray :=
  (pushOneHot x (bidEdges.foldl (fun n e => if b ≥ e then n + 1 else n) 0) 10).push
    (b.toFloat / 100.0)

end Skat.AI