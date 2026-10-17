import Skat.AI.Features

/-!
# Learned inference of hidden card locations

A small network, trained on recorded games, predicts for every card the
observer cannot see whether it is in the next seat's hand, the hand after
that, or the skat. Sampled worlds are weighted by the product of the predicted
probabilities of their card locations (raised to a temperature `alpha`).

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

structure LocationModel where
  layers : Array Layer
deriving Inhabited

instance : Repr LocationModel := ⟨fun m _ => s!"<location model, {m.layers.size} layers>"⟩

namespace LocationModel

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

def parse (b : ByteArray) : Except String LocationModel := do
  let mut layers := #[]
  let mut pos := 0
  while pos < b.size do
    let (rows, cols, weights, p) ← readMatrix b pos
    let (_, bcols, bias, p) ← readMatrix b p
    if bcols != cols then throw "bias does not match the layer"
    layers := layers.push { inputs := rows, outputs := cols, weights, bias }
    pos := p
  return { layers }

initialize cache : IO.Ref (Array (String × LocationModel)) ← IO.mkRef #[]

/-- Load a weights file, once per path. -/
def load (path : String) : IO LocationModel := do
  if let some (_, m) := (← cache.get).find? (·.1 == path) then return m
  let m ← IO.ofExcept (parse (← IO.FS.readBinFile path))
  cache.modify (·.push (path, m))
  return m

/-- Apply the network; rectified linear units on all but the last layer. -/
def forward (m : LocationModel) (x : FloatArray) : FloatArray := Id.run do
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

end LocationModel

private def bidEdges : Array Nat := #[1, 19, 21, 25, 31, 37, 49, 61, 100]

/-- Network inputs of an encoded view (see `encodeView`). -/
def modelInputs (w : Array UInt32) : FloatArray := Id.run do
  let mut x := FloatArray.emptyWithCapacity 479
  for k in [0:13] do
    for i in [0:32] do
      x := x.push (if (w[k]! >>> i.toUInt32) &&& 1 != 0 then 1.0 else 0.0)
  let info := w[13]!.toNat
  let onehot (x : FloatArray) (v n : Nat) : FloatArray := Id.run do
    let mut x := x
    for i in [0:n] do x := x.push (if i == min v (n - 1) then 1.0 else 0.0)
    return x
  x := onehot x (info &&& 7) 6
  for i in [3:7] do x := x.push (if (info >>> i) &&& 1 != 0 then 1.0 else 0.0)
  x := onehot x ((info >>> 8) &&& 3) 3
  x := onehot x ((info >>> 10) &&& 3) 3
  x := onehot x ((info >>> 12) &&& 15) 11
  x := onehot x ((info >>> 16) &&& 3) 3
  let bids := w[14]!.toNat
  for k in [0:3] do
    let b := (bids >>> (9 * k)) &&& 511
    x := onehot x (bidEdges.foldl (fun n e => if b ≥ e then n + 1 else n) 0) 10
    x := x.push (b.toFloat / 100.0)
  return x

/--
Predicted probabilities that each card is in relative place 0 (next seat), 1 (the seat after
that) or 2 (skat), indexed by place * 32 + canonical card; zero where a card cannot be.
-/
def locationProbs (m : LocationModel) (v : PlayView) : FloatArray := Id.run do
  let w := encodeView v
  let z := m.forward (modelInputs w)
  let decl := (w[13]!.toNat >>> 8) &&& 3
  let allowed (p c : Nat) : Bool :=
    if p == 2 then w[10]! == 0
    else
      let bit (x : UInt32) := (x >>> c.toUInt32) &&& 1 != 0
      !bit w[8 + p]! && CardSet.size ⟨w[2 + p]!⟩ < 10 && !(w[11]! != 0 && decl == p + 1)
  let mut probs := FloatArray.mk (Array.replicate 96 0.0)
  for c in [0:32] do
    let mut top := -1.0e30
    for p in [0:3] do
      if allowed p c then top := max top z[p * 32 + c]!
    let mut total := 0.0
    for p in [0:3] do
      if allowed p c then
        let e := Float.exp (z[p * 32 + c]! - top)
        probs := probs.set! (p * 32 + c) e
        total := total + e
    if total > 0.0 then
      for p in [0:3] do probs := probs.set! (p * 32 + c) (probs[p * 32 + c]! / total)
  return probs

/-- Log weight of a world: sum over the hidden cards of the log probability of their place. -/
def modelLogWeight (v : PlayView) (probs : FloatArray) (alpha : Float) (w : World) : Float :=
  Id.run do
  let canon := canonical v.contract.kind
  let places := #[w.hands[v.seat + 1], w.hands[v.seat + 2], w.skat]
  let known := (v.skat.getD ∅) ∪ (if v.seat == v.declarer then ∅ else v.openHand.getD ∅)
  let mut total := 0.0
  for p in [0:3] do
    for c in canon (places[p]!.diff known) do
      total := total + Float.log (max 1.0e-6 probs[p * 32 + c.idx.toNat]!)
  return alpha * total

end Skat.AI