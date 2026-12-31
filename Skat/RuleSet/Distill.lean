import Skat.RuleSet.Bits
import Skat.RuleSet.Eval

/-!
# Distillation: a rule set that imitates an engine

The behavioural complexity of an engine (`docs/rules.md`, *Behavioural complexity*)
is measured by imitating its decisions with rule sets of increasing size. This
file is the pure part: given the decisions of an engine (samples of one section
of the rule language: `game`, `hand`, `discard` or `play`), it grows decision
trees over a fixed list of conditions and actions of the rule language,
translates every tree into a rule list (a decision list) and measures

* its bits, with the code of `Skat.RuleSet.bits`, so that the figure is
  comparable with the exact bits of a rule set;
* its agreement with the engine: the share of the samples where the rule list,
  as the interpreter runs it (falling through included), decides as the engine
  did, on the training deals and on held-out deals: those of the validation,
  which choose the rule list of a level, and those of the test, which report
  its agreement without the optimism of the choice.

A tree is grown best first: a leaf takes the action that agrees on most of its
training rows, and the split that gains most agreement is made next, one leaf
at a time up to `Config.maxLeaves`. The tree with its tests `t` translates into
an ordered list: for a node `t ? yes : no` the rules of `yes` (with `t` added to
their conditions) come before those of `no`, so every leaf is one rule whose
condition is the conjunction of the tests answered yes on its path, and the
last leaf (all tests answered no) is the default. Then rules, and conditions
of rules, that do not help on the training rows are dropped.

Everything is deterministic: ties go to the first condition or action of the
lists below, which come in order of their bits.
-/

namespace Skat.RuleSet.Distill

/-! ## Sets of rows -/

@[inline] def popCount64 (x : UInt64) : Nat :=
  let x : UInt64 := x - ((x >>> (1 : UInt64)) &&& (0x5555555555555555 : UInt64))
  let x : UInt64 := (x &&& (0x3333333333333333 : UInt64)) + ((x >>> (2 : UInt64)) &&& (0x3333333333333333 : UInt64))
  let x : UInt64 := (x + (x >>> (4 : UInt64))) &&& (0x0F0F0F0F0F0F0F0F : UInt64)
  ((x * (0x0101010101010101 : UInt64)) >>> (56 : UInt64)).toNat

/-- A set of rows, one bit per row. -/
structure Rows where
  words : Array UInt64
deriving Inhabited, BEq

namespace Rows

def ofFn (n : Nat) (f : Nat → Bool) : Rows := Id.run do
  let mut w := Array.replicate ((n + 63) / 64) (0 : UInt64)
  for i in [0:n] do
    if f i then w := w.modify (i / 64) (· ||| ((1 : UInt64) <<< (i % 64).toUInt64))
  return ⟨w⟩

@[inline] def get (r : Rows) (i : Nat) : Bool := ((r.words[i / 64]!) >>> (i % 64).toUInt64) &&& 1 != 0

def and (a b : Rows) : Rows := Id.run do
  let mut w := a.words
  for i in [0:w.size] do w := w.set! i (w[i]! &&& b.words[i]!)
  return ⟨w⟩

def andNot (a b : Rows) : Rows := Id.run do
  let mut w := a.words
  for i in [0:w.size] do w := w.set! i (w[i]! &&& ~~~b.words[i]!)
  return ⟨w⟩

def count (r : Rows) : Nat := r.words.foldl (fun n w => n + popCount64 w) 0

def or (a b : Rows) : Rows := Id.run do
  let mut w := a.words
  for i in [0:w.size] do w := w.set! i (w[i]! ||| b.words[i]!)
  return ⟨w⟩

/-- The rows of `a` and `c` but not `b`, counted. -/
def countAndNotAnd (a b c : Rows) : Nat := Id.run do
  let mut n := 0
  for i in [0:a.words.size] do n := n + popCount64 (a.words[i]! &&& ~~~b.words[i]! &&& c.words[i]!)
  return n

/-- The rows of both, counted. -/
def countAnd (a b : Rows) : Nat := Id.run do
  let mut n := 0
  for i in [0:a.words.size] do n := n + popCount64 (a.words[i]! &&& b.words[i]!)
  return n

/-- The rows, in order. -/
def toArray (r : Rows) : Array Nat := Id.run do
  let mut out := #[]
  for k in [0:r.words.size] do
    let mut w := r.words[k]!
    let mut i := 0
    while w != 0 do
      if w &&& 1 != 0 then out := out.push (64 * k + i)
      w := w >>> 1
      i := i + 1
  return out

end Rows

/-! ## Problems -/

/--
A learning problem of one section of the rule language. Its rows are contexts
of decisions (a sample of the engine has one row, a discard thirteen: the
twelve cards, and the eleven left after each card); conditions and actions
are expressions of the rule language, evaluated on every row in advance.
-/
structure Problem (α : Type) where
  rows : Nat
  conds : Array Cond
  actions : Array α
  /-- The bits of an action in the code of the rule language. -/
  actionBits : α → Nat
  /-- Per condition: the rows where it holds. -/
  holds : Array Rows
  /-- Per action: the rows where it does not fall through. -/
  legal : Array Rows
  /-- Per action: the training rows where it does not fall through and agrees with the engine. -/
  ok : Array Rows
  /-- The training rows where the last resort agrees with the engine. -/
  okLast : Rows
  /-- The training rows to learn from. -/
  learn : Rows
  samples : Nat
  /-- Which samples are of held-out deals. -/
  heldOut : Array Bool
  /-- Which held-out samples are of the test (the others validate). -/
  test : Array Bool := #[]
  /-- The kinds of decisions (the `game` rules: bids and holds, and declarations), and the kind
  of every sample: every kind must reach an agreement level. -/
  kinds : Array String := #["decision"]
  kindOf : Array Nat := #[]
  /-- Does sample `i` agree, given the action decided on every row (`none`: the rules fell
  through, and the last resort decided)? -/
  agree : Array (Option Nat) → Nat → Bool

instance {α : Type} [Inhabited α] : Inhabited (Problem α) :=
  ⟨{ rows := 0, conds := #[], actions := #[], actionBits := fun _ => 0, holds := #[], legal := #[],
     ok := #[], okLast := ⟨#[]⟩, learn := ⟨#[]⟩, samples := 0, heldOut := #[], agree := fun _ _ => false }⟩

/-- A rule list over the conditions and actions of a problem: rules (the conditions of a
conjunction, the action) and the default. -/
structure DList where
  rules : Array (Array Nat × Nat) := #[]
  default : Nat
deriving Inhabited, BEq, Repr

/-- The action every row gets from a rule list, as the interpreter decides: the first rule whose
conditions all hold and whose action does not fall through, else the default if it does not. -/
def decisions {α : Type} (p : Problem α) (l : DList) : Array (Option Nat) := Id.run do
  let mut out : Array (Option Nat) := Array.replicate p.rows none
  let mut left : Rows := Rows.ofFn p.rows fun _ => true
  for (cs, a) in l.rules.push (#[], l.default) do
    let mut fire := left.and p.legal[a]!
    for c in cs do fire := fire.and p.holds[c]!
    for i in fire.toArray do out := out.set! i (some a)
    left := left.andNot fire
  return out

/-- Per kind of decision: samples, on the training deals and on the held-out deals of the
validation and of the test. -/
structure Counts where
  train : Array Nat
  valid : Array Nat
  test : Array Nat
deriving Inhabited, BEq, Repr

/-- The samples of the training deals. -/
def Counts.total (c : Counts) : Nat := c.train.foldl (· + ·) 0

/-- The samples of all deals. -/
def Counts.all (c : Counts) : Nat := c.total + c.valid.foldl (· + ·) 0 + c.test.foldl (· + ·) 0

private def countBy {α : Type} (p : Problem α) (f : Nat → Bool) : Counts := Id.run do
  let mut tr := Array.replicate p.kinds.size 0
  let mut va := Array.replicate p.kinds.size 0
  let mut te := Array.replicate p.kinds.size 0
  for i in [0:p.samples] do
    if f i then
      let k := p.kindOf[i]?.getD 0
      if !p.heldOut[i]! then tr := tr.modify k (· + 1)
      else if p.test[i]?.getD false then te := te.modify k (· + 1)
      else va := va.modify k (· + 1)
  return { train := tr, valid := va, test := te }

/-- Agreeing samples per kind, on the training deals and on the held-out deals. -/
def score {α : Type} (p : Problem α) (decided : Array (Option Nat)) : Counts :=
  countBy p (p.agree decided)

/-- The samples per kind, of the training and of the held-out deals. -/
def sizes {α : Type} (p : Problem α) : Counts := countBy p fun _ => true

/-- The held-out deals an agreement is measured on: those of the validation (which choose a
rule list) or those of the test (which report it). -/
inductive Split where
  | valid
  | test
deriving BEq, Inhabited

def Counts.on (c : Counts) : Split → Array Nat
  | .valid => c.valid
  | .test => c.test

/-- The agreeing samples and the samples of each kind on the held-out deals of `on`; for a kind
without such samples, on the validation deals (for the test), else on the training deals
(`none`: no samples of the kind). -/
def ratios {α : Type} (p : Problem α) (agreeing : Counts) (on : Split := .valid) : Array (Option (Nat × Nat)) :=
  let n := sizes p
  (List.range p.kinds.size).toArray.map fun k =>
    if (n.on on)[k]! > 0 then some ((agreeing.on on)[k]!, (n.on on)[k]!)
    else if n.valid[k]! > 0 then some (agreeing.valid[k]!, n.valid[k]!)
    else if n.train[k]! > 0 then some (agreeing.train[k]!, n.train[k]!)
    else none

/-- The share of agreeing samples of each kind (`ratios`). -/
def shares {α : Type} (p : Problem α) (agreeing : Counts) (on : Split := .valid) : Array (Option Float) :=
  (ratios p agreeing on).map (·.map fun (a, n) => a.toFloat / n.toFloat)

/-- The agreement of a rule list: the lowest share of its kinds (1 without samples). -/
def agreementOf {α : Type} (p : Problem α) (agreeing : Counts) (on : Split := .valid) : Float :=
  (shares p agreeing on).foldl (fun m x => match x with | some a => min m a | none => m) 1.0

/-- The 95% Wilson interval of `a` agreeing out of `n`. -/
def wilson (a n : Nat) : Float × Float :=
  if n == 0 then (0.0, 1.0) else
  let z := 1.96
  let (nf, ph) := (n.toFloat, a.toFloat / n.toFloat)
  let d := 1.0 + z * z / nf
  let c := (ph + z * z / (2.0 * nf)) / d
  let h := z * Float.sqrt (ph * (1.0 - ph) / nf + z * z / (4.0 * nf * nf)) / d
  (max 0.0 (c - h), min 1.0 (c + h))

/-- The 95% interval of the agreement of a rule list on `on`: the lowest of the bounds of its
kinds (the agreement is their lowest share); `none` without samples of any kind (a section the
engine never decided), where there is no agreement to bound. -/
def intervalOf {α : Type} (p : Problem α) (agreeing : Counts) (on : Split := .test) : Option (Float × Float) :=
  (ratios p agreeing on).foldl (fun acc x => match x with
    | some (a, n) =>
      let (l, h) := wilson a n
      some (match acc with | some (lo, hi) => (min lo l, min hi h) | none => (l, h))
    | none => acc) none

/-- The lowest share of a kind of decision on the training deals (1 without samples). -/
def weakestTrainShare {α : Type} (p : Problem α) (agreeing : Counts) : Float := Id.run do
  let n := sizes p
  let mut m := 1.0
  for k in [0:p.kinds.size] do
    if n.train[k]! > 0 then m := min m (agreeing.train[k]!.toFloat / n.train[k]!.toFloat)
  return m

/-- The share of agreeing samples of the training deals (all kinds). -/
def trainShareOf {α : Type} (p : Problem α) (agreeing : Counts) : Float :=
  let n := (sizes p).total
  if n == 0 then 1.0 else agreeing.total.toFloat / n.toFloat

def condOf (cs : Array Cond) (ix : Array Nat) : Cond :=
  match ix.toList.map (cs[·]!) with
  | [c] => c
  | xs => .and xs

/-- The rule list of the rule language. -/
def DList.toRules {α : Type} [Inhabited α] (p : Problem α) (l : DList) : RuleList α :=
  { rules := l.rules.map fun (cs, a) => (condOf p.conds cs, p.actions[a]!), default := p.actions[l.default]! }

def DList.bits {α : Type} [Inhabited α] (p : Problem α) (l : DList) : Nat :=
  (l.toRules p).bits p.actionBits

/-! ## Trees -/

inductive Node where
  | leaf (action : Nat)
  | split (cond yes no : Nat)
deriving Inhabited, BEq, Repr

/-- The rule list of a tree (nodes, the root first): the rules of the `yes` side of a node
before those of its `no` side, the last leaf the default. -/
def treeList (nodes : Array Node) : DList := Id.run do
  -- depth first, `yes` first, with the conditions answered yes so far
  let mut stack : List (Nat × Array Nat) := [(0, #[])]
  let mut rules : Array (Array Nat × Nat) := #[]
  let mut fuel := 2 * nodes.size + 2
  while fuel > 0 do
    fuel := fuel - 1
    match stack with
    | [] => break
    | (i, path) :: rest =>
      stack := rest
      match nodes[i]! with
      | .leaf a => rules := rules.push (path, a)
      | .split c y n => stack := (y, path.push c) :: (n, path) :: stack
  match rules.back? with
  | some (_, a) => return { rules := rules.pop, default := a }
  | none => return { default := 0 }

/-
Leaves are scored as the rule list decides: an action agrees on a row where it
does not fall through and agrees, and where it falls through, the rows go on to
later rules. For a leaf, they are taken to reach the default (the last leaf),
and where that falls through too, the last resort. So a rule like
`(when last (richest (and legal beats)))` gains as a whole, although alone it
cannot play a card on every row where it holds.
-/

/-- Per action: the training rows where it agrees as a default, falling through to the last
resort. -/
def fallbacks {α : Type} (p : Problem α) : Array Rows :=
  (List.range p.actions.size).toArray.map fun a =>
    p.ok[a]!.or ((p.learn.andNot p.legal[a]!).and p.okLast)

/-- The training rows of `rows` where action `a` agrees, with default `d` (`fb`: `fallbacks`). -/
def agreeingWith {α : Type} (p : Problem α) (fb : Array Rows) (rows : Rows) (a d : Nat) : Nat :=
  if a == d then rows.countAnd fb[d]! else rows.countAnd p.ok[a]! + rows.countAndNotAnd p.legal[a]! fb[d]!

/-- The action of a leaf with the most agreeing rows (ties: the first), with default `d`; for the
default itself (`d = none`) the action that agrees most as a default. -/
def bestAction {α : Type} (p : Problem α) (fb : Array Rows) (rows : Rows) (d : Option Nat) : Nat × Nat := Id.run do
  let mut best := (0, 0)
  let mut first := true
  for a in [0:p.actions.size] do
    let n := agreeingWith p fb rows a (d.getD a)
    if first || n > best.2 then best := (a, n)
    first := false
  return best

structure Leaf where
  node : Nat
  rows : Rows
  /-- The last leaf: its action is the default. -/
  isDefault : Bool
  action : Nat
  agreeing : Nat
  /-- The best split: condition, gain and the two leaves' actions. -/
  split : Option (Nat × Nat × (Nat × Nat) × (Nat × Nat)) := none
deriving Inhabited

/-- The split of `rows` that gains most agreement, if one gains any; each side keeps at least
`minRows` rows. For the default leaf the `no` side becomes the default. -/
def bestSplit {α : Type} (p : Problem α) (fb : Array Rows) (rows : Rows) (isDefault : Bool) (d : Nat)
    (agreeing minRows : Nat) : Option (Nat × Nat × (Nat × Nat) × (Nat × Nat)) := Id.run do
  let n := rows.count
  let mut best : Option (Nat × Nat × (Nat × Nat) × (Nat × Nat)) := none
  for c in [0:p.conds.size] do
    let yes := rows.and p.holds[c]!
    let ny := yes.count
    if ny < minRows || n - ny < minRows then continue
    let no := rows.andNot p.holds[c]!
    let bn := bestAction p fb no (if isDefault then none else some d)
    let by_ := bestAction p fb yes (some (if isDefault then bn.1 else d))
    let gain := by_.2 + bn.2 - agreeing
    if by_.2 + bn.2 > agreeing && best.all (fun (_, g, _) => gain > g) then
      best := some (c, gain, by_, bn)
  return best

structure Config where
  /-- The most leaves (rules) of a tree. -/
  maxLeaves : Nat := 32
  /-- The fewest training rows on each side of a split. -/
  minRows : Nat := 2
deriving Inhabited, Repr

/-- The trees grown best first: with 1, 2, ... leaves, up to `maxLeaves` or until no split gains. -/
def grow {α : Type} (p : Problem α) (cfg : Config) : Array (Array Node) := Id.run do
  let fb := fallbacks p
  let leafOf (node : Nat) (rows : Rows) (isDefault : Bool) (d : Nat) (act : Nat × Nat) : Leaf :=
    { node, rows, isDefault, action := act.1, agreeing := act.2
      split := bestSplit p fb rows isDefault d act.2 cfg.minRows }
  let root := bestAction p fb p.learn none
  let mut d := root.1
  let mut nodes : Array Node := #[.leaf root.1]
  let mut leaves : Array Leaf := #[leafOf 0 p.learn true d root]
  let mut out := #[nodes]
  while out.size < cfg.maxLeaves do
    -- the leaf whose split gains most (ties: the first)
    let mut pick : Option (Nat × Nat) := none
    for i in [0:leaves.size] do
      if let some (_, g, _) := leaves[i]!.split then
        if pick.all (fun (_, h) => g > h) then pick := some (i, g)
    let some (i, _) := pick | break
    let lf := leaves[i]!
    let some (c, _, (ay, ky), (an, kn)) := lf.split | break
    let yesRows := lf.rows.and p.holds[c]!
    let noRows := lf.rows.andNot p.holds[c]!
    let (y, n) := (nodes.size, nodes.size + 1)
    nodes := (nodes.set! lf.node (.split c y n)).push (.leaf ay) |>.push (.leaf an)
    let d' := if lf.isDefault then an else d
    let rest := leaves.eraseIdx! i
    -- a new default: every other leaf now falls through to it
    let rest := if d' == d then rest else rest.map fun l =>
      leafOf l.node l.rows false d' (bestAction p fb l.rows (some d'))
    leaves := rest.push (leafOf y yesRows false d' (ay, ky)) |>.push (leafOf n noRows lf.isDefault d' (an, kn))
    d := d'
    out := out.push nodes
  return out

/-- Drop rules, then conditions of rules, that do not lower the agreement on the training
deals (first to last), neither the share of all decisions nor that of the weakest kind (for
the `game` rules: bids and holds, or declarations), as long as that drops anything (dropping
a condition can make a later rule useless). -/
def prune {α : Type} [Inhabited α] (p : Problem α) (l : DList) : DList := Id.run do
  let train (l : DList) : Nat × Float :=
    let c := score p (decisions p l)
    (c.total, weakestTrainShare p c)
  let notWorse (s b : Nat × Float) : Bool := s.1 ≥ b.1 && s.2 + 1.0e-9 ≥ b.2
  let size (l : DList) : Nat := l.rules.foldl (fun n (cs, _) => n + 1 + cs.size) 0
  let mut l := l
  let mut best := train l
  -- every pass drops a rule or a condition, or is the last
  for _ in [0:size l + 1] do
    let before := size l
    let mut i := 0
    while i < l.rules.size do
      let cand := { l with rules := l.rules.eraseIdx! i }
      let s := train cand
      if notWorse s best then
        l := cand
        best := s
      else i := i + 1
    for r in [0:l.rules.size] do
      let mut j := 0
      while j < l.rules[r]!.1.size do
        let (cs, a) := l.rules[r]!
        if cs.size ≤ 1 then break
        let cand := { l with rules := l.rules.set! r (cs.eraseIdx! j, a) }
        let s := train cand
        if notWorse s best then
          l := cand
          best := s
        else j := j + 1
    if size l == before then break
  return l

/-- A point of the curve of agreement against size. -/
structure Point where
  /-- Leaves of the tree; 0: no rules of the section at all (an optional section). -/
  leaves : Nat
  list : Option DList
  rules : Nat
  bits : Nat
  /-- Agreeing samples per kind, on the training deals and on the held-out deals. -/
  agreeing : Counts
deriving Inhabited

/-- The agreement on the held-out deals of the validation: the lowest share of a kind of
decision. It chooses the point of a level. -/
def Point.agreement {α : Type} (p : Problem α) (pt : Point) : Float := agreementOf p pt.agreeing

/-- The agreement on the held-out deals of the test, which play no part in choosing a point. -/
def Point.testAgreement {α : Type} (p : Problem α) (pt : Point) : Float := agreementOf p pt.agreeing .test

def Point.trainShare {α : Type} (p : Problem α) (pt : Point) : Float := trainShareOf p pt.agreeing

/--
The curve of a problem: a point for every tree grown, after translating and
pruning; with `optional` first a point for no rules of the section at all
(the last resort decides everything, 0 bits).
-/
def curve {α : Type} [Inhabited α] (p : Problem α) (cfg : Config) (optional : Bool) : Array Point := Id.run do
  let mut out := #[]
  if optional then
    out := out.push { leaves := 0, list := none, rules := 0, bits := 0
                      agreeing := score p (Array.replicate p.rows none) }
  for nodes in grow p cfg do
    let l := prune p (treeList nodes)
    let leaves := nodes.foldl (fun n x => match x with | .leaf _ => n + 1 | _ => n) 0
    out := out.push { leaves, list := some l, rules := l.rules.size + 1, bits := l.bits p
                      agreeing := score p (decisions p l) }
  return out

/-- The point of a curve that reaches agreement `q` on the validation deals with the fewest
bits (ties: fewer leaves), and whether one reaches it; else the point of the highest agreement
(ties: fewer bits). -/
def atLevel {α : Type} (p : Problem α) (pts : Array Point) (q : Float) : Option (Point × Bool) := Id.run do
  let mut best : Option Point := none
  for pt in pts do
    if pt.agreement p + 1.0e-9 ≥ q then
      if best.all (fun b => pt.bits < b.bits) then best := some pt
  if let some b := best then return some (b, true)
  let mut top : Option Point := none
  for pt in pts do
    if top.all (fun b => pt.agreement p > b.agreement p + 1.0e-9 ||
        ((pt.agreement p - b.agreement p).abs ≤ 1.0e-9 && pt.bits < b.bits)) then top := some pt
  return top.map (·, false)

/-! ## The vocabulary of the imitation

Conditions and actions the trees are made of, per section: expressions of the
rule language, listed in `docs/rules.md` (*Behavioural complexity*). They are
in order of their bits, cheaper first, which also breaks ties.
-/

private def S (a : SetAtom) : SetE := .atom a
private def I (a b : SetAtom) : SetE := .inter [.atom a, .atom b]
private def countGe (s : SetE) (n : Nat) : Cond := .cmp .ge (.count s) (.lit n)
private def numGe (a : NumAtom) (n : Nat) : Cond := .cmp .ge (.atom a) (.lit n)
private def ptsGe (s : SetE) (n : Nat) : Cond := .cmp .ge (.points s) (.lit n)

private def byBits (cs : Array Cond) : Array Cond := cs.insertionSort fun a b => a.bits < b.bits

def playConds : Array Cond := byBits <|
  (boolAtoms.map fun (_, a) => Cond.atom a) ++
  (#[SetAtom.trumps, .beats, .masters, .lead, .aces, .tens, .jacks, .longSuit, .declarerVoid, .partnerVoid].map
    fun a => Cond.any (I .legal a)) ++
  #[.any (I .trick .trumps), .any (I .trick .aces), .any (I .trick .tens), .any (I .hand .masters),
    .any (I .out .trumps), .any (.minus (S .legal) (S .trumps))] ++
  ((List.range 5).toArray.map fun n => countGe (I .hand .trumps) (n + 1)) ++
  ((List.range 4).toArray.map fun n => countGe (I .out .trumps) (n + 1)) ++
  #[countGe (I .legal .beats) 2, countGe (I .hand .masters) 2, countGe (I .hand .masters) 3] ++
  (#[2, 4, 6, 8].map (numGe .tricks)) ++ (#[4, 10, 14, 20].map (ptsGe (S .trick))) ++
  (#[31, 46, 61].map (numGe .myPoints)) ++ (#[31, 46, 60].map (numGe .theirPoints)) ++
  #[.cmp .eq (.atom .trickPos) (.lit 1)]

/-- Card picks of play and discard: a set stands for its lowest card. -/
private def picksOf (bases : Array SetE) : Array SetE :=
  bases.flatMap fun b => #[b, .pick .highest b, .pick .richest b, .pick .poorest b]

private def bySetBits (xs : Array SetE) : Array SetE := xs.insertionSort fun a b => a.bits < b.bits

def playActions : Array SetE := bySetBits <|
  picksOf (#[S .legal] ++ (#[SetAtom.trumps, .beats, .masters, .longSuit, .aces, .tens, .declarerVoid].map (I .legal ·)) ++
    #[.minus (S .legal) (S .trumps), .minus (S .legal) (S .beats), .minus (S .legal) (S .jacks)]) ++
  #[.pick .shortest (S .legal), .pick .longest (S .legal), .pick .shortest (.minus (S .legal) (S .trumps)),
    .pick .poorest (.pick .shortest (.minus (S .legal) (S .trumps))), .pick .highest (.pick .longest (S .legal))]

def gameConds : Array Cond := byBits <|
  #[.atom .forehand, .any (S .skat)] ++
  ((List.range 4).toArray.map fun n => countGe (I .hand .jacks) (n + 1)) ++
  ((List.range 6).toArray.map fun n => countGe (I .hand .trumps) (n + 3)) ++
  ((List.range 4).toArray.map fun n => countGe (I .hand .aces) (n + 1)) ++
  ((List.range 3).toArray.map fun n => countGe (I .hand .tens) (n + 1)) ++
  ((List.range 4).toArray.map fun n => countGe (I .hand .longSuit) (n + 3)) ++
  ((List.range 6).toArray.map fun n => countGe (I .hand .masters) (n + 1)) ++
  ((List.range 4).toArray.map fun n => countGe (.inter [S .hand, .union [S .jacks, S .aces]]) (n + 2)) ++
  ((List.range 4).toArray.map fun n => countGe (.inter [S .hand, .union [S .sevens, S .eights, S .nines]]) (n + 3)) ++
  (#[20, 30, 40, 50, 60].map (ptsGe (S .hand))) ++
  (#[20, 23, 24, 27, 30, 33, 36, 40, 44, 48, 50, 54, 60, 66, 72].map (numGe .bid))

def gameActions : Array GameAct := gameActs.map (·.2)

def handConds : Array Cond := byBits <|
  #[.atom .forehand, .atom .suitGame, .atom .grandGame, .atom .nullGame] ++
  ((List.range 4).toArray.map fun n => countGe (I .hand .jacks) (n + 1)) ++
  ((List.range 5).toArray.map fun n => countGe (I .hand .trumps) (n + 4)) ++
  ((List.range 4).toArray.map fun n => countGe (I .hand .aces) (n + 1)) ++
  ((List.range 6).toArray.map fun n => countGe (I .hand .masters) (n + 2)) ++
  (#[30, 40, 50, 60].map (ptsGe (S .hand))) ++
  (#[20, 24, 30, 36, 48, 60].map (numGe .bid))

def handActions : Array HandAct := handActs.map (·.2)

def discardConds : Array Cond := byBits <|
  #[.atom .suitGame, .atom .grandGame, .atom .nullGame, .any (I .hand .tens), .any (I .hand .aces)] ++
  ((List.range 4).toArray.map fun n => countGe (I .hand .trumps) (n + 4)) ++
  ((List.range 3).toArray.map fun n => countGe (I .hand .aces) (n + 1)) ++
  #[countGe (.minus (S .hand) (S .trumps)) 4, .any (.minus (I .hand .tens) (S .masters))]

def discardActions : Array SetE := bySetBits <|
  picksOf #[S .hand, .minus (S .hand) (S .trumps), .minus (S .hand) (.union [S .trumps, S .aces]),
    .minus (S .hand) (S .masters)] ++
  #[.pick .shortest (.minus (S .hand) (S .trumps)), .pick .poorest (.pick .shortest (.minus (S .hand) (S .trumps))),
    .pick .richest (.pick .shortest (.minus (S .hand) (.union [S .trumps, S .aces]))),
    .pick .highest (.pick .shortest (S .hand)), .pick .highest (.pick .longest (S .hand))]

/-! ## Samples of the engine and their problems -/

/-- A decision of the auction (bid or hold `bid`) or of the declaration (the game), which the
`game` rules make. -/
structure GameSample where
  cards : CardSet
  bid : Nat
  forehand : Bool
  /-- The skat, if the seat knows it (declaring after picking it up). -/
  skat : CardSet := ∅
  /-- In the auction; else declaring. -/
  auction : Bool
  /-- Declaring a hand game. -/
  hand : Bool := false
  /-- In the auction: the engine bid (or held). -/
  bids : Bool := false
  /-- Declaring: the engine's game. -/
  kind : GameKind := .grand
  heldOut : Bool := false
  /-- Held out for the test, not the validation. -/
  test : Bool := false
deriving Inhabited

/-- After winning the auction, before seeing the skat: did the engine play a hand game? The
`hand` rules see a game, as the interpreter gives it to them: the one the `game` rules
declare as a hand game on these ten cards (`handGame`), never the engine's (which it may
have chosen after picking up the skat). -/
structure HandSample where
  cards : CardSet
  bid : Nat
  forehand : Bool
  plays : Bool
  heldOut : Bool := false
  /-- Held out for the test, not the validation. -/
  test : Bool := false
deriving Inhabited

/-- The two cards the engine put away from `twelve`; `contract` is the game it declared. The
`discard` rules see the game the `game` rules declare on the twelve cards (`discardGame`). -/
structure DiscardSample where
  contract : Contract
  twelve : CardSet
  bid : Nat
  forehand : Bool
  skat : CardSet
  away : CardSet
  heldOut : Bool := false
  /-- Held out for the test, not the validation. -/
  test : Bool := false
deriving Inhabited

/-- The card the engine played, with the context of the rules. -/
structure PlaySample where
  ctx : Ctx
  card : Card
  heldOut : Bool := false
  /-- Held out for the test, not the validation. -/
  test : Bool := false
deriving Inhabited

private def runCond (x : Ctx) (c : Cond) : Bool :=
  match (x.cond c).run 100000 with
  | .ok b _ => b
  | .error _ _ => false

private def runCard (x : Ctx) (allowed : CardSet) (e : SetE) : Option Card :=
  match (x.cardOf allowed e).run 100000 with
  | .ok c _ => c
  | .error _ _ => none

private def rowsOf (n : Nat) (f : Nat → Bool) : Rows := Rows.ofFn n f

/-- The game a `game` action stands for, if it does not fall through (`none`: pass). -/
private def gameLegal (s : GameSample) (a : GameAct) : Option (Option Contract) :=
  match contractOf a s.cards s.hand with
  | none => if s.auction then some none else none
  | some c => if biddableValue c s.cards ≥ s.bid then some (some c) else none

def gameProblem (samples : Array GameSample) : Problem GameAct :=
  let n := samples.size
  let ctxs := samples.map fun s => gameCtx s.cards s.bid s.forehand s.skat
  let acts := gameActions
  let legalOf := samples.map fun s => acts.map (gameLegal s)
  let okOf (i : Nat) (a : Nat) : Bool :=
    let s := samples[i]!
    match legalOf[i]![a]! with
    | some (some c) => if s.auction then s.bids else c.kind == s.kind
    | some none => !s.bids
    | none => false
  { rows := n, conds := gameConds, actions := acts, actionBits := fun _ => gameBits
    holds := gameConds.map fun c => rowsOf n fun i => runCond ctxs[i]! c
    legal := (List.range acts.size).toArray.map fun a => rowsOf n fun i => legalOf[i]![a]!.isSome
    ok := (List.range acts.size).toArray.map fun a => rowsOf n fun i => !samples[i]!.heldOut && okOf i a
    -- the last resort: passing in the auction, the suit game with most trumps when declaring
    okLast := rowsOf n fun i =>
      let s := samples[i]!
      !s.heldOut && (if s.auction then !s.bids else (lastResortGame s.cards s.hand).kind == s.kind)
    learn := rowsOf n fun i => !samples[i]!.heldOut
    samples := n, heldOut := samples.map (·.heldOut), test := samples.map (·.test)
    kinds := #["bid", "declare"], kindOf := samples.map fun s => if s.auction then 0 else 1
    agree := fun d i =>
      let s := samples[i]!
      let chosen : Option Contract := (d[i]!).bind fun a => (legalOf[i]![a]!).getD none
      if s.auction then chosen.isSome == s.bids
      else (chosen.getD (lastResortGame s.cards s.hand)).kind == s.kind }

/-- The game the `hand` rules see, as the interpreter gives it to them: what the `game` rules
`game` declare as a hand game on the ten cards (without `game` rules, the last resort). -/
def handGame (game : Option (RuleList GameAct)) (s : HandSample) : Contract :=
  match game with
  | some g => (declareGame g s.cards s.bid true s.forehand).1
  | none => lastResortGame s.cards true

/-- The problem of the hand game, for the `game` rules `game` it goes with. -/
def handProblem (game : Option (RuleList GameAct)) (samples : Array HandSample) : Problem HandAct :=
  let n := samples.size
  let ctxs := samples.map fun s => declarerCtx (handGame game s) s.cards s.bid s.forehand ∅
  let acts := handActions
  { rows := n, conds := handConds, actions := acts, actionBits := fun _ => handBits
    holds := handConds.map fun c => rowsOf n fun i => runCond ctxs[i]! c
    legal := acts.map fun _ => rowsOf n fun _ => true
    ok := acts.map fun a => rowsOf n fun i => !samples[i]!.heldOut && (a == .hand) == samples[i]!.plays
    okLast := rowsOf n fun i => !samples[i]!.heldOut && !samples[i]!.plays
    learn := rowsOf n fun i => !samples[i]!.heldOut
    samples := n, heldOut := samples.map (·.heldOut), test := samples.map (·.test)
    agree := fun d i => ((d[i]!).map (acts[·]! == .hand)).getD false == samples[i]!.plays }

/-- The game the `discard` rules see, as the interpreter gives it to them: what the `game`
rules `game` declare on the twelve cards, knowing the skat (without them, the engine's). -/
def discardGame (game : Option (RuleList GameAct)) (s : DiscardSample) : Contract :=
  match game with
  | some g => (declareGame g s.twelve s.bid false s.forehand s.skat).1
  | none => { s.contract with hand := false }

/--
The problem of the discard: per sample a row of the twelve cards, then one of
the eleven left after each of them (ordered by card), for the second card.
The rows to learn from are the first and the two second rows after a card the
engine put away; the rules see the game of `discardGame`.
-/
def discardProblem (game : Option (RuleList GameAct)) (samples : Array DiscardSample) : Problem SetE := Id.run do
  let acts := discardActions
  let mut ctxs : Array Ctx := #[]
  -- per row: the card the second card is put away after (none: the first row), and its sample
  let mut rowInfo : Array (Nat × Option Card) := #[]
  let mut firstRow : Array Nat := #[]
  for i in [0:samples.size] do
    let s := samples[i]!
    let c0 := discardGame game s
    firstRow := firstRow.push ctxs.size
    ctxs := ctxs.push (declarerCtx c0 s.twelve s.bid s.forehand s.skat)
    rowInfo := rowInfo.push (i, none)
    for c in s.twelve.toArray do
      ctxs := ctxs.push (declarerCtx c0 (s.twelve.erase c) s.bid s.forehand s.skat)
      rowInfo := rowInfo.push (i, some c)
  let n := ctxs.size
  let cards : Array (Array (Option Card)) := ctxs.map fun x => acts.map (runCard x x.hand)
  let lowestOf : Array Card := ctxs.map fun x => (x.lowest x.hand).getD x.hand.min
  let learnRow (r : Nat) : Bool :=
    let (i, c) := rowInfo[r]!
    let s := samples[i]!
    !s.heldOut && (c.all s.away.contains)
  let okCard (r : Nat) (d : Card) : Bool :=
    let (i, c) := rowInfo[r]!
    let s := samples[i]!
    match c with
    | none => s.away.contains d
    | some c => s.away.contains c && d != c && s.away.contains d
  let okAt (r a : Nat) : Bool := (cards[r]![a]!).any (okCard r)
  -- the row of a sample after putting away `c` first
  let secondRow (i : Nat) (c : Card) : Nat :=
    let s := samples[i]!
    firstRow[i]! + 1 + (s.twelve.toArray.findIdx? (· == c)).getD 0
  let cardAt (d : Array (Option Nat)) (r : Nat) : Card :=
    match d[r]! with
    | some a => (cards[r]![a]!).getD lowestOf[r]!
    | none => lowestOf[r]!
  return { rows := n, conds := discardConds, actions := acts, actionBits := SetE.bits
           holds := discardConds.map fun c => rowsOf n fun r => runCond ctxs[r]! c
           legal := (List.range acts.size).toArray.map fun a => rowsOf n fun r => cards[r]![a]!.isSome
           ok := (List.range acts.size).toArray.map fun a => rowsOf n fun r => learnRow r && okAt r a
           okLast := rowsOf n fun r => learnRow r && okCard r lowestOf[r]!
           learn := rowsOf n learnRow
           samples := samples.size, heldOut := samples.map (·.heldOut), test := samples.map (·.test)
           agree := fun d i =>
             let c1 := cardAt d firstRow[i]!
             let c2 := cardAt d (secondRow i c1)
             (CardSet.single c1).insert c2 == samples[i]!.away }

def playProblem (samples : Array PlaySample) : Problem SetE :=
  let n := samples.size
  let acts := playActions
  let cards : Array (Array (Option Card)) := samples.map fun s => acts.map (runCard s.ctx s.ctx.legal)
  let lowestOf : Array Card := samples.map fun s => (s.ctx.lowest s.ctx.legal).getD s.ctx.legal.min
  { rows := n, conds := playConds, actions := acts, actionBits := SetE.bits
    holds := playConds.map fun c => rowsOf n fun i => runCond samples[i]!.ctx c
    legal := (List.range acts.size).toArray.map fun a => rowsOf n fun i => cards[i]![a]!.isSome
    ok := (List.range acts.size).toArray.map fun a =>
      rowsOf n fun i => !samples[i]!.heldOut && cards[i]![a]! == some samples[i]!.card
    okLast := rowsOf n fun i => !samples[i]!.heldOut && lowestOf[i]! == samples[i]!.card
    learn := rowsOf n fun i => !samples[i]!.heldOut
    samples := n, heldOut := samples.map (·.heldOut), test := samples.map (·.test)
    agree := fun d i =>
      let c := match d[i]! with
        | some a => (cards[i]![a]!).getD lowestOf[i]!
        | none => lowestOf[i]!
      c == samples[i]!.card }

/-! ## Agreement by the interpreter

The same agreement, measured with the interpreter of the rule language on a
rule list: what `decisions` computes from the rows must be what the referee
plays (the tests check both on every point of a curve).
-/

def GameSample.agrees (s : GameSample) (l : Option (RuleList GameAct)) : Bool :=
  match l with
  | none => s.auction && !s.bids
  | some l =>
    if s.auction then (wantsBid l s.cards s.bid s.forehand).1 == s.bids
    else (declareGame l s.cards s.bid s.hand s.forehand s.skat).1.kind == s.kind

def HandSample.agrees (game : Option (RuleList GameAct)) (s : HandSample) (l : Option (RuleList HandAct)) : Bool :=
  (playsHand l (handGame game s) s.cards s.bid s.forehand).1 == s.plays

def DiscardSample.agrees (game : Option (RuleList GameAct)) (s : DiscardSample) (l : Option (RuleList SetE)) : Bool :=
  (discardTwo l (discardGame game s) s.twelve s.bid s.forehand s.skat).1 == s.away

def PlaySample.agrees (s : PlaySample) (l : Option (RuleList SetE)) : Bool :=
  let x := s.ctx
  let card := match l with
    | some l => (l.decide x (x.cardOf x.legal)).getD ((x.lowest x.legal).getD x.legal.min) |>.1
    | none => (x.lowest x.legal).getD x.legal.min
  card == s.card

end Skat.RuleSet.Distill
