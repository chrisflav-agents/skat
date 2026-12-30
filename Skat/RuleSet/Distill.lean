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
  did, on the training deals and on held-out deals.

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
  /-- Per action: the training rows where it agrees with the engine. -/
  ok : Array Rows
  /-- The training rows to learn from. -/
  learn : Rows
  samples : Nat
  /-- Which samples are of held-out deals. -/
  heldOut : Array Bool
  /-- Does sample `i` agree, given the action decided on every row (`none`: the rules fell
  through, and the last resort decided)? -/
  agree : Array (Option Nat) → Nat → Bool

instance {α : Type} [Inhabited α] : Inhabited (Problem α) :=
  ⟨{ rows := 0, conds := #[], actions := #[], actionBits := fun _ => 0, holds := #[], legal := #[],
     ok := #[], learn := ⟨#[]⟩, samples := 0, heldOut := #[], agree := fun _ _ => false }⟩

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

/-- Agreeing samples: on the training deals and on the held-out deals. -/
def score {α : Type} (p : Problem α) (decided : Array (Option Nat)) : Nat × Nat := Id.run do
  let mut tr := 0
  let mut te := 0
  for i in [0:p.samples] do
    if p.agree decided i then
      if p.heldOut[i]! then te := te + 1 else tr := tr + 1
  return (tr, te)

/-- The samples of the training and of the held-out deals. -/
def sizes {α : Type} (p : Problem α) : Nat × Nat :=
  let te := (p.heldOut.filter id).size
  (p.samples - te, te)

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

/-- The action with the most agreeing rows of `rows`, and their number (ties: the first). -/
def bestAction {α : Type} (p : Problem α) (rows : Rows) : Nat × Nat := Id.run do
  let mut best := (0, 0)
  for a in [0:p.actions.size] do
    let n := rows.countAnd p.ok[a]!
    if n > best.2 then best := (a, n)
  return best

structure Leaf where
  node : Nat
  rows : Rows
  action : Nat
  agreeing : Nat
  /-- The best split: condition, gain and the two leaves' actions. -/
  split : Option (Nat × Nat × (Nat × Nat) × (Nat × Nat)) := none
deriving Inhabited

/-- The split of `rows` that gains most agreement, if one gains any; each side keeps at least
`minRows` rows. -/
def bestSplit {α : Type} (p : Problem α) (rows : Rows) (agreeing minRows : Nat) :
    Option (Nat × Nat × (Nat × Nat) × (Nat × Nat)) := Id.run do
  let n := rows.count
  let perAction := p.ok.map rows.countAnd
  let mut best : Option (Nat × Nat × (Nat × Nat) × (Nat × Nat)) := none
  for c in [0:p.conds.size] do
    let yes := rows.and p.holds[c]!
    let ny := yes.count
    if ny < minRows || n - ny < minRows then continue
    let mut by_ := (0, 0)
    let mut bn := (0, 0)
    for a in [0:p.actions.size] do
      let k := yes.countAnd p.ok[a]!
      if k > by_.2 then by_ := (a, k)
      let m := perAction[a]! - k
      if m > bn.2 then bn := (a, m)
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
  let (a, k) := bestAction p p.learn
  let mut nodes : Array Node := #[.leaf a]
  let mut leaves : Array Leaf := #[{ node := 0, rows := p.learn, action := a, agreeing := k
                                     split := bestSplit p p.learn k cfg.minRows }]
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
    leaves := (leaves.eraseIdx! i).push
        { node := y, rows := yesRows, action := ay, agreeing := ky, split := bestSplit p yesRows ky cfg.minRows }
      |>.push { node := n, rows := noRows, action := an, agreeing := kn, split := bestSplit p noRows kn cfg.minRows }
    out := out.push nodes
  return out

/-- Drop rules, then conditions of rules, that do not lower the agreement on the training
deals (one pass each, first to last). -/
def prune {α : Type} [Inhabited α] (p : Problem α) (l : DList) : DList := Id.run do
  let train (l : DList) : Nat := (score p (decisions p l)).1
  let mut l := l
  let mut best := train l
  let mut i := 0
  while i < l.rules.size do
    let cand := { l with rules := l.rules.eraseIdx! i }
    let s := train cand
    if s ≥ best then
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
      if s ≥ best then
        l := cand
        best := s
      else j := j + 1
  return l

/-- A point of the curve of agreement against size. -/
structure Point where
  /-- Leaves of the tree; 0: no rules of the section at all (an optional section). -/
  leaves : Nat
  list : Option DList
  rules : Nat
  bits : Nat
  /-- Agreeing samples on the training deals and on the held-out deals. -/
  train : Nat
  test : Nat
deriving Inhabited

/-- The share of agreeing samples, held out (or of all, without held-out deals). -/
def Point.agreement {α : Type} (p : Problem α) (pt : Point) : Float :=
  let (ntr, nte) := sizes p
  if nte == 0 then (if ntr == 0 then 1.0 else pt.train.toFloat / ntr.toFloat)
  else pt.test.toFloat / nte.toFloat

def Point.trainShare {α : Type} (p : Problem α) (pt : Point) : Float :=
  let (ntr, _) := sizes p
  if ntr == 0 then 1.0 else pt.train.toFloat / ntr.toFloat

/--
The curve of a problem: a point for every tree grown, after translating and
pruning; with `optional` first a point for no rules of the section at all
(the last resort decides everything, 0 bits).
-/
def curve {α : Type} [Inhabited α] (p : Problem α) (cfg : Config) (optional : Bool) : Array Point := Id.run do
  let mut out := #[]
  if optional then
    let (tr, te) := score p (Array.replicate p.rows none)
    out := out.push { leaves := 0, list := none, rules := 0, bits := 0, train := tr, test := te }
  for nodes in grow p cfg do
    let l := prune p (treeList nodes)
    let (tr, te) := score p (decisions p l)
    let leaves := nodes.foldl (fun n x => match x with | .leaf _ => n + 1 | _ => n) 0
    out := out.push { leaves, list := some l, rules := l.rules.size + 1, bits := l.bits p, train := tr, test := te }
  return out

/-- The point of a curve that reaches agreement `q` with the fewest bits (ties: fewer leaves),
and whether one reaches it; else the point of the highest agreement (ties: fewer bits). -/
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
deriving Inhabited

/-- After winning the auction: did the engine play a hand game? `contract` is the game it
declared (the `hand` rules see a game: for the imitation, the engine's). -/
structure HandSample where
  contract : Contract
  cards : CardSet
  bid : Nat
  forehand : Bool
  plays : Bool
  heldOut : Bool := false
deriving Inhabited

/-- The two cards the engine put away from `twelve` for its game `contract`. -/
structure DiscardSample where
  contract : Contract
  twelve : CardSet
  bid : Nat
  forehand : Bool
  skat : CardSet
  away : CardSet
  heldOut : Bool := false
deriving Inhabited

/-- The card the engine played, with the context of the rules. -/
structure PlaySample where
  ctx : Ctx
  card : Card
  heldOut : Bool := false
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
    -- passing, or falling through to (in the auction) passing at last
    | some none => !s.bids
    | none => s.auction && !s.bids
  { rows := n, conds := gameConds, actions := acts, actionBits := fun _ => gameBits
    holds := gameConds.map fun c => rowsOf n fun i => runCond ctxs[i]! c
    legal := (List.range acts.size).toArray.map fun a => rowsOf n fun i => legalOf[i]![a]!.isSome
    ok := (List.range acts.size).toArray.map fun a => rowsOf n fun i => !samples[i]!.heldOut && okOf i a
    learn := rowsOf n fun i => !samples[i]!.heldOut
    samples := n, heldOut := samples.map (·.heldOut)
    agree := fun d i =>
      let s := samples[i]!
      let chosen : Option Contract := (d[i]!).bind fun a => (legalOf[i]![a]!).getD none
      if s.auction then chosen.isSome == s.bids
      else (chosen.getD (lastResortGame s.cards s.hand)).kind == s.kind }

def handProblem (samples : Array HandSample) : Problem HandAct :=
  let n := samples.size
  let ctxs := samples.map fun s => declarerCtx { s.contract with hand := true } s.cards s.bid s.forehand ∅
  let acts := handActions
  { rows := n, conds := handConds, actions := acts, actionBits := fun _ => handBits
    holds := handConds.map fun c => rowsOf n fun i => runCond ctxs[i]! c
    legal := acts.map fun _ => rowsOf n fun _ => true
    ok := acts.map fun a => rowsOf n fun i => !samples[i]!.heldOut && (a == .hand) == samples[i]!.plays
    learn := rowsOf n fun i => !samples[i]!.heldOut
    samples := n, heldOut := samples.map (·.heldOut)
    agree := fun d i => ((d[i]!).map (acts[·]! == .hand)).getD false == samples[i]!.plays }

/--
The problem of the discard: per sample a row of the twelve cards, then one of
the eleven left after each of them (ordered by card), for the second card.
The rows to learn from are the first and the two second rows after a card the
engine put away.
-/
def discardProblem (samples : Array DiscardSample) : Problem SetE := Id.run do
  let acts := discardActions
  let mut ctxs : Array Ctx := #[]
  -- per row: the card the second card is put away after (none: the first row), and its sample
  let mut rowInfo : Array (Nat × Option Card) := #[]
  let mut firstRow : Array Nat := #[]
  for i in [0:samples.size] do
    let s := samples[i]!
    firstRow := firstRow.push ctxs.size
    ctxs := ctxs.push (declarerCtx s.contract s.twelve s.bid s.forehand s.skat)
    rowInfo := rowInfo.push (i, none)
    for c in s.twelve.toArray do
      ctxs := ctxs.push (declarerCtx s.contract (s.twelve.erase c) s.bid s.forehand s.skat)
      rowInfo := rowInfo.push (i, some c)
  let n := ctxs.size
  let cards : Array (Array (Option Card)) := ctxs.map fun x => acts.map (runCard x x.hand)
  let lowestOf : Array Card := ctxs.map fun x => (x.lowest x.hand).getD x.hand.min
  let learnRow (r : Nat) : Bool :=
    let (i, c) := rowInfo[r]!
    let s := samples[i]!
    !s.heldOut && (c.all s.away.contains)
  let okAt (r a : Nat) : Bool :=
    let (i, c) := rowInfo[r]!
    let s := samples[i]!
    match cards[r]![a]!, c with
    | some d, none => s.away.contains d
    | some d, some c => s.away.contains c && d != c && s.away.contains d
    | none, _ => false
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
           learn := rowsOf n learnRow
           samples := samples.size, heldOut := samples.map (·.heldOut)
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
    learn := rowsOf n fun i => !samples[i]!.heldOut
    samples := n, heldOut := samples.map (·.heldOut)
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

def HandSample.agrees (s : HandSample) (l : Option (RuleList HandAct)) : Bool :=
  (playsHand l { s.contract with hand := true } s.cards s.bid s.forehand).1 == s.plays

def DiscardSample.agrees (s : DiscardSample) (l : Option (RuleList SetE)) : Bool :=
  (discardTwo l s.contract s.twelve s.bid s.forehand s.skat).1 == s.away

def PlaySample.agrees (s : PlaySample) (l : Option (RuleList SetE)) : Bool :=
  let x := s.ctx
  let card := match l with
    | some l => (l.decide x (x.cardOf x.legal)).getD ((x.lowest x.legal).getD x.legal.min) |>.1
    | none => (x.lowest x.legal).getD x.legal.min
  card == s.card

end Skat.RuleSet.Distill
