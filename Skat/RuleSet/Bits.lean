import Skat.RuleSet.Syntax

/-!
# The description length of a rule set

A rule set is written as a bit string by a prefix code that follows the
grammar, so that its length in bits measures the rule set's complexity:

* the file: one bit per section (`game`, `hand`, `discard`, `play`) for
  whether it is there;
* a rule list: per rule a bit `0` followed by the condition and the action,
  then a bit `1` followed by the action of the default;
* a symbol: its index in its class in `⌈log₂ n⌉` bits for a class of `n`
  symbols: card sets (atoms, picks, `or`, `and`, `minus`: 34), numbers (atoms,
  `count`, `points`, `+`, `-`, literal: 10), conditions (atoms, comparisons,
  `and`, `or`, `not`, `any`: 19), game actions (8) and hand actions (2);
* the arguments of `and` and `or`: the first two, then for every further one a
  bit `1` before it, and a bit `0` at the end;
* a number `n`: the Elias gamma code of `n + 1`, `2 ⌊log₂ (n + 1)⌋ + 1` bits.

Every rule set has exactly one code word and can be read back from it; the
code does not depend on names, spaces or comments of the text.
-/

namespace Skat.RuleSet

/-- `⌈log₂ n⌉`, the bits of a symbol of a class of `n`. -/
def symbolBits (n : Nat) : Nat := Id.run do
  let mut k := 0
  while 2 ^ k < n do k := k + 1
  return k

def setBits : Nat := symbolBits (setAtoms.size + picks.size + setOps.size)
def numBits : Nat := symbolBits (numAtoms.size + numOps.size)
def condBits : Nat := symbolBits (boolAtoms.size + cmpOps.size + condOps.size)
def gameBits : Nat := symbolBits gameActs.size
def handBits : Nat := symbolBits handActs.size

/-- Bits of a natural number: Elias gamma of `n + 1`. -/
def natBits (n : Nat) : Nat := 2 * Nat.log2 (n + 1) + 1

/-- Bits of the argument count of `and`/`or` with `k ≥ 2` arguments. -/
def arityBits (k : Nat) : Nat := k - 1

partial def SetE.bits : SetE → Nat
  | .atom _ => setBits
  | .union xs | .inter xs => setBits + arityBits xs.length + (xs.map SetE.bits).sum
  | .minus a b => setBits + a.bits + b.bits
  | .pick _ s => setBits + s.bits

partial def NumE.bits : NumE → Nat
  | .lit n => numBits + natBits n
  | .atom _ => numBits
  | .count s | .points s => numBits + s.bits
  | .add a b | .sub a b => numBits + a.bits + b.bits

partial def Cond.bits : Cond → Nat
  | .atom _ => condBits
  | .and xs | .or xs => condBits + arityBits xs.length + (xs.map Cond.bits).sum
  | .not c => condBits + c.bits
  | .cmp _ a b => condBits + a.bits + b.bits
  | .any s => condBits + s.bits

def RuleList.bits {α : Type} (act : α → Nat) (l : RuleList α) : Nat :=
  l.rules.foldl (fun acc (c, a) => acc + 1 + c.bits + act a) 0 + 1 + act l.default

/-- The length of the code word of a rule set in bits. -/
def RuleSet.bits (rs : RuleSet) : Nat :=
  sections.size + (rs.game.map (RuleList.bits fun _ => gameBits)).getD 0
    + (rs.hand.map (RuleList.bits fun _ => handBits)).getD 0
    + (rs.discard.map (RuleList.bits SetE.bits)).getD 0
    + (rs.play.map (RuleList.bits SetE.bits)).getD 0

/-! ## Nodes -/

partial def SetE.nodes : SetE → Nat
  | .atom _ => 1
  | .union xs | .inter xs => 1 + (xs.map SetE.nodes).sum
  | .minus a b => 1 + a.nodes + b.nodes
  | .pick _ s => 1 + s.nodes

partial def NumE.nodes : NumE → Nat
  | .lit _ | .atom _ => 1
  | .count s | .points s => 1 + s.nodes
  | .add a b | .sub a b => 1 + a.nodes + b.nodes

partial def Cond.nodes : Cond → Nat
  | .atom _ => 1
  | .and xs | .or xs => 1 + (xs.map Cond.nodes).sum
  | .not c => 1 + c.nodes
  | .cmp _ a b => 1 + a.nodes + b.nodes
  | .any s => 1 + s.nodes

def RuleList.nodes {α : Type} (act : α → Nat) (l : RuleList α) : Nat :=
  l.rules.foldl (fun acc (c, a) => acc + 1 + c.nodes + act a) 0 + 1 + act l.default

/-- The nodes of the syntax tree: rules, operators, atoms, numbers and actions. -/
def RuleSet.nodes (rs : RuleSet) : Nat :=
  (rs.game.map (RuleList.nodes fun _ => 1)).getD 0 + (rs.hand.map (RuleList.nodes fun _ => 1)).getD 0
    + (rs.discard.map (RuleList.nodes SetE.nodes)).getD 0 + (rs.play.map (RuleList.nodes SetE.nodes)).getD 0

end Skat.RuleSet
