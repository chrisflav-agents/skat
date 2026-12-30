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

/--
The bits a league charges: what the rule set uses there, as a code of its own
that can be read back. The play league asks only for the card play (the `play`
rules, which a rule set of the league always has), the bidding league only for
the auction, the skat and the declaration (the `game` rules, always there, and
the optional `hand` and `discard` rules: one bit each for whether they are
there), and the full league for everything, the bits of which sections are
there included.
-/
def RuleSet.leagueBits (rs : RuleSet) (league : String) : Nat :=
  let play := (rs.play.map (RuleList.bits SetE.bits)).getD 0
  match league with
  | "play" => play
  | "bidding" =>
    2 + (rs.game.map (RuleList.bits fun _ => gameBits)).getD 0
      + (rs.hand.map (RuleList.bits fun _ => handBits)).getD 0
      + (rs.discard.map (RuleList.bits SetE.bits)).getD 0
  | _ => rs.bits

/-! ## The code word

`encode` writes the code word whose length `bits` counts and `decode` reads it
back: the tests check that both agree on every example.
-/

/-- `k` in `n` bits, the highest first. -/
def natCode (k n : Nat) : Array Bool :=
  (List.range n).reverse.toArray.map fun i => k.testBit i

/-- The Elias gamma code of `m ≥ 1`: `⌊log₂ m⌋` zeros, then `m` in binary. -/
def gammaCode (m : Nat) : Array Bool :=
  let l := Nat.log2 m
  Array.replicate l false ++ natCode m (l + 1)

private def indexOf {α : Type} [DecidableEq α] (table : Array (String × α)) (a : α) : Nat :=
  (table.findIdx? (·.2 == a)).getD 0

/-- Arguments of `and`/`or`: the first two, then `1` before every further one, `0` at the end. -/
private def argsCode {α : Type} (enc : α → Array Bool) : List α → Array Bool
  | a :: b :: rest => enc a ++ enc b ++ rest.foldl (fun acc x => acc.push true ++ enc x) #[] |>.push false
  | xs => xs.foldl (fun acc x => acc ++ enc x) #[]

partial def SetE.encode : SetE → Array Bool
  | .atom a => natCode (indexOf setAtoms a) setBits
  | .pick f s => natCode (setAtoms.size + indexOf picks f) setBits ++ s.encode
  | .union xs => natCode (setAtoms.size + picks.size) setBits ++ argsCode SetE.encode xs
  | .inter xs => natCode (setAtoms.size + picks.size + 1) setBits ++ argsCode SetE.encode xs
  | .minus a b => natCode (setAtoms.size + picks.size + 2) setBits ++ a.encode ++ b.encode

partial def NumE.encode : NumE → Array Bool
  | .atom a => natCode (indexOf numAtoms a) numBits
  | .count s => natCode numAtoms.size numBits ++ s.encode
  | .points s => natCode (numAtoms.size + 1) numBits ++ s.encode
  | .add a b => natCode (numAtoms.size + 2) numBits ++ a.encode ++ b.encode
  | .sub a b => natCode (numAtoms.size + 3) numBits ++ a.encode ++ b.encode
  | .lit n => natCode (numAtoms.size + 4) numBits ++ gammaCode (n + 1)

partial def Cond.encode : Cond → Array Bool
  | .atom a => natCode (indexOf boolAtoms a) condBits
  | .cmp op a b => natCode (boolAtoms.size + indexOf cmpOps op) condBits ++ a.encode ++ b.encode
  | .and xs => natCode (boolAtoms.size + cmpOps.size) condBits ++ argsCode Cond.encode xs
  | .or xs => natCode (boolAtoms.size + cmpOps.size + 1) condBits ++ argsCode Cond.encode xs
  | .not c => natCode (boolAtoms.size + cmpOps.size + 2) condBits ++ c.encode
  | .any s => natCode (boolAtoms.size + cmpOps.size + 3) condBits ++ s.encode

def RuleList.encode {α : Type} (act : α → Array Bool) (l : RuleList α) : Array Bool :=
  l.rules.foldl (fun acc (c, a) => (acc.push false ++ c.encode) ++ act a) #[] |>.push true |> (· ++ act l.default)

/-- The code word of a rule set; its length is `bits`. -/
def RuleSet.encode (rs : RuleSet) : Array Bool :=
  #[rs.game.isSome, rs.hand.isSome, rs.discard.isSome, rs.play.isSome]
    ++ ((rs.game.map (RuleList.encode fun a => natCode (indexOf gameActs a) gameBits)).getD #[])
    ++ ((rs.hand.map (RuleList.encode fun a => natCode (indexOf handActs a) handBits)).getD #[])
    ++ ((rs.discard.map (RuleList.encode SetE.encode)).getD #[])
    ++ ((rs.play.map (RuleList.encode SetE.encode)).getD #[])

/-- Reading a code word: the bits and the position. -/
abbrev Reader := StateT Nat (ReaderT (Array Bool) Option)

private def readBit : Reader Bool := do
  let i ← get
  let some b := (← read)[i]? | failure
  set (i + 1)
  return b

private def readNat (n : Nat) : Reader Nat := do
  let mut k := 0
  for _ in [0:n] do k := 2 * k + (if ← readBit then 1 else 0)
  return k

private def readGamma : Reader Nat := do
  let mut l := 0
  while !(← readBit) do l := l + 1
  let rest ← readNat l
  return 2 ^ l + rest

private def readArgs {α : Type} (dec : Reader α) : Reader (List α) := do
  let a ← dec
  let b ← dec
  let mut xs := #[a, b]
  while ← readBit do xs := xs.push (← dec)
  return xs.toList

private def entry {α : Type} (table : Array (String × α)) (k : Nat) : Reader α :=
  match table[k]? with
  | some (_, a) => pure a
  | none => failure

partial def SetE.decode : Reader SetE := do
  let k ← readNat setBits
  let (na, np) := (setAtoms.size, picks.size)
  if k < na then return .atom (← entry setAtoms k)
  if k < na + np then return .pick (← entry picks (k - na)) (← SetE.decode)
  if k == na + np then return .union (← readArgs SetE.decode)
  if k == na + np + 1 then return .inter (← readArgs SetE.decode)
  if k == na + np + 2 then return .minus (← SetE.decode) (← SetE.decode)
  failure

partial def NumE.decode : Reader NumE := do
  let k ← readNat numBits
  let na := numAtoms.size
  if k < na then return .atom (← entry numAtoms k)
  if k == na then return .count (← SetE.decode)
  if k == na + 1 then return .points (← SetE.decode)
  if k == na + 2 then return .add (← NumE.decode) (← NumE.decode)
  if k == na + 3 then return .sub (← NumE.decode) (← NumE.decode)
  if k == na + 4 then return .lit ((← readGamma) - 1)
  failure

partial def Cond.decode : Reader Cond := do
  let k ← readNat condBits
  let (na, nc) := (boolAtoms.size, cmpOps.size)
  if k < na then return .atom (← entry boolAtoms k)
  if k < na + nc then return .cmp (← entry cmpOps (k - na)) (← NumE.decode) (← NumE.decode)
  if k == na + nc then return .and (← readArgs Cond.decode)
  if k == na + nc + 1 then return .or (← readArgs Cond.decode)
  if k == na + nc + 2 then return .not (← Cond.decode)
  if k == na + nc + 3 then return .any (← SetE.decode)
  failure

def RuleList.decode {α : Type} (act : Reader α) : Reader (RuleList α) := do
  let mut rules := #[]
  while !(← readBit) do rules := rules.push (← Cond.decode, ← act)
  return { rules, default := ← act }

/-- Read a rule set back from its code word; `none` unless the bits are exactly one code word. -/
def RuleSet.decode (code : Array Bool) : Option RuleSet := do
  let dec : Reader RuleSet := do
    let (g, h, d, p) := (← readBit, ← readBit, ← readBit, ← readBit)
    let opt {α : Type} (there : Bool) (r : Reader α) : Reader (Option α) :=
      if there then some <$> r else pure none
    let game ← opt g (RuleList.decode (readNat gameBits >>= entry gameActs))
    let hand ← opt h (RuleList.decode (readNat handBits >>= entry handActs))
    let discard ← opt d (RuleList.decode SetE.decode)
    let play ← opt p (RuleList.decode SetE.decode)
    return { game, hand, discard, play }
  let (rs, used) ← (dec.run 0).run code
  if used == code.size then some rs else none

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
