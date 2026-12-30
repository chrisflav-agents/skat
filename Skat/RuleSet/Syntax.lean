import Skat.Card

/-!
# The rule language: syntax

A rule set (a file `*.skr`, see `docs/rules.md`) is up to four ordered lists of
rules `(when CONDITION ACTION)`, each ended by `(default ACTION)`:

* `game`: the game to bid for and to declare (or `pass`),
* `hand`: play a hand game or pick up the skat,
* `discard`: the cards to put away (asked twice),
* `play`: the card to play.

Conditions, numbers and card sets are expressions over a fixed vocabulary of
features of what the seat can see. This file holds the abstract syntax, the
vocabulary (whose order is part of the code of `Skat.RuleSet.bits`) and the
canonical text form.
-/

namespace Skat.RuleSet

/-- Card sets of the vocabulary. -/
inductive SetAtom where
  | hand | legal | trumps | played | out | trick | skat
  | jacks | aces | tens | kings | queens | nines | eights | sevens
  | clubs | spades | hearts | diamonds
  | lead | beats | masters | longSuit | declarerVoid | partnerVoid
deriving DecidableEq, Repr, Inhabited

/-- Functions from a card set to a part of it. -/
inductive Pick where
  | highest | lowest | richest | poorest | longest | shortest
deriving DecidableEq, Repr, Inhabited

inductive SetE where
  | atom (a : SetAtom)
  | union (xs : List SetE)
  | inter (xs : List SetE)
  | minus (a b : SetE)
  | pick (f : Pick) (s : SetE)
deriving Repr, Inhabited, BEq

inductive NumAtom where
  | trickPos | tricks | bid | myPoints | theirPoints
deriving DecidableEq, Repr, Inhabited

inductive NumE where
  | lit (n : Nat)
  | atom (a : NumAtom)
  | count (s : SetE)
  | points (s : SetE)
  | add (a b : NumE)
  | sub (a b : NumE)
deriving Repr, Inhabited, BEq

inductive BoolAtom where
  | declarer | leading | last | partnerWinning | declarerToPlay
  | suitGame | grandGame | nullGame | handGame | forehand
deriving DecidableEq, Repr, Inhabited

inductive CmpOp where
  | lt | le | eq | ge | gt
deriving DecidableEq, Repr, Inhabited

inductive Cond where
  | atom (a : BoolAtom)
  | and (xs : List Cond)
  | or (xs : List Cond)
  | not (c : Cond)
  | cmp (op : CmpOp) (a b : NumE)
  | any (s : SetE)
deriving Repr, Inhabited, BEq

/-- Actions of the `game` rules. -/
inductive GameAct where
  | clubs | spades | hearts | diamonds | grand | null | longSuit | pass
deriving DecidableEq, Repr, Inhabited

/-- Actions of the `hand` rules. -/
inductive HandAct where
  | hand | pickup
deriving DecidableEq, Repr, Inhabited

/-- An ordered list of rules: the first whose condition holds and whose action is legal decides. -/
structure RuleList (α : Type) where
  rules : Array (Cond × α) := #[]
  default : α
deriving Repr, Inhabited, BEq

structure RuleSet where
  game : Option (RuleList GameAct) := none
  hand : Option (RuleList HandAct) := none
  discard : Option (RuleList SetE) := none
  play : Option (RuleList SetE) := none
deriving Repr, Inhabited, BEq

/-! ## The vocabulary

Every list below is in the order of the code: the `k`-th entry of a list of `n`
is written with the binary number `k` in `⌈log₂ n⌉` bits.
-/

def setAtoms : Array (String × SetAtom) := #[
  ("hand", .hand), ("legal", .legal), ("trumps", .trumps), ("played", .played), ("out", .out),
  ("trick", .trick), ("skat", .skat), ("jacks", .jacks), ("aces", .aces), ("tens", .tens),
  ("kings", .kings), ("queens", .queens), ("nines", .nines), ("eights", .eights),
  ("sevens", .sevens), ("clubs", .clubs), ("spades", .spades), ("hearts", .hearts),
  ("diamonds", .diamonds), ("lead", .lead), ("beats", .beats), ("masters", .masters),
  ("long-suit", .longSuit), ("declarer-void", .declarerVoid), ("partner-void", .partnerVoid)]

def picks : Array (String × Pick) := #[
  ("highest", .highest), ("lowest", .lowest), ("richest", .richest), ("poorest", .poorest),
  ("longest", .longest), ("shortest", .shortest)]

/-- The operators of card sets, after the atoms and the picks. -/
def setOps : Array String := #["or", "and", "minus"]

def numAtoms : Array (String × NumAtom) := #[
  ("trick-pos", .trickPos), ("tricks", .tricks), ("bid", .bid), ("my-points", .myPoints),
  ("their-points", .theirPoints)]

/-- The operators of numbers, after the atoms: a literal is a number written out. -/
def numOps : Array String := #["count", "points", "+", "-", "literal"]

def boolAtoms : Array (String × BoolAtom) := #[
  ("declarer", .declarer), ("leading", .leading), ("last", .last),
  ("partner-winning", .partnerWinning), ("declarer-to-play", .declarerToPlay),
  ("suit-game", .suitGame), ("grand-game", .grandGame), ("null-game", .nullGame),
  ("hand-game", .handGame), ("forehand", .forehand)]

def cmpOps : Array (String × CmpOp) := #[("<", .lt), ("<=", .le), ("=", .eq), (">=", .ge), (">", .gt)]

/-- The operators of conditions, after the atoms and the comparisons. -/
def condOps : Array String := #["and", "or", "not", "any"]

def gameActs : Array (String × GameAct) := #[
  ("clubs", .clubs), ("spades", .spades), ("hearts", .hearts), ("diamonds", .diamonds),
  ("grand", .grand), ("null", .null), ("long-suit", .longSuit), ("pass", .pass)]

def handActs : Array (String × HandAct) := #[("hand", .hand), ("pickup", .pickup)]

/-- The sections in the order of the file and of the code. -/
def sections : Array String := #["game", "hand", "discard", "play"]

def nameOf {α : Type} [DecidableEq α] (table : Array (String × α)) (a : α) : String :=
  ((table.find? (·.2 == a)).map (·.1)).getD "?"

/-! ## Canonical text -/

partial def SetE.render : SetE → String
  | .atom a => nameOf setAtoms a
  | .union xs => "(or " ++ " ".intercalate (xs.map SetE.render) ++ ")"
  | .inter xs => "(and " ++ " ".intercalate (xs.map SetE.render) ++ ")"
  | .minus a b => s!"(minus {a.render} {b.render})"
  | .pick f s => s!"({nameOf picks f} {s.render})"

partial def NumE.render : NumE → String
  | .lit n => toString n
  | .atom a => nameOf numAtoms a
  | .count s => s!"(count {s.render})"
  | .points s => s!"(points {s.render})"
  | .add a b => s!"(+ {a.render} {b.render})"
  | .sub a b => s!"(- {a.render} {b.render})"

partial def Cond.render : Cond → String
  | .atom a => nameOf boolAtoms a
  | .and xs => "(and " ++ " ".intercalate (xs.map Cond.render) ++ ")"
  | .or xs => "(or " ++ " ".intercalate (xs.map Cond.render) ++ ")"
  | .not c => s!"(not {c.render})"
  | .cmp op a b => s!"({nameOf cmpOps op} {a.render} {b.render})"
  | .any s => s!"(any {s.render})"

def RuleList.render {α : Type} (name : String) (act : α → String) (l : RuleList α) : String :=
  let rules := l.rules.toList.map fun (c, a) => s!"  (when {c.render} {act a})"
  s!"({name}\n" ++ "\n".intercalate (rules ++ [s!"  (default {act l.default}))"])

/-- The canonical text of a rule set: one rule per line, no comments. -/
def RuleSet.render (rs : RuleSet) : String :=
  let parts := [rs.game.map (RuleList.render "game" (nameOf gameActs)),
    rs.hand.map (RuleList.render "hand" (nameOf handActs)),
    rs.discard.map (RuleList.render "discard" SetE.render),
    rs.play.map (RuleList.render "play" SetE.render)].filterMap id
  "\n".intercalate parts ++ "\n"

/-- The number of rules, defaults included. -/
def RuleSet.ruleCount (rs : RuleSet) : Nat :=
  let n {α : Type} (l : Option (RuleList α)) : Nat := (l.map (·.rules.size + 1)).getD 0
  n rs.game + n rs.hand + n rs.discard + n rs.play

end Skat.RuleSet
