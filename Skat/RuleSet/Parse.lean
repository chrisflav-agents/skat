import Skat.RuleSet.Syntax

/-!
# The rule language: parser

The text is a sequence of S-expressions: `(`, `)`, symbols (letters, digits and
`-+<>=`) and comments from `;` to the end of the line. The top level holds the
sections `(game ...)`, `(hand ...)`, `(discard ...)` and `(play ...)`, each at
most once and in this order. Errors name the line and column.
-/

namespace Skat.RuleSet

/--
Bounds of a rule file. Rule sets come from anyone's repository and the referee
parses and interprets them itself, so a file that exceeds one of these is
refused with a message saying which: its size in bytes, the nodes of its
S-expressions (words and lists), how deep lists nest and the number of rules.
`readSexps` does not recurse: it keeps the open lists on a stack of its own and
refuses the file as soon as that stack is deeper than `maxDepth`. The parser and
every function on the syntax tree recurse once per nested list, so at most that
deep.
-/
structure Limits where
  maxBytes : Nat := 65536
  maxNodes : Nat := 5000
  maxDepth : Nat := 24
  /-- Rules, defaults included. -/
  maxRules : Nat := 256
deriving Inhabited, Repr

/-- An S-expression with the line and column where it starts. -/
inductive Sexp where
  | sym (s : String) (line col : Nat)
  | list (xs : List Sexp) (line col : Nat)
deriving Inhabited, Repr

def Sexp.pos : Sexp → String
  | .sym _ l c | .list _ l c => s!"{l}:{c}"

def Sexp.show : Sexp → String
  | .sym s _ _ => s
  | .list _ _ _ => "(...)"

private def symChar (c : Char) : Bool := c.isAlphanum || "-+<>=".contains c

/-- Split the text into S-expressions, within `lim` (bytes, nodes and depth): a loop over the
characters with a stack of the open lists, no recursion. -/
def readSexps (text : String) (lim : Limits := {}) : Except String (List Sexp) := do
  if text.utf8ByteSize > lim.maxBytes then
    throw s!"the file has {text.utf8ByteSize} bytes, at most {lim.maxBytes} are allowed"
  -- a stack of open lists: start position and the items so far (reversed)
  let mut stack : List (Nat × Nat × List Sexp) := []
  let mut depth := 0
  let mut nodes := 0
  let mut top : List Sexp := []
  let mut line := 1
  let mut col := 1
  -- whether in a comment (up to the end of the line); the word so far and where it starts
  let mut comment := false
  let mut word : Option (String × Nat × Nat) := none
  let mut p := text.startPos
  while true do
    let c? : Option Char := if h : p ≠ text.endPos then some (p.get h) else none
    if h : p ≠ text.endPos then p := p.next h
    -- a word ends at the first character that cannot be part of it, or at the end of the text
    if let some (w, l, k) := word then
      if !(c?.any symChar) then
        let e := Sexp.sym w l k
        match stack with
        | [] => top := e :: top
        | (l', k', items') :: more' => stack := (l', k', e :: items') :: more'
        word := none
    let some c := c? | break
    if c == '\n' then
      line := line + 1; col := 1; comment := false
      continue
    if comment then continue
    if c == ';' then
      comment := true
    else if c == ' ' || c == '\t' || c == '\r' then
      pure ()
    else if c == '(' then
      nodes := nodes + 1
      depth := depth + 1
      if nodes > lim.maxNodes then throw s!"{line}:{col}: more than {lim.maxNodes} nodes"
      if depth > lim.maxDepth then throw s!"{line}:{col}: lists nested more than {lim.maxDepth} deep"
      stack := (line, col, []) :: stack
    else if c == ')' then
      match stack with
      | [] => throw s!"{line}:{col}: unexpected )"
      | (l, k, items) :: more =>
        let e := Sexp.list items.reverse l k
        stack := more
        depth := depth - 1
        match stack with
        | [] => top := e :: top
        | (l', k', items') :: more' => stack := (l', k', e :: items') :: more'
    else if symChar c then
      match word with
      | some (w, l, k) => word := some (w.push c, l, k)
      | none =>
        nodes := nodes + 1
        if nodes > lim.maxNodes then throw s!"{line}:{col}: more than {lim.maxNodes} nodes"
        word := some (c.toString, line, col)
    else throw s!"{line}:{col}: unexpected character {repr c}"
    col := col + 1
  if let (l, k, _) :: _ := stack then throw s!"{l}:{k}: ( is never closed"
  return top.reverse

private def lookup {α : Type} (table : Array (String × α)) (s : String) : Option α :=
  (table.find? (·.1 == s)).map (·.2)

private def bad {α : Type} (e : Sexp) (what : String) : Except String α :=
  throw s!"{e.pos}: expected {what}, got {e.show}"

partial def parseSet (e : Sexp) : Except String SetE := do
  match e with
  | .sym s _ _ =>
    match lookup setAtoms s with
    | some a => return .atom a
    | none => bad e "a card set"
  | .list (.sym op _ _ :: args) _ _ =>
    if let some f := lookup picks op then
      match args with
      | [x] => return .pick f (← parseSet x)
      | _ => throw s!"{e.pos}: {op} takes one card set"
    match op, args with
    | "or", xs@(_ :: _ :: _) => return .union (← xs.mapM parseSet)
    | "and", xs@(_ :: _ :: _) => return .inter (← xs.mapM parseSet)
    | "minus", [a, b] => return .minus (← parseSet a) (← parseSet b)
    | "or", _ | "and", _ => throw s!"{e.pos}: {op} takes at least two card sets"
    | "minus", _ => throw s!"{e.pos}: minus takes two card sets"
    | _, _ => bad e "a card set"
  | _ => bad e "a card set"

partial def parseNum (e : Sexp) : Except String NumE := do
  match e with
  | .sym s _ _ =>
    if let some a := lookup numAtoms s then return .atom a
    if !s.isEmpty && s.all Char.isDigit then
      if s.length > 1 && s.front == '0' then throw s!"{e.pos}: no leading zeros: {s}"
      return .lit s.toNat!
    bad e "a number"
  | .list [.sym "count" _ _, x] _ _ => return .count (← parseSet x)
  | .list [.sym "points" _ _, x] _ _ => return .points (← parseSet x)
  | .list [.sym "+" _ _, a, b] _ _ => return .add (← parseNum a) (← parseNum b)
  | .list [.sym "-" _ _, a, b] _ _ => return .sub (← parseNum a) (← parseNum b)
  | _ => bad e "a number"

partial def parseCond (e : Sexp) : Except String Cond := do
  match e with
  | .sym s _ _ =>
    match lookup boolAtoms s with
    | some a => return .atom a
    | none => bad e "a condition"
  | .list (.sym op _ _ :: args) _ _ =>
    if let some c := lookup cmpOps op then
      match args with
      | [a, b] => return .cmp c (← parseNum a) (← parseNum b)
      | _ => throw s!"{e.pos}: {op} takes two numbers"
    match op, args with
    | "and", xs@(_ :: _ :: _) => return .and (← xs.mapM parseCond)
    | "or", xs@(_ :: _ :: _) => return .or (← xs.mapM parseCond)
    | "not", [c] => return .not (← parseCond c)
    | "any", [s] => return .any (← parseSet s)
    | "and", _ | "or", _ => throw s!"{e.pos}: {op} takes at least two conditions"
    | "not", _ => throw s!"{e.pos}: not takes one condition"
    | "any", _ => throw s!"{e.pos}: any takes one card set"
    | _, _ => bad e "a condition"
  | _ => bad e "a condition"

/-- A list of `(when C A)` ended by `(default A)`. -/
def parseRules {α : Type} (name : String) (act : Sexp → Except String α) (items : List Sexp)
    (head : Sexp) : Except String (RuleList α) := do
  let mut rules := #[]
  let mut dflt : Option α := none
  for it in items do
    if dflt.isSome then throw s!"{it.pos}: nothing may follow the default of {name}"
    match it with
    | .list [.sym "when" _ _, c, a] _ _ => rules := rules.push (← parseCond c, ← act a)
    | .list [.sym "default" _ _, a] _ _ => dflt := some (← act a)
    | _ => bad it "(when CONDITION ACTION) or (default ACTION)"
  let some d := dflt | throw s!"{head.pos}: {name} must end with (default ACTION)"
  return { rules, default := d }

private def parseAct {α : Type} (table : Array (String × α)) (what : String) (e : Sexp) :
    Except String α :=
  match e with
  | .sym s _ _ => match lookup table s with
    | some a => pure a
    | none => bad e what
  | _ => bad e what

/-- Parse a rule set, within `lim` (see `Limits`). -/
def parse (text : String) (lim : Limits := {}) : Except String RuleSet := do
  let mut rs : RuleSet := {}
  let mut last : Int := -1
  for e in ← readSexps text lim do
    let .list (.sym name _ _ :: items) _ _ := e | bad e "a section (game, hand, discard or play)"
    let some k := sections.findIdx? (· == name) | bad e "a section (game, hand, discard or play)"
    if (k : Int) ≤ last then throw s!"{e.pos}: section {name} repeated or out of order (game, hand, discard, play)"
    last := k
    match name with
    | "game" => rs := { rs with game := some (← parseRules name (parseAct gameActs "a game") items e) }
    | "hand" => rs := { rs with hand := some (← parseRules name (parseAct handActs "hand or pickup") items e) }
    | "discard" => rs := { rs with discard := some (← parseRules name parseSet items e) }
    | _ => rs := { rs with play := some (← parseRules name parseSet items e) }
  if rs.game.isNone && (rs.hand.isSome || rs.discard.isSome) then
    throw "hand and discard rules need game rules"
  if rs.game.isNone && rs.play.isNone then throw "a rule set needs game or play rules"
  if rs.ruleCount > lim.maxRules then throw s!"{rs.ruleCount} rules, at most {lim.maxRules} are allowed"
  return rs

/--
Metadata from comment lines at the top of the file: `; key: value`
(such as `; author: Jane Doe`).
-/
def metadata (text : String) : List (String × String) :=
  ((text.splitOn "\n").takeWhile fun l => l.trimAscii.toString.startsWith ";").filterMap fun l =>
    let body := (l.trimAscii.toString.dropWhile (· == ';')).toString.trimAscii.toString
    match body.splitOn ":" with
    | k :: v :: more =>
      let k := k.trimAscii.toString
      if k.isEmpty || !k.all (fun c => c.isAlphanum || c == '-') then none
      else some (k.toLower, (":".intercalate (v :: more)).trimAscii.toString)
    | _ => none

end Skat.RuleSet
