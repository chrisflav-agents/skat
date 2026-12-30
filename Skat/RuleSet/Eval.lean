import Skat.Agent
import Skat.RuleSet.Syntax

/-!
# The rule language: interpreter

Every decision builds a `Ctx` of what the seat can see, then goes through the
rules of its list in order: the first rule whose condition holds and whose
action is legal decides. An action that is not legal (a card the seat may not
play, a set without cards, a game whose value does not reach the bid, `pass`
after the auction) makes its rule fall through. If even the default falls
through, a fixed last resort decides (see `docs/rules.md`).

Everything is a pure function of the context: the interpreter has no state
apart from the game the `game` rules chose when the declarer put the skat
away, and no randomness.
-/

namespace Skat.RuleSet

/-- What a seat can see at a decision, in the terms of the vocabulary. -/
structure Ctx where
  /-- The rules of the game, which order the cards (in `game` rules: the long suit game). -/
  rules : Rules
  hand : CardSet
  legal : CardSet
  trumps : CardSet
  /-- The plain cards of each suit (index `Suit.toNat`). -/
  suits : Vector CardSet 4
  longSuit : CardSet
  played : CardSet := ∅
  out : CardSet
  trick : CardSet := ∅
  skat : CardSet := ∅
  lead : CardSet := ∅
  beats : CardSet := CardSet.full
  masters : CardSet
  declarerVoid : CardSet := ∅
  partnerVoid : CardSet := ∅
  trickPos : Nat := 0
  tricks : Nat := 0
  bid : Nat
  myPoints : Nat := 0
  theirPoints : Nat := 0
  declarer : Bool
  last : Bool := false
  partnerWinning : Bool := false
  declarerToPlay : Bool := false
  game : Option Contract
  forehand : Bool
deriving Inhabited

/-! ## Card order -/

/-- The order of `highest` and `lowest`: trumps above plain cards, then strength, then suit. -/
def Ctx.key (x : Ctx) (c : Card) : Nat :=
  (if x.rules.isTrump c then 1000 else 0) + 10 * x.rules.powerOf c + c.suit.toNat

def Ctx.lowest (x : Ctx) (s : CardSet) : Option Card :=
  s.foldl (fun acc c => match acc with
    | some b => if x.key c < x.key b then some c else some b
    | none => some c) none

def Ctx.highest (x : Ctx) (s : CardSet) : Option Card :=
  s.foldl (fun acc c => match acc with
    | some b => if x.key c > x.key b then some c else some b
    | none => some c) none

/-- Most card points; among those the lowest. -/
def Ctx.richest (x : Ctx) (s : CardSet) : Option Card :=
  s.foldl (fun acc c => match acc with
    | some b => if c.points > b.points || (c.points == b.points && x.key c < x.key b) then some c else some b
    | none => some c) none

/-- Fewest card points; among those the lowest. -/
def Ctx.poorest (x : Ctx) (s : CardSet) : Option Card :=
  s.foldl (fun acc c => match acc with
    | some b => if c.points < b.points || (c.points == b.points && x.key c < x.key b) then some c else some b
    | none => some c) none

/-- The groups in the order of ties for `longest` and `shortest`: trump, then clubs to diamonds. -/
def groupOrder : Array Nat := #[trumpGroup, 3, 2, 1, 0]

/-- The cards of `s` in the group (trump or a plain suit) where `s` has the most (`longest`)
or the fewest but at least one (`shortest`). -/
def Ctx.byGroup (x : Ctx) (s : CardSet) (longest : Bool) : CardSet := Id.run do
  let mut best : Option (Nat × CardSet) := none
  for g in groupOrder do
    let part := s ∩ x.rules.groupMask[g]!
    let n := part.size
    if n == 0 then continue
    match best with
    | none => best := some (n, part)
    | some (m, _) => if (longest && n > m) || (!longest && n < m) then best := some (n, part)
  return (best.map (·.2)).getD ∅

/-! ## Expressions -/

def Ctx.atom (x : Ctx) : SetAtom → CardSet
  | .hand => x.hand | .legal => x.legal | .trumps => x.trumps | .played => x.played
  | .out => x.out | .trick => x.trick | .skat => x.skat
  | .jacks => CardSet.jacks | .aces => CardSet.ofRank .ace | .tens => CardSet.ofRank .ten
  | .kings => CardSet.ofRank .king | .queens => CardSet.ofRank .queen
  | .nines => CardSet.ofRank .nine | .eights => CardSet.ofRank .eight
  | .sevens => CardSet.ofRank .seven
  | .clubs => x.suits[3] | .spades => x.suits[2] | .hearts => x.suits[1] | .diamonds => x.suits[0]
  | .lead => x.lead | .beats => x.beats | .masters => x.masters | .longSuit => x.longSuit
  | .declarerVoid => x.declarerVoid | .partnerVoid => x.partnerVoid

private def one (c : Option Card) : CardSet := (c.map CardSet.single).getD ∅

/--
Evaluation within a budget of steps, one per node of an expression evaluated:
a decision that needs more than its budget stops (`throw ()`) and the last
resort decides instead.
-/
abbrev EvalM := EStateM Unit Nat

/-- The steps a decision may take by default: as many as a rule file may have nodes
(`Limits.maxNodes`). A decision evaluates every node of its list at most once, and every node
evaluated is a node of the file, so no rule set read from a file within the bounds runs out. -/
def defaultSteps : Nat := 5000

@[inline] def tick : EvalM Unit := do
  let n ← get
  if n == 0 then throw ()
  set (n - 1)

partial def Ctx.set (x : Ctx) (e : SetE) : EvalM CardSet := do
  tick
  match e with
  | .atom a => return x.atom a
  | .union xs => xs.foldlM (fun acc e => return acc ∪ (← x.set e)) ∅
  | .inter xs => match xs with
    | [] => return ∅
    | e :: es => es.foldlM (fun acc e => return acc ∩ (← x.set e)) (← x.set e)
  | .minus a b => return (← x.set a).diff (← x.set b)
  | .pick f s =>
    let s ← x.set s
    return match f with
    | .highest => one (x.highest s) | .lowest => one (x.lowest s)
    | .richest => one (x.richest s) | .poorest => one (x.poorest s)
    | .longest => x.byGroup s true | .shortest => x.byGroup s false

partial def Ctx.num (x : Ctx) (e : NumE) : EvalM Nat := do
  tick
  match e with
  | .lit n => return n
  | .atom .trickPos => return x.trickPos
  | .atom .tricks => return x.tricks
  | .atom .bid => return x.bid
  | .atom .myPoints => return x.myPoints
  | .atom .theirPoints => return x.theirPoints
  | .count s => return (← x.set s).size
  | .points s => return (← x.set s).points
  | .add a b => return (← x.num a) + (← x.num b)
  -- natural numbers: `(- 3 5)` is 0
  | .sub a b => return (← x.num a) - (← x.num b)

def Ctx.boolAtom (x : Ctx) : BoolAtom → Bool
  | .declarer => x.declarer
  | .leading => x.trickPos == 0
  | .last => x.last
  | .partnerWinning => x.partnerWinning
  | .declarerToPlay => x.declarerToPlay
  | .suitGame => x.game.any fun c => match c.kind with | .suit _ => true | _ => false
  | .grandGame => x.game.any (·.kind == .grand)
  | .nullGame => x.game.any (·.kind == .null)
  | .handGame => x.game.any (·.hand)
  | .forehand => x.forehand

partial def Ctx.cond (x : Ctx) (e : Cond) : EvalM Bool := do
  tick
  match e with
  | .atom a => return x.boolAtom a
  | .and xs => xs.allM x.cond
  | .or xs => xs.anyM x.cond
  | .not c => return !(← x.cond c)
  | .cmp op a b =>
    let (a, b) := (← x.num a, ← x.num b)
    return match op with
    | .lt => a < b | .le => a ≤ b | .eq => a == b | .ge => a ≥ b | .gt => a > b
  | .any s => return !(← x.set s).isEmpty

/-- What the rules of a list decide: an action, none of them (every one fell through), or
nothing within the step budget. -/
inductive Decision (β : Type) where
  | rule (b : β)
  | none
  | exhausted
deriving Inhabited, BEq, Repr

/-- The decision if the rules made one, else `dflt`; and whether they ran out of steps. -/
def Decision.getD {β : Type} : Decision β → β → β × Bool
  | .rule b, _ => (b, false)
  | .none, d => (d, false)
  | .exhausted, d => (d, true)

/-- The first rule whose condition holds and whose action `legal` accepts, else the default
if accepted, within `steps`. -/
def RuleList.decide {α β : Type} (l : RuleList α) (x : Ctx) (legal : α → EvalM (Option β))
    (steps : Nat := defaultSteps) : Decision β :=
  let run : EvalM (Option β) := do
    for (c, a) in l.rules do
      if ← x.cond c then
        if let some b ← legal a then return some b
    legal l.default
  match run.run steps with
  | .ok (some b) _ => .rule b
  | .ok none _ => .none
  | .error _ _ => .exhausted

/-- A card action: the lowest card of the set, if it is allowed. -/
def Ctx.cardOf (x : Ctx) (allowed : CardSet) (e : SetE) : EvalM (Option Card) := do
  let some c := x.lowest (← x.set e) | return none
  return if allowed.contains c then some c else none

/-! ## Contexts -/

/-- Plain cards per suit under the rules of `kind`. -/
def suitsOf (r : Rules) : Vector CardSet 4 :=
  #v[(CardSet.ofSuit .diamonds).diff r.trumps, (CardSet.ofSuit .hearts).diff r.trumps,
     (CardSet.ofSuit .spades).diff r.trumps, (CardSet.ofSuit .clubs).diff r.trumps]

/-- The suit with the most of `cards` among `suits` (ties: clubs, spades, hearts, diamonds). -/
def longestOf (suits : Vector CardSet 4) (cards : CardSet) : Suit := Id.run do
  let mut best := Suit.clubs
  let mut n := (cards ∩ suits[3]).size
  for s in [Suit.spades, .hearts, .diamonds] do
    let m := (cards ∩ suits[s.toNat]!).size
    if m > n then
      best := s
      n := m
  return best

/-- Cards no card of `out` beats within their group. -/
def mastersOf (r : Rules) (out : CardSet) : CardSet :=
  CardSet.full.foldl (fun acc c =>
    let rivals := out ∩ r.groupMask[r.groupOf c]!
    if rivals.foldl (fun b d => b || r.powerOf d > r.powerOf c) false then acc else acc.insert c) ∅

/--
The context of `game` rules for `cards` (ten or twelve): suits are their seven
non-jack cards, `long-suit` the suit with most of them, and the order and
`trumps` are those of the long suit game.
-/
def gameCtx (cards : CardSet) (bid : Nat) (forehand : Bool) (skat : CardSet := ∅) : Ctx :=
  let plain := suitsOf (Rules.of .grand)
  let s := longestOf plain cards
  let rules := Rules.of (.suit s)
  let out := (CardSet.full.diff cards).diff skat
  { rules, hand := cards, legal := cards, trumps := rules.trumps, suits := plain
    longSuit := plain[s.toNat]!, out, skat, masters := mastersOf rules out, bid
    declarer := true, game := none, forehand }

/-- The context of `hand` and `discard` rules: the game `c` chosen, `cards` in hand. -/
def declarerCtx (c : Contract) (cards : CardSet) (bid : Nat) (forehand : Bool) (skat : CardSet) : Ctx :=
  let rules := Rules.of c.kind
  let suits := suitsOf rules
  let out := (CardSet.full.diff cards).diff skat
  { rules, hand := cards, legal := cards, trumps := rules.trumps, suits
    longSuit := suits[(longestOf suits cards).toNat]!, out, skat
    masters := mastersOf rules out, bid, declarer := true, game := some c, forehand }

/-- The context of a card to play. -/
def playCtx (v : PlayView) : Ctx := Id.run do
  let rules := v.rules
  let suits := suitsOf rules
  let played := v.played
  let skat := v.skat.getD ∅
  let out := ((CardSet.full.diff v.hand).diff played).diff skat
  let isDecl := v.seat == v.declarer
  let partner : Seat := if v.seat + 1 == v.declarer then v.seat + 2 else v.seat + 1
  let shown := v.shownOut
  let trickCards := v.trick.cards
  let pos := trickCards.size
  -- the winning card of the current trick and its seat
  let mut win : Option (Card × Seat) := none
  for i in [0:pos] do
    let c := trickCards[i]!
    match win with
    | none => win := some (c, v.trick.seatOf i)
    | some (w, _) => if rules.beats c w then win := some (c, v.trick.seatOf i)
  let beats := match win with
    | none => CardSet.full
    | some (w, _) => CardSet.full.foldl (fun acc c => if rules.beats c w then acc.insert c else acc) ∅
  let (dpts, _, _) := v.declarerScore
  let total := v.tricks.foldl (fun acc t => acc + (CardSet.ofArray t.cards).points) 0
  let dpts := dpts + (if isDecl && v.contract.kind != .null then skat.points else 0)
  let fpts := total - (dpts - (if isDecl && v.contract.kind != .null then skat.points else 0))
  -- does the declarer play after this seat in the current trick?
  let declPos := (List.range 3).find? (fun i => v.trick.seatOf i == v.declarer)
  return {
    rules, hand := v.hand, legal := v.legalMoves, trumps := rules.trumps, suits
    longSuit := suits[(longestOf suits v.hand).toNat]!, played, out
    trick := CardSet.ofArray trickCards, skat
    lead := match v.trick.lead? with | some l => rules.followMask l | none => ∅
    beats, masters := mastersOf rules out
    declarerVoid := if isDecl then ∅ else shown[v.declarer]
    partnerVoid := if isDecl then ∅ else shown[partner]
    trickPos := pos, tricks := v.tricks.size, bid := v.bid
    myPoints := if isDecl then dpts else fpts
    theirPoints := if isDecl then fpts else dpts
    declarer := isDecl, last := pos == 2
    partnerWinning := !isDecl && win.any (fun (_, s) => s != v.declarer)
    declarerToPlay := !isDecl && declPos.any (· > pos)
    game := some v.contract, forehand := v.seat == 0 }

/-! ## Decisions -/

def contractOf (a : GameAct) (cards : CardSet) (hand : Bool) : Option Contract :=
  let k : Option GameKind := match a with
    | .clubs => some (.suit .clubs) | .spades => some (.suit .spades)
    | .hearts => some (.suit .hearts) | .diamonds => some (.suit .diamonds)
    | .grand => some .grand | .null => some .null
    | .longSuit => some (.suit (longestOf (suitsOf (Rules.of .grand)) cards))
    | .pass => none
  k.map fun kind => { kind, hand }

/--
The game of the `game` rules for `cards` at `bid`: `none` to pass. A game falls
through if its value with these cards (no schneider) is below the bid; `pass`
falls through unless `mayPass`.
-/
def chooseGame (l : RuleList GameAct) (cards : CardSet) (bid : Nat) (hand mayPass forehand : Bool)
    (skat : CardSet := ∅) (steps : Nat := defaultSteps) : Decision (Option Contract) :=
  l.decide (gameCtx cards bid forehand skat) (steps := steps) fun a => pure <|
    match contractOf a cards hand with
    | none => if mayPass then some none else none
    | some c => if biddableValue c cards ≥ bid then some (some c) else none

/-- The last resort of a declaration: the suit game with the most trumps. -/
def lastResortGame (cards : CardSet) (hand : Bool) : Contract := Id.run do
  let mut best := Suit.clubs
  let mut n := 0
  for s in [Suit.clubs, .spades, .hearts, .diamonds] do
    let m := (cards ∩ (Rules.of (.suit s)).trumps).size
    if m > n then
      best := s
      n := m
  return { kind := .suit best, hand }

/-- The game to declare: from the rules, else the last resort; and whether the rules ran out
of steps. -/
def declareGame (l : RuleList GameAct) (cards : CardSet) (bid : Nat) (hand forehand : Bool)
    (skat : CardSet := ∅) (steps : Nat := defaultSteps) : Contract × Bool :=
  match chooseGame l cards bid hand false forehand skat steps with
  | .rule (some c) => (c, false)
  | .exhausted => (lastResortGame cards hand, true)
  | _ => (lastResortGame cards hand, false)

/-- Do the `game` rules bid `value` with a ten-card hand: do they name a game worth `value`?
(Out of steps: pass.) And whether they ran out of steps. -/
def wantsBid (l : RuleList GameAct) (cards : CardSet) (value : Nat) (forehand : Bool)
    (steps : Nat := defaultSteps) : Bool × Bool :=
  match chooseGame l cards value false true forehand (steps := steps) with
  | .rule (some _) => (true, false)
  | .exhausted => (false, true)
  | _ => (false, false)

/-- Two cards to put away from `twelve` for game `c`; and whether the rules ran out of steps. -/
def discardTwo (l : Option (RuleList SetE)) (c : Contract) (twelve : CardSet) (bid : Nat)
    (forehand : Bool) (skat : CardSet) (steps : Nat := defaultSteps) : CardSet × Bool := Id.run do
  let mut left := twelve
  let mut away : CardSet := ∅
  let mut exhausted := false
  for _ in [0:2] do
    let x := declarerCtx c left bid forehand skat
    -- the last resort: the lowest card
    let lowest := (x.lowest left).getD left.min
    let (card, out) := match l with
      | some l => (l.decide x (x.cardOf left) steps).getD lowest
      | none => (lowest, false)
    exhausted := exhausted || out
    left := left.erase card
    away := away.insert card
  return (away, exhausted)

/-- The card to play: from the rules, else the lowest legal card; and whether the rules ran
out of steps. -/
def playCard (l : RuleList SetE) (v : PlayView) (steps : Nat := defaultSteps) : Card × Bool :=
  let x := playCtx v
  (l.decide x (x.cardOf x.legal) steps).getD ((x.lowest x.legal).getD x.legal.min)

/-- Play a hand game? And whether the rules ran out of steps (then: pick up). -/
def playsHand (l : Option (RuleList HandAct)) (c : Contract) (cards : CardSet) (bid : Nat)
    (forehand : Bool) (steps : Nat := defaultSteps) : Bool × Bool :=
  match l with
  | none => (false, false)
  | some l => (l.decide (declarerCtx c cards bid forehand ∅) (fun a => pure (some (a == .hand))) steps).getD false

/--
The agent of a rule set. Phases without rules (no `game` rules, no `play`
rules) are played by `other`, which sees every event. Every decision may take
`steps` (see `EvalM`); a decision that runs out of them is made by the last
resort and reported to `exhausted` with the name of its request.
-/
def agent (name : String) (rs : RuleSet) (other : Agent) (steps : Nat := defaultSteps)
    (exhausted : String → IO Unit := fun _ => pure ()) : IO Agent := do
  let chosen ← IO.mkRef (none : Option Contract)
  let skatRef ← IO.mkRef (∅ : CardSet)
  -- the ten cards dealt: the skat is what the twelve have more
  let dealt ← IO.mkRef (∅ : CardSet)
  let fh (v : AuctionView) : Bool := v.seat == 0
  let report {α : Type} (ty : String) : α × Bool → IO α
    | (a, out) => do
      if out then exhausted ty
      return a
  let biddingAgent : Agent := match rs.game with
    | none => other
    | some g => {
        name
        bid := fun v min => do
          return if ← report "bid" (wantsBid g v.hand min (fh v) steps) then some min else none
        hold := fun v value => report "hold" (wantsBid g v.hand value (fh v) steps)
        -- two steps, each with its budget, reported once if either runs out
        playHand := fun v bid => do
          let (c, out) := declareGame g v.hand bid true (fh v) (steps := steps)
          let (h, out') := playsHand rs.hand c v.hand bid (fh v) steps
          report "hand_game" (h, out || out')
        discard := fun v twelve bid => do
          let skat := twelve.diff (← dealt.get)
          let (c, out) := declareGame g twelve bid false (fh v) skat steps
          chosen.set (some c)
          skatRef.set skat
          let (away, out') := discardTwo rs.discard c twelve bid (fh v) skat steps
          report "discard" (away, out || out')
        declare := fun v bid hand => do
          if hand then return ← report "declare" (declareGame g v.hand bid true (fh v) (steps := steps))
          match ← chosen.get with
          | some c => return c
          | none => report "declare" (declareGame g v.hand bid false (fh v) (← skatRef.get) steps)
        play := other.play }
  let play : PlayView → IO Card := match rs.play with
    | none => other.play
    | some l => fun v => report "play" (playCard l v steps)
  return { name
           newDeal := fun s h => do chosen.set none; skatRef.set ∅; dealt.set h; other.newDeal s h
           bid := biddingAgent.bid, hold := biddingAgent.hold, playHand := biddingAgent.playHand
           discard := biddingAgent.discard, declare := biddingAgent.declare
           play
           observe := other.observe, finish := other.finish }

end Skat.RuleSet
