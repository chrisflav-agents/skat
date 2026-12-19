import Lean.Data.Json
import Skat.Agent
import Skat.Solver

/-!
# The submission protocol: notation and messages

Programs that take part in the engine leaderboard talk to the harness in JSON
lines over stdin and stdout (see `docs/protocol.md`). This module holds the
plain notation of the protocol and the JSON form of every message, shared by
the harness (`skat-league`) and the Lean SDK (`Skat.Sdk`).

* Cards are a suit letter (`C`, `S`, `H`, `D`) followed by a rank (`7`, `8`, `9`,
  `10`, `J`, `Q`, `K`, `A`): `CJ`, `H10`, `D7`.
* Seats are numbers: 0 forehand, 1 middlehand, 2 rearhand.
* Game types are strings: a kind (`diamonds`, `hearts`, `spades`, `clubs`,
  `grand`, `null`) followed by a variant: `-hand`, `-hand-schneider`,
  `-hand-schwarz` or `-ouvert` for suit and grand games, `-hand`, `-ouvert` or
  `-hand-ouvert` for null games, or nothing for the plain game.
* Game patterns (what a submission supports) are game types, where `suit`
  stands for any of the four suits, a bare kind (`suit`, `clubs`, `grand`,
  `null`) matches all variants and `<kind>-plain` only the plain game.
-/

namespace Skat.Protocol

open Lean (Json)

/-- The protocol version this code speaks. -/
def version : Nat := 1

/-! ## Notation -/

def suitLetter : Suit → String
  | .diamonds => "D" | .hearts => "H" | .spades => "S" | .clubs => "C"

def cardName (c : Card) : String := suitLetter c.suit ++ c.rank.label

/-- Parse a card in the exact protocol notation (`CJ`, `H10`). -/
def cardOf? (s : String) : Option Card :=
  Card.all.find? (cardName · == s)

def suitKindName : Suit → String
  | .diamonds => "diamonds" | .hearts => "hearts" | .spades => "spades" | .clubs => "clubs"

def kindName : GameKind → String
  | .suit s => suitKindName s
  | .grand => "grand"
  | .null => "null"

/-- Variant suffix of a (normalized) contract. -/
def variantName (c : Contract) : String :=
  match c.kind with
  | .null =>
    match c.hand, c.ouvert with
    | false, false => "" | true, false => "-hand" | false, true => "-ouvert" | true, true => "-hand-ouvert"
  | _ =>
    if !c.hand then ""
    else if c.ouvert then "-ouvert"
    else if c.schwarzAnnounced then "-hand-schwarz"
    else if c.schneiderAnnounced then "-hand-schneider"
    else "-hand"

/-- The game type name of a contract, e.g. `clubs-hand-schneider`. -/
def gameName (c : Contract) : String :=
  let c := c.normalize
  kindName c.kind ++ variantName c

/-- Every variant of a kind, as contracts. -/
def variantsOf (kind : GameKind) : Array Contract :=
  match kind with
  | .null => #[{ kind }, { kind, hand := true }, { kind, ouvert := true },
      { kind, hand := true, ouvert := true }]
  | _ => #[{ kind }, { kind, hand := true }, { kind, hand := true, schneiderAnnounced := true },
      (Contract.normalize { kind, hand := true, schwarzAnnounced := true }),
      (Contract.normalize { kind, hand := true, ouvert := true })]

/-- All 29 game types. -/
def allGames : Array Contract := GameKind.all.flatMap variantsOf

/-- Parse a game type name; only the canonical names are accepted. -/
def gameOf? (s : String) : Option Contract := allGames.find? (gameName · == s)

/-- Coarse group of a game kind: `suit`, `grand` or `null`. -/
def kindGroup : GameKind → String
  | .suit _ => "suit"
  | .grand => "grand"
  | .null => "null"

/-! ## Game patterns -/

/-- A game pattern: kinds it covers and the variant (`none`: all variants). -/
structure Pattern where
  kinds : Array GameKind
  /-- The variant suffix, `""` for the plain game, `none` for all variants. -/
  variant : Option String
deriving Inhabited

private def kindsOf? (s : String) : Option (Array GameKind) :=
  if s == "suit" then some #[.suit .diamonds, .suit .hearts, .suit .spades, .suit .clubs]
  else (GameKind.all.find? (kindName · == s)).map (#[·])

/-- Parse a game pattern such as `suit`, `null-ouvert`, `grand-plain`, `suit-hand`. -/
def patternOf? (s : String) : Option Pattern := do
  let (head, rest) := match s.splitOn "-" with
    | h :: r => (h, r)
    | [] => ("", [])
  let kinds ← kindsOf? head
  match rest with
  | [] => return { kinds, variant := none }
  | ["plain"] => return { kinds, variant := some "" }
  | _ =>
    let variant := "-" ++ "-".intercalate rest
    -- the variant must exist for the kind
    let k := kinds[0]!
    if (variantsOf k).any (variantName · == variant) then return { kinds, variant := some variant }
    else none

def Pattern.matches (p : Pattern) (c : Contract) : Bool :=
  let c := c.normalize
  p.kinds.contains c.kind && (p.variant.all (· == variantName c))

/-- Does any of the patterns match the game type? -/
def supports (ps : Array Pattern) (c : Contract) : Bool := ps.any (·.matches c)

/-! ## JSON helpers -/

def cardsJson (cs : CardSet) : Json := Json.arr (cs.toArray.map fun c => Json.str (cardName c))

def cardArrayJson (cs : Array Card) : Json := Json.arr (cs.map fun c => Json.str (cardName c))

def field? (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

def str? (j : Json) (k : String) : Option String := (j.getObjValAs? String k).toOption

def nat? (j : Json) (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption

def bool? (j : Json) (k : String) : Option Bool := (j.getObjValAs? Bool k).toOption

def isNull (j : Json) (k : String) : Bool :=
  match field? j k with
  | some .null => true
  | _ => false

def seat? (j : Json) (k : String) : Option Seat := do
  let n ← nat? j k
  if h : n < 3 then some ⟨n, h⟩ else none

/-- A list of distinct cards in protocol notation. -/
def cardList? (j : Json) : Option (Array Card) := do
  let .arr xs := j | none
  let cs ← xs.mapM fun x => do
    let .str s := x | none
    cardOf? s
  if (CardSet.ofArray cs).size == cs.size then some cs else none

def cards? (j : Json) (k : String) : Option CardSet := do
  return CardSet.ofArray (← cardList? (← field? j k))

def natArray? (j : Json) (k : String) (n : Nat) : Option (Array Nat) := do
  let .arr xs ← field? j k | none
  if xs.size != n then none
  xs.mapM fun x => (Lean.fromJson? x : Except String Nat).toOption

def boolArray? (j : Json) (k : String) (n : Nat) : Option (Array Bool) := do
  let .arr xs ← field? j k | none
  if xs.size != n then none
  xs.mapM fun x => (Lean.fromJson? x : Except String Bool).toOption

def vec3? {α : Type} (xs : Array α) : Option (Vector α 3) :=
  if h : xs.size = 3 then some ⟨xs, h⟩ else none

def trickJson (t : Trick) : Json :=
  Json.mkObj [("leader", Lean.toJson t.leader.val), ("cards", cardArrayJson t.cards)]

def trick? (j : Json) : Option Trick := do
  let leader ← seat? j "leader"
  let cards ← cardList? (← field? j "cards")
  if cards.size > 3 then none
  return { leader, cards }

def optCardsJson : Option CardSet → Json
  | some cs => cardsJson cs
  | none => .null

def optCards? (j : Json) (k : String) : Option (Option CardSet) :=
  match field? j k with
  | none | some .null => some none
  | some x => (cardList? x).map (some ∘ CardSet.ofArray)

/-! ## Solve requests (open league) -/

/-- What an open-hand position asks for, see `docs/protocol.md`. -/
inductive Goal where
  /-- Final card points of the declarer. -/
  | points
  /-- Can the declarer avoid every trick? (null games) -/
  | noTrick
  /-- Can the declarer take every trick? (schwarz announced) -/
  | allTricks
deriving DecidableEq, Inhabited

def goalOf (c : Contract) : Goal :=
  match Solver.Mode.ofContract c with
  | .points => .points
  | .declarerTrick => .noTrick
  | .defenderTrick => .allTricks

/-- The skat as far as a position needs it: the cards put away. -/
structure SolveRequest where
  position : Solver.Position
  skat : CardSet
deriving Inhabited

def solveFields (r : SolveRequest) : List (String × Json) :=
  let p := r.position
  [("game", Json.str (gameName p.contract)), ("declarer", Lean.toJson p.declarer.val),
   ("hands", Json.arr (p.hands.toArray.map cardsJson)), ("skat", cardsJson r.skat),
   ("trick", trickJson { leader := p.leader, cards := p.table }),
   ("declarer_points", Lean.toJson p.declarerPoints),
   ("declarer_tricks", Lean.toJson p.declarerTricks),
   ("defender_tricks", Lean.toJson p.defenderTricks)]

def solveRequest? (j : Json) : Option SolveRequest := do
  let contract ← gameOf? (← str? j "game")
  let declarer ← seat? j "declarer"
  let .arr hs ← field? j "hands" | none
  let hands ← vec3? (← hs.mapM fun h => (cardList? h).map CardSet.ofArray)
  let skat ← cards? j "skat"
  let trick ← trick? (← field? j "trick")
  return { position := { hands, leader := trick.leader, table := trick.cards, declarer, contract
                         declarerPoints := ← nat? j "declarer_points"
                         declarerTricks := ← nat? j "declarer_tricks"
                         defenderTricks := ← nat? j "defender_tricks" }
           skat }

/-- The exact answer of a position: final declarer points, or 1/0 for the trick goals. -/
def solveValue (p : Solver.Position) : Nat :=
  match goalOf p.contract with
  | .points => (Solver.runFresh (Solver.exactPoints p)).1
  | .noTrick => if (Solver.runFresh (Solver.takesTrick p)).1 then 0 else 1
  | .allTricks => if (Solver.runFresh (Solver.takesTrick p)).1 then 0 else 1

/-! ## Bidding and play requests -/

def auctionFields (v : AuctionView) : List (String × Json) :=
  [("hand", cardsJson v.hand), ("history", Lean.toJson v.history.toArray),
   ("passed", Lean.toJson v.passed.toArray)]

/-- The auction view of a bidding request (`hand` is the field named `cards` for discards). -/
def auctionView? (j : Json) (seat : Seat) : Option AuctionView := do
  let hand ← cards? j "hand"
  let history ← vec3? (← natArray? j "history" 3)
  let passed ← vec3? (← boolArray? j "passed" 3)
  return { seat, hand, history, passed }

def playFields (v : PlayView) : List (String × Json) :=
  [("hand", cardsJson v.hand), ("legal", cardsJson v.legalMoves),
   ("declarer", Lean.toJson v.declarer.val), ("game", Json.str (gameName v.contract)),
   ("bid", Lean.toJson v.bid), ("tricks", Json.arr (v.tricks.map trickJson)),
   ("trick", trickJson v.trick), ("skat", optCardsJson v.skat),
   ("open", optCardsJson v.openHand), ("auction", Lean.toJson v.auction.toArray)]

def playView? (j : Json) (seat : Seat) : Option PlayView := do
  let hand ← cards? j "hand"
  let declarer ← seat? j "declarer"
  let contract ← gameOf? (← str? j "game")
  let bid ← nat? j "bid"
  let .arr ts ← field? j "tricks" | none
  let tricks ← ts.mapM trick?
  let trick ← trick? (← field? j "trick")
  let skat ← optCards? j "skat"
  let openHand ← optCards? j "open"
  let auction ← vec3? (← natArray? j "auction" 3)
  return { seat, hand, declarer, contract, bid, tricks, trick, skat, openHand, auction }

/-! ## Events and results -/

def eventFields : Event → List (String × Json)
  | .bid bidder listener value =>
    [("event", "bid"), ("bidder", Lean.toJson bidder.val), ("listener", Lean.toJson listener.val),
     ("bid", match value with | some v => Lean.toJson v | none => .null)]
  | .hold bidder listener held =>
    [("event", "hold"), ("bidder", Lean.toJson bidder.val), ("listener", Lean.toJson listener.val),
     ("hold", Lean.toJson held)]
  | .passedIn => [("event", "passed_in")]
  | .declared declarer contract shown =>
    [("event", "declared"), ("declarer", Lean.toJson declarer.val),
     ("game", Json.str (gameName contract)), ("open", optCardsJson shown)]
  | .played seat card =>
    [("event", "played"), ("player", Lean.toJson seat.val), ("card", Json.str (cardName card))]

def event? (j : Json) : Option Event := do
  match ← str? j "event" with
  | "bid" =>
    let value ← if isNull j "bid" then some none else (nat? j "bid").map some
    return .bid (← seat? j "bidder") (← seat? j "listener") value
  | "hold" => return .hold (← seat? j "bidder") (← seat? j "listener") (← bool? j "hold")
  | "passed_in" => return .passedIn
  | "declared" =>
    return .declared (← seat? j "declarer") (← gameOf? (← str? j "game")) (← optCards? j "open")
  | "played" => return .played (← seat? j "player") (← cardOf? (← str? j "card"))
  | _ => none

def resultJson (r : GameResult) : Json :=
  Json.mkObj [("declarer", Lean.toJson r.declarer.val), ("game", Json.str (gameName r.contract)),
    ("bid", Lean.toJson r.bid), ("won", Lean.toJson r.won), ("overbid", Lean.toJson r.overbid),
    ("value", Lean.toJson r.value), ("score", Lean.toJson r.score),
    ("declarer_points", Lean.toJson r.declarerPoints), ("matadors", Lean.toJson r.matadors)]

def result? (j : Json) : Option GameResult := do
  return { declarer := ← seat? j "declarer", contract := ← gameOf? (← str? j "game")
           bid := ← nat? j "bid", won := ← bool? j "won", overbid := ← bool? j "overbid"
           value := ← nat? j "value", score := ← (j.getObjValAs? Int "score").toOption
           declarerPoints := ← nat? j "declarer_points", matadors := ← nat? j "matadors" }

end Skat.Protocol
