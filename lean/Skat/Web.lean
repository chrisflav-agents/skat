import Lean.Data.Json
import Std.Sync.Channel
import Std.Sync.Mutex
import Skat.Engine
import Skat.Human
import Skat.AI.Joint

/-!
# Web table

Plays one deal for the web client of haskweb (`app/templates/js/skat.js`), which
spoke JSON over a websocket with the Haskell version (`Skat.AI.Online`). The
web server starts one table process per deal and relays messages:

- stdin: `SEAT JSON` from the player in seat `SEAT` (0 forehand, 1 middlehand,
  2 rearhand), or `SEAT !reconnect` when that player reconnected; the table
  then sends again everything it sent the seat during this deal.
- stdout: `SEAT JSON` for the player in seat `SEAT`, and at the end
  `result JSON` with the outcome of the deal.

With a joint model of the hidden cards (`Skat.AI.Joint`), the table also sends
each player what the model makes of the cards it cannot see, after the game
is announced and after every card: a `prediction` message with the
probabilities of every hidden card being in each place and the most likely
deals of the hidden cards. When a player is to play, an `advice` message gives
every legal card's chance of winning the game and average tournament score,
solved in deals drawn from the joint model.

In the messages seats are named `Hand1`, `Hand2`, `Hand3`, cards
`{"type": "Jack", "colour": "Clubs"}` and games as in the Haskell version.
-/

namespace Skat.Web

open Lean (Json)
open AI

def seatName (s : Seat) : String := s!"Hand{s.val + 1}"

def rankName : Rank → String
  | .seven => "Seven" | .eight => "Eight" | .nine => "Nine" | .queen => "Queen"
  | .king => "King" | .ten => "Ten" | .ace => "Ace" | .jack => "Jack"

def suitName : Suit → String
  | .diamonds => "Diamonds" | .hearts => "Hearts" | .spades => "Spades" | .clubs => "Clubs"

def cardJson (c : Card) : Json :=
  Json.mkObj [("type", rankName c.rank), ("colour", suitName c.suit)]

def cardOfJson? (j : Json) : Option Card := do
  let t ← (j.getObjValAs? String "type").toOption
  let c ← (j.getObjValAs? String "colour").toOption
  let r ← Rank.all.find? (rankName · == t)
  let s ← Suit.all.find? (suitName · == c)
  return Card.mk' s r

/-- Cards in the order of the game's ranking (grand order before a game is chosen). -/
def cardsJson (kind : GameKind) (cs : CardSet) : Json :=
  Json.arr ((displayOrder kind cs).map cardJson)

/-- The modifier of a suit or grand game as announced. -/
private def announced (c : Contract) : String :=
  if c.ouvert then "Ouvert"
  else if c.schwarzAnnounced then "HandSchwarzAngesagt"
  else if c.schneiderAnnounced then "HandSchneiderAngesagt"
  else if c.hand then "Hand" else "Einfach"

/-- The modifier of a played suit or grand game, including schneider and schwarz reached. -/
private def reached (r : GameResult) : String :=
  let c := r.contract
  let schwarz := r.declarerPoints == 120 || r.declarerPoints == 0
  let schneider := r.declarerPoints ≥ 90 || r.declarerPoints ≤ 30
  if c.ouvert then "Ouvert"
  else if c.schwarzAnnounced then "HandSchwarzAngesagt"
  else if c.schneiderAnnounced then
    if schwarz then "HandSchneiderAngesagtSchwarz" else "HandSchneiderAngesagt"
  else if c.hand then
    if schwarz then "HandSchwarz" else if schneider then "HandSchneider" else "Hand"
  else if schwarz then "Schwarz" else if schneider then "Schneider" else "Einfach"

def gameJson (c : Contract) (modifier : String) : Json :=
  match c.kind with
  | .suit s => Json.mkObj [("game", "colour"), ("modifier", modifier), ("colour", suitName s)]
  | .grand => Json.mkObj [("game", "grand"), ("modifier", modifier)]
  | .null =>
    let name := s!"null{if c.ouvert then "ouvert" else ""}{if c.hand then "hand" else ""}"
    Json.mkObj [("game", name)]

/-- The game chosen in the web client, e.g. `{"game": "colour", "modifier": {"hand": true,
"schneider": true}, "colour": "Clubs"}`. -/
def contractOfJson? (j : Json) : Option Contract := do
  let flag (k : String) : Bool := Id.run do
    let some m := (j.getObjVal? "modifier").toOption | return false
    return ((m.getObjValAs? Bool k).toOption).getD false
  let hand := flag "hand"
  let announcements : Contract → Contract := fun c =>
    { c with hand, schneiderAnnounced := flag "schneider", schwarzAnnounced := flag "schwarz"
             ouvert := flag "ouvert" }
  match ← (j.getObjValAs? String "game").toOption with
  | "colour" =>
    let col ← (j.getObjValAs? String "colour").toOption
    let s ← Suit.all.find? (suitName · == col)
    return announcements { kind := .suit s }
  | "grand" => return announcements { kind := .grand }
  | "null" => return { kind := .null }
  | "nullhand" => return { kind := .null, hand := true }
  | "nullouvert" => return { kind := .null, ouvert := true }
  | "nullouverthand" => return { kind := .null, hand := true, ouvert := true }
  | _ => none

def resultJson (r : GameResult) : Json :=
  let modifier := if r.contract.kind == .null then "" else reached r
  Json.mkObj [("game", gameJson r.contract modifier), ("points", r.score),
    ("single", r.declarerPoints), ("team", Lean.toJson (120 - r.declarerPoints))]

private def query (name : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("query", name) :: fields)

/-- The highest bid below `v`, or 0. -/
private def previousBid (v : Nat) : Nat :=
  (bidValues.filter (· < v)).back?.getD 0

/-- What a player has seen of the deal, rebuilt from the events. -/
structure Seen where
  seat : Seat
  hand : CardSet := ∅
  auction : Vector Nat 3 := #v[0, 0, 0]
  lastBid : Nat := 0
  declarer : Seat := 0
  contract : Option Contract := none
  skat : Option CardSet := none
  /-- The declarer's cards in an ouvert game. -/
  shown : Option CardSet := none
  tricks : Array Trick := #[]
  trick : Trick := { leader := 0, cards := #[] }
deriving Inhabited

namespace Seen

def observe (s : Seen) : Event → Seen
  | .bid b _ (some v) => { s with auction := s.auction.set b v, lastBid := v }
  | .bid _ _ none => s
  | .hold _ l held => if held then { s with auction := s.auction.set l s.lastBid } else s
  | .passedIn => s
  | .declared d c shown => { s with declarer := d, contract := some c, shown }
  | .played p c => Id.run do
    let some contract := s.contract | return s
    let shown := s.shown.map fun (h : CardSet) => if p == s.declarer then h.erase c else h
    let s := { s with hand := if p == s.seat then s.hand.erase c else s.hand, shown }
    let trick := { s.trick with cards := s.trick.cards.push c }
    if trick.cards.size < 3 then return { s with trick }
    let w := (Rules.of contract.kind).trickWinner trick.cards[0]! trick.cards[1]! trick.cards[2]!
    let next : Trick := { leader := trick.seatOf w, cards := #[] }
    return { s with tricks := s.tricks.push trick, trick := next }

def view (s : Seen) : Option PlayView := do
  let contract ← s.contract
  return { seat := s.seat, hand := s.hand, declarer := s.declarer, contract
           bid := s.auction.toArray.foldl max 0, tricks := s.tricks, trick := s.trick
           skat := s.skat, openHand := s.shown, auction := s.auction }

end Seen

/-- The joint model's view of the cards a player cannot see. -/
def predictionJson (m : JointModel) (v : PlayView) (seq seed : Nat) : Option Json := do
  let h := Hidden.ofView v
  if h.cards.isEmpty then none
  let kind := v.contract.kind
  -- canonical swaps the trump suit with clubs, so it is its own inverse
  let canon := canonical kind
  let marginals := h.marginals m 480 seed
  let top := (h.top m 32).extract 0 5
  let hidden := canon (CardSet.ofArray h.cards)
  let cards := (displayOrder kind hidden).map fun c =>
    let i := (canon (CardSet.single c)).min.idx.toNat
    Json.mkObj [("card", cardJson c),
      ("places", Json.arr ((Array.range 3).map fun p => Lean.toJson marginals[p * 32 + i]!))]
  let deals := top.map fun b => Json.mkObj [("prob", Lean.toJson (Float.exp b.logProb)),
    ("hands", Json.arr ((Array.range 3).map fun p => cardsJson kind (canon b.placed[p]!)))]
  let owners := #[seatName (v.seat + 1), seatName (v.seat + 2), "skat"]
  return query "prediction" [("seq", seq), ("owners", Json.arr (owners.map Json.str)),
    ("capacity", Json.arr (h.capacity.toArray.map Lean.toJson)), ("cards", Json.arr cards),
    ("top", Json.arr deals)]

/-- The value of every legal card for the player to move, in deals drawn from the joint model. -/
def adviceJson (m : JointModel) (v : PlayView) (worlds : Nat) : Json :=
  let seed := v.seat.val + 3 * (v.tricks.size * 3 + v.trick.cards.size)
  let values := valueMoves v (jointWorlds m v worlds seed)
  query "advice" [("played", v.tricks.size * 3 + v.trick.cards.size),
    ("moves", Json.arr (values.map fun mv => Json.mkObj [("card", cardJson mv.card),
      ("win", Lean.toJson mv.win), ("score", Lean.toJson mv.score)]))]

/-- A player of the web client. -/
structure Remote where
  agent : Agent
  /-- Send everything sent during this deal again (after the player reconnected). -/
  replay : IO Unit

/-- Wait for an answer `parse` accepts, asking `question` again after every other one. -/
private partial def answer {α : Type} [Inhabited α] (send : Json → IO Unit)
    (inbox : Std.Channel.Sync String) (question : Json) (parse : Json → Option α) : IO α := do
  if let .ok r := Json.parse (← inbox.recv) then
    if let some a := parse r then return a
  send question
  answer send inbox question parse

/--
The player in `seat`, sending with `out` and receiving from `inbox`. Invalid answers are
ignored and the question is asked again.
-/
def remote (seat : Seat) (out : String → IO Unit) (inbox : Std.Channel.Sync String)
    (joint : Option JointModel := none) : IO Remote := do
  let sent ← Std.Mutex.new (#[] : Array String)
  let hand ← IO.mkRef (∅ : CardSet)
  let seen ← IO.mkRef ({ seat } : Seen)
  -- the newest prediction, and how many were started
  let prediction ← Std.Mutex.new (0, (none : Option String))
  let send (j : Json) : IO Unit := sent.atomically do
    let msg := j.compress
    modify (·.push msg)
    out msg
  let predict : IO Unit := do
    let (some m, some v) := (joint, (← seen.get).view) | return
    let seq ← prediction.atomically do
      modify fun (n, p) => (n + 1, p)
      return (← get).1
    let _ ← IO.asTask do
      -- the same samples for the whole deal, so that predictions only move with information
      let some j := predictionJson m v seq seat.val | return
      prediction.atomically do
        if (← get).1 == seq then
          set (seq, some j.compress)
          out j.compress
  let ask {α : Type} [Inhabited α] (j : Json) (parse : Json → Option α) : IO α := do
    send j
    answer send inbox j parse
  let agent : Agent :=
    { name := seatName seat
      newDeal := fun _ cards => do
        sent.atomically (set (#[] : Array String))
        hand.set cards
        seen.set { seat, hand := cards }
        send (query "cards" [("cards", cardsJson .grand cards)])
      bid := fun v min => do
        -- the forehand is asked once more when the others passed: it bids to itself
        let whom : Seat := if v.seat == 1 then 0 else if v.seat == 0 then 0
          else if v.passed[0] then 1 else 0
        let said ← ask (query "bid" [("whom", seatName whom), ("current", previousBid min)])
          fun r => (r.getObjValAs? Nat "bid").toOption
        return if said == 0 then none else some said
      hold := fun v value => do
        let from_ : Seat := if v.seat != 0 || v.history[2] > 0 then 2 else 1
        ask (query "bid_response" [("from", seatName from_), ("bid", value)])
          fun r => (r.getObjValAs? Bool "yesno").toOption
      playHand := fun _ _ =>
        ask (query "play_hand") fun r => (r.getObjValAs? Bool "yesno").toOption
      discard := fun _ twelve bid => do
        let skat := twelve.diff (← hand.get)
        let cs ← ask (query "skat" [("cards", cardsJson .grand skat), ("bid", bid)]) fun r => do
          let cs ← (r.getObjValAs? (Array Json) "cards").toOption
          let cs := CardSet.ofArray (← cs.mapM cardOfJson?)
          if cs.size == 2 && cs.subset twelve then some cs else none
        seen.modify fun s => { s with hand := twelve.diff cs, skat := some cs }
        return cs
      declare := fun _ bid handGame =>
        ask (query "ask_game" [("bid", bid)]) fun r => do
          let c ← contractOfJson? (← (r.getObjVal? "game").toOption)
          -- a game played without the skat must be announced as hand game
          if c.hand == handGame then some c else none
      play := fun v => do
        let kind := v.contract.kind
        let table := (Array.range v.trick.cards.size).map fun i =>
          Json.mkObj [("card", cardJson v.trick.cards[i]!),
            ("pile", Json.mkObj [("owner", seatName (v.trick.seatOf i))])]
        let shown : Json := match v.openHand with
          | some h => if v.seat != v.declarer then cardsJson kind h else Json.null
          | none => Json.null
        let msg := query "choose_card"
          [("hand", cardsJson kind v.hand), ("table", Json.arr table), ("single_hand", shown)]
        -- what the engine would play here, while the player thinks
        if let some m := joint then
          let _ ← IO.asTask (out (adviceJson m v 48).compress)
        ask msg fun r => do
          let c ← cardOfJson? (← (r.getObjVal? "card").toOption)
          if v.legalMoves.contains c then some c else none
      observe := fun e => do
        seen.modify (·.observe e)
        match e with
        | .bid b l value => send (query "bid_event"
            [("bid", match value with | some n => Json.num n | none => "weg"),
             ("reizer", seatName b), ("gereizter", seatName l)])
        | .hold b l held => send (query "response_event"
            [("response", held), ("reizer", seatName b), ("gereizter", seatName l)])
        | .passedIn => send (query "no_game")
        | .declared d c _ =>
          let modifier := if c.kind == .null then "" else announced c
          send (query "start_game" [("game", gameJson c modifier), ("single", seatName d)])
          predict
        | .played s c =>
          send (query "card_played" [("card", Json.mkObj
            [("card", cardJson c), ("pile", Json.mkObj [("owner", seatName s)])])])
          -- the player's own cards say nothing new about the hidden ones
          if s != seat then predict
      finish := fun r => send (query "results" [("result", resultJson r)]) }
  let replay : IO Unit := do
    sent.atomically do for msg in ← get do out msg
    prediction.atomically do if let some msg := (← get).2 then out msg
  return { agent, replay }

/-- Take at least `ms` milliseconds for `act`, so that people can follow the bots. -/
private def atLeast {α : Type} (ms : Nat) (act : IO α) : IO α := do
  let start ← IO.monoMsNow
  let a ← act
  let spent := (← IO.monoMsNow) - start
  if spent < ms then IO.sleep (ms - spent).toUInt32
  return a

/-- An agent taking at least `ms` milliseconds for each decision. -/
def paced (ms : Nat) (a : Agent) : Agent :=
  { a with
    bid := fun v n => atLeast ms (a.bid v n)
    hold := fun v n => atLeast ms (a.hold v n)
    playHand := fun v n => atLeast ms (a.playHand v n)
    discard := fun v cs n => atLeast ms (a.discard v cs n)
    declare := fun v n h => atLeast ms (a.declare v n h)
    play := fun v => atLeast ms (a.play v) }

/-- The cards of a deal, e.g. `forehand ... | middlehand ... | rearhand ... | skat ...`. -/
private def dealString (d : Deal) : String :=
  " | ".intercalate ((List.range 3).map (fun k => toString (d.hands[seatOf k])) ++
    [toString d.skat])

/-- The outcome of a played deal for the web server. -/
def recordJson (r : DealRecord) : Json :=
  let tricks := " | ".intercalate (r.tricks.toList.map fun t =>
    s!"{seatName t.leader}: " ++ " ".intercalate (t.cards.toList.map toString))
  match r.result, r.declarer with
  | some res, some d =>
    Json.mkObj [("passed", false), ("declarer", d.val), ("game", toString res.contract),
      ("score", res.score), ("single", res.declarerPoints),
      ("team", Lean.toJson (120 - res.declarerPoints)), ("deal", dealString r.deal),
      ("skat", toString r.skat), ("tricks", tricks)]
  | _, _ => Json.mkObj [("passed", true), ("deal", dealString r.deal)]

private partial def relay (stdin : IO.FS.Stream)
    (seats : Array (Agent × Option (Std.Channel.Sync String) × Option Remote)) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then IO.Process.exit 0
  match line.trimAscii.toString.splitOn " " with
  | k :: rest =>
    let msg := " ".intercalate rest
    if let some (_, inbox, r) := k.toNat? >>= (seats[·]?) then
      if msg == "!reconnect" then
        if let some r := r then r.replay
      else if let some inbox := inbox then inbox.send msg
  | [] => pure ()
  relay stdin seats

/--
Play one deal with remote players in the seats `humans` and `bot` agents (made from a seed) in
the others, communicating over stdin and stdout. The bots take at least `delay` milliseconds
for each decision; with a `joint` model the players get its predictions of the hidden cards.
-/
def runTable (humans : Array Seat) (bot : Nat → IO Agent) (deal : Deal) (seed : Nat)
    (delay : Nat := 1000) (joint : Option JointModel := none) : IO Unit := do
  let stdout ← IO.getStdout
  let lock ← Std.Mutex.new ()
  let write (line : String) : IO Unit := lock.atomically do
    stdout.putStrLn line
    stdout.flush
  let seatAt (k : Nat) : IO (Agent × Option (Std.Channel.Sync String) × Option Remote) := do
    let s := seatOf k
    if humans.contains s then
      let inbox ← Std.Channel.Sync.new
      let r ← remote s (fun msg => write s!"{k} {msg}") inbox joint
      return (r.agent, some inbox, some r)
    return (paced delay (← bot (seed * 3 + k)), none, none)
  let (s0, s1, s2) := (← seatAt 0, ← seatAt 1, ← seatAt 2)
  let seats := #[s0, s1, s2]
  -- relay the players' messages; the table ends when the web server closes stdin
  let stdin ← IO.getStdin
  let _ ← IO.asTask (prio := .dedicated) (relay stdin seats)
  let agents : Vector Agent 3 := #v[s0.1, s1.1, s2.1]
  let record ← playDeal agents deal
  write s!"result {(recordJson record).compress}"

end Skat.Web