import Skat.Knowledge

/-!
# Game records of the International Skat Server

The ISS publishes all its games (https://skatgame.net/iss/), one record per
line, e.g.

```
(;GM[Skat]...P0[jeff]P1[Montana]P2[vaun]...MV[w <32 cards> 1 18 0 p 2 20 1 p
 2 CH 0 SQ 1 H9 ...]R[d:2 loss v:-96 m:2 bidok p:56 t:5 s:0 z:0 ...] ;)
```

`MV` is a list of `actor action` pairs. Actor `w` (the world) deals 32 cards
(forehand, middlehand, rearhand, skat; seat 0 is forehand) and reveals the
skat. A seat bids a number, holds (`y`), passes (`p`), picks up the skat (`s`),
declares (`G`, `C`, `S`, `H`, `D`, `N` followed by `H`and, `S`chneider,
`Z` schwarz, `O`uvert, then the cards put away and cards shown) or plays a
card such as `CJ` or `HT`. `SC` (claim) and `RE` (resign) end a game early.
-/

namespace Skat.Iss

/-- Parse a card such as `CJ`, `HT`, `D7`. -/
def parseCard? (s : String) : Option Card :=
  match s.toList with
  | [su, r] => do
    let suit ← match su with
      | 'D' => some Suit.diamonds | 'H' => some .hearts | 'S' => some .spades
      | 'C' => some .clubs | _ => none
    let rank ← match r with
      | '7' => some Rank.seven | '8' => some .eight | '9' => some .nine
      | 'T' => some .ten | 'J' => some .jack | 'Q' => some .queen
      | 'K' => some .king | 'A' => some .ace | _ => none
    return Card.mk' suit rank
  | _ => none

/-- Parse a declaration such as `CH`, `G.HT.H7`, `NOH`. -/
def parseContract? (s : String) : Option (Contract × Array Card) := do
  let parts := s.splitOn "."
  let code ← parts.head?
  let letters := code.toList
  let kind ← match letters.head? with
    | some 'G' => some GameKind.grand | some 'C' => some (.suit .clubs)
    | some 'S' => some (.suit .spades) | some 'H' => some (.suit .hearts)
    | some 'D' => some (.suit .diamonds) | some 'N' => some .null | _ => none
  let mods := letters.tail
  unless mods.all (fun c => c == 'H' || c == 'S' || c == 'Z' || c == 'O') do none
  let cards ← parts.tail.toArray.mapM parseCard?
  let ouvert := mods.contains 'O'
  -- ouvert suit and grand games are hand games (ISkO 5.2.6)
  let hand := mods.contains 'H' || (ouvert && kind != .null)
  return (Contract.normalize { kind, hand, ouvert, schneiderAnnounced := mods.contains 'S'
                               schwarzAnnounced := mods.contains 'Z' }, cards)

structure Game where
  id : Nat
  players : Array String
  deal : Deal
  /-- Highest value each seat bid or held. -/
  auction : Vector Nat 3
  bid : Nat
  declarer : Option Seat
  contract : Option Contract
  /-- Cards put away; the original skat in hand games. -/
  skat : CardSet
  /-- Card plays in order. -/
  plays : Array (Seat × Card)
  /-- The game ended by a claim, resignation, timeout, leave or penalty. -/
  incomplete : Bool
  /-- The ISS score of the declarer (`v`), if any. -/
  value : Option Int
deriving Inhabited

private def field (line key : String) : Option String := do
  let rest ← (line.splitOn (key ++ "["))[1]?
  (rest.splitOn "]").head?

/-- Parse one record line. -/
def parseGame? (line : String) : Option Game := do
  let mv ← field line "MV"
  let res := (field line "R").getD ""
  let id := ((field line "ID").bind String.toNat?).getD 0
  let players := #["P0", "P1", "P2"].map fun k => (field line k).getD ""
  let toks := ((mv.splitOn " ").filter (· ≠ "")).toArray
  unless toks.size ≥ 2 && toks[0]! == "w" do none
  let deck ← ((toks[1]!).splitOn ".").toArray.mapM parseCard?
  unless deck.size == 32 do none
  let hands : Vector CardSet 3 :=
    #v[CardSet.ofArray (deck.extract 0 10), CardSet.ofArray (deck.extract 10 20),
       CardSet.ofArray (deck.extract 20 30)]
  let deal : Deal := { hands, skat := CardSet.ofArray (deck.extract 30 32) }
  let mut auction : Vector Nat 3 := #v[0, 0, 0]
  let mut current := 0
  let mut declarer : Option Seat := none
  let mut contract : Option Contract := none
  let mut skat := deal.skat
  let mut plays := #[]
  let mut incomplete := false
  let mut i := 2
  while i + 1 < toks.size do
    let actor := toks[i]!
    let act := toks[i + 1]!
    i := i + 2
    if actor == "w" then continue
    let some k := actor.toNat? | incomplete := true; break
    let seat := seatOf k
    if let some c := parseCard? act then
      plays := plays.push (seat, c)
    else if let some v := act.toNat? then
      current := v
      auction := auction.set seat v
    else if act == "y" then
      auction := auction.set seat current
    else if act == "p" || act == "s" then
      pure ()
    else if let some (c, shown) := parseContract? act then
      declarer := some seat
      contract := some c
      if !c.hand then skat := CardSet.ofArray (shown.extract 0 2)
    else
      -- SC, RE, timeouts and other events end the regular game
      incomplete := true
      break
  let value : Option Int := do
    let w ← (res.splitOn " ").find? (·.startsWith "v:")
    let s := w.drop 2
    if s.startsWith "-" then (s.drop 1).toNat?.map fun n => -(n : Int) else s.toNat?.map (·)
  if res.contains "penalty" || !(res.contains "l:-1") || !(res.contains "to:-1") then
    incomplete := true
  return { id, players, deal, auction, bid := auction.toArray.foldl max 0, declarer, contract
           skat, plays, incomplete, value }

namespace Game

/-- Hands at the start of the card play (after the declarer put the skat away). -/
def startHands (g : Game) : Vector CardSet 3 :=
  match g.declarer, g.contract with
  | some d, some c =>
    if c.hand then g.deal.hands
    else g.deal.hands.set d ((g.deal.hands[d] ∪ g.deal.skat).diff g.skat)
  | _, _ => g.deal.hands

/-- The card play state before the `n`-th card is played. -/
def stateBefore (g : Game) (n : Nat) : Option PlayState := do
  let d ← g.declarer
  let c ← g.contract
  let mut s := PlayState.init c d g.startHands g.skat
  for (seat, card) in g.plays.extract 0 n do
    unless s.toMove == seat && s.legalMoves.contains card do none
    s := s.play card
  return s

/-- What the seat to move sees in a card play state of this game. -/
def viewOf (g : Game) (s : PlayState) : PlayView :=
  let seat := s.toMove
  let c := s.contract
  { seat, hand := s.hands[seat], declarer := s.declarer, contract := c, bid := g.bid
    tricks := s.tricks, trick := s.trick
    skat := if seat == s.declarer && !c.hand then some g.skat else none
    openHand := if c.ouvert then some s.hands[s.declarer] else none
    auction := g.auction }

/-- What the seat to move saw before the `n`-th card. -/
def viewBefore (g : Game) (n : Nat) : Option PlayView :=
  (g.stateBefore n).map g.viewOf

end Game

/-- Players of the ISS that are programs. -/
def bots : List String := ["xskat", "kermit", "zoot", "bernie", "theCount"]

def isBot (name : String) : Bool := bots.contains ((name.splitOn ":").head?.getD name)

end Skat.Iss