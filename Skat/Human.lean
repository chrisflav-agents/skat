import Skat.Agent

/-!
# Playing in the terminal
-/

namespace Skat

/-- Cards sorted for display: trumps first, then suits, strongest first. -/
def displayOrder (kind : GameKind) (cs : CardSet) : Array Card :=
  let r := Rules.of kind
  let key (c : Card) : Nat := r.groupOf c * 100 + r.powerOf c
  cs.toArray.qsort fun a b => key a > key b

def showCards (kind : GameKind) (cs : CardSet) : String :=
  " ".intercalate ((displayOrder kind cs).toList.map toString)

private def prompt (msg : String) : IO String := do
  IO.print msg
  (← IO.getStdout).flush
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then throw (IO.userError "end of input")
  return line.trimAscii.toString

private partial def askYesNo (msg : String) : IO Bool := do
  match (← prompt s!"{msg} [y/n] ").toLower with
  | "y" | "yes" | "j" | "ja" => return true
  | "n" | "no" | "nein" => return false
  | _ => askYesNo msg

/-- Bid at least `value`: yes, a higher value (a jump bid), or no to pass. -/
private partial def askBid (msg : String) (value : Nat) : IO (Option Nat) := do
  let input := (← prompt s!"{msg} [y/n or a higher bid] ").toLower
  match input with
  | "y" | "yes" | "j" | "ja" => return some value
  | "n" | "no" | "nein" | "p" | "pass" => return none
  | _ =>
    match input.toNat? with
    | some v => if v ≥ value && bidValues.contains v then return some v else askBid msg value
    | none => askBid msg value

private def parseCards (s : String) : Option (Array Card) :=
  ((s.splitOn " ").filter (· ≠ "")).toArray.mapM Card.parse?

private partial def askCard (msg : String) (allowed : CardSet) (shown : Array Card) : IO Card := do
  let input ← prompt msg
  let byIndex := input.toNat?.bind fun i => shown[i]?
  match byIndex <|> Card.parse? input with
  | some c => if allowed.contains c then return c else askCard msg allowed shown
  | none =>
    IO.println "Enter a card such as CJ, S10, HA, D7 (or its number)."
    askCard msg allowed shown

private partial def askContract (handGame : Bool) : IO Contract := do
  let input ← prompt
    "Game (clubs/spades/hearts/diamonds/grand/null; add ouvert, schneider, schwarz): "
  let words := (input.toLower.splitOn " ").filter (· ≠ "")
  let kind? : Option GameKind := match words.head? with
    | some "clubs" | some "c" => some (.suit .clubs)
    | some "spades" | some "s" => some (.suit .spades)
    | some "hearts" | some "h" => some (.suit .hearts)
    | some "diamonds" | some "d" => some (.suit .diamonds)
    | some "grand" | some "g" => some .grand
    | some "null" | some "n" => some .null
    | _ => none
  match kind? with
  | none => askContract handGame
  | some kind =>
    return Contract.normalize { kind, hand := handGame, ouvert := words.contains "ouvert"
                                schneiderAnnounced := words.contains "schneider"
                                schwarzAnnounced := words.contains "schwarz" }

def humanAgent (name : String) : Agent where
  name
  newDeal := fun seat hand => do
    IO.println s!"\nNew deal. You are {seat.name}."
    IO.println s!"Your cards: {showCards (.suit .clubs) hand}"
  bid := fun v value => askBid s!"Your cards: {showCards (.suit .clubs) v.hand}\nBid {value}?" value
  hold := fun _ value => askYesNo s!"Hold {value}?"
  playHand := fun _ bid => askYesNo s!"You won the auction at {bid}. Play hand (without the skat)?"
  discard := fun _ twelve _ => do
    let rec loop : Nat → IO CardSet
      | 0 => pure ∅
      | fuel + 1 => do
        IO.println s!"Your twelve cards: {showCards (.suit .clubs) twelve}"
        match parseCards (← prompt "Two cards to put away: ") with
        | some cs =>
          let d := CardSet.ofArray cs
          if d.size == 2 && d.subset twelve then return d else loop fuel
        | none => loop fuel
    loop 100
  declare := fun v _ handGame => do
    IO.println s!"Your cards: {showCards (.suit .clubs) v.hand}"
    askContract handGame
  play := fun v => do
    let kind := v.contract.kind
    let shown := displayOrder kind v.hand
    if let some h := v.openHand then
      if v.seat != v.declarer then IO.println s!"Declarer's open cards: {showCards kind h}"
    let table := " ".intercalate (v.trick.cards.toList.map toString)
    IO.println s!"Table: {if table.isEmpty then "(you lead)" else table}"
    let numbered := (Array.range shown.size).toList.map fun i =>
      let c := shown[i]!
      if v.legalMoves.contains c then s!"{i}:{c}" else s!"({c})"
    IO.println s!"Your cards: {" ".intercalate numbered}"
    askCard "Play: " v.legalMoves shown
  finish := fun r => IO.println r.describe

end Skat