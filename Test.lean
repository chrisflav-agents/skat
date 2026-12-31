import Skat
import Skat.League.Manifest
import Skat.League.Client
import Skat.League.Site
import Skat.League.Tournament
import Skat.League.Ranking
import Skat.League.CrossPlay
import Skat.League.Assets
import Skat.League.Sandbox
import Skat.League.Play
import Skat.League.Distill
import Skat.League.Frontier

open Skat Skat.Solver

/-! Test suite: rules, scoring, solver against brute force, sampling and full games. -/

structure Tally where
  passed : Nat := 0
  failed : Nat := 0

abbrev TestM := StateT Tally IO

def check (name : String) (ok : Bool) (detail : String := "") : TestM Unit := do
  if ok then modify fun t => { t with passed := t.passed + 1 }
  else
    modify fun t => { t with failed := t.failed + 1 }
    IO.println s!"FAIL {name} {detail}"

def card! (s : String) : Card := (Card.parse? s).getD default

def cards! (s : String) : CardSet := CardSet.ofList ((s.splitOn " ").map card!)

/-- Brute-force minimax over a position: final declarer points (points mode). -/
partial def bruteForcePoints (p : Position) : Nat :=
  if p.isOver then p.declarerPoints
  else
    let vals := p.legalMoves.toArray.map fun c => bruteForcePoints (p.play c)
    if p.toMove == p.declarer then vals.foldl max 0 else vals.foldl min 120

/-- Brute force: does the side named by the mode take a trick under best play? -/
partial def bruteForceTrick (p : Position) : Bool :=
  let taken : Bool := match Mode.ofContract p.contract with
    | .declarerTrick => p.declarerTricks > 0
    | _ => p.defenderTricks > 0
  if taken then true
  else if p.isOver then false
  else
    let vals := p.legalMoves.toArray.map fun c => bruteForceTrick (p.play c)
    let defMax := p.toMove != p.declarer
    if defMax then vals.any id else vals.all id

/-- A random position with `k` complete tricks left (plus a partial trick). -/
def randomPosition (g : Rng) (k : Nat) : Position × Rng := Id.run do
  let (deal, g) := Deal.random g
  let (kindIdx, g) := g.below 6
  let (decl, g) := g.below 3
  let kind := GameKind.all[kindIdx]!
  let contract : Contract := { kind }
  let declarer := seatOf decl
  let s := PlayState.init contract declarer deal.hands deal.skat
  let mut p := Position.ofState s
  let mut g := g
  let (extra, g') := g.below 3
  g := g'
  for _ in [0:(10 - k) * 3 + extra] do
    let moves := p.legalMoves.toArray
    let (i, g') := g.below moves.size
    g := g'
    p := p.play moves[i]!
  -- keep null positions where the declarer has not yet taken a trick interesting
  return (p, g)

def testRules : TestM Unit := do
  let spades := Rules.of (.suit .spades)
  let grand := Rules.of .grand
  let null := Rules.of .null
  check "jack beats trump ace" (spades.beats (card! "DJ") (card! "SA"))
  check "club jack highest" (spades.beats (card! "CJ") (card! "SJ"))
  check "trump beats plain ace" (spades.beats (card! "S7") (card! "HA"))
  check "ten beats king" (spades.beats (card! "H10") (card! "HK"))
  check "off suit loses" (!spades.beats (card! "DA") (card! "H7"))
  check "grand: suit ace not trump" (!grand.isTrump (card! "SA"))
  check "null: king beats ten" (null.beats (card! "HK") (card! "H10"))
  check "null: jack follows its suit" (null.groupOf (card! "HJ") == null.groupOf (card! "H7"))
  -- the Haskell version compared jacks by suit in null games regardless of the lead
  check "null: off suit jack loses" (!null.beats (card! "CJ") (card! "HJ"))
  check "null: no trumps" (null.trumps.isEmpty)
  let hand := cards! "SJ S7 HA H10"
  check "must follow trump with jack" (spades.legal hand (some (card! "SA")) == cards! "SJ S7")
  check "jack is not a heart" (spades.legal (cards! "HJ D7") (some (card! "HA")) == cards! "HJ D7")
  check "trick winner" (spades.trickWinner (card! "HA") (card! "H10") (card! "S7") == 2)
  check "32 cards" (Card.all.size == 32 && CardSet.full.points == 120)
  check "parse" ((Card.parse? "c10").map toString == some "♣10")

def testScoring : TestM Unit := do
  -- with 2 (clubs, spades jacks), game 3, hand 4: clubs hand = 4 * 12 = 48
  let cards := cards! "CJ SJ CA C10 C7 HA H10 DA D10 D7 S7 S8"
  check "matadors with 2" (matadors (.suit .clubs) cards == 2)
  check "matadors without 4" (matadors .grand (cards! "CA C10 DA") == 4)
  let r := scoreGame { kind := .suit .clubs, hand := true } 0 18 cards
    { declarerPoints := 70, declarerTricks := 6, defenderTricks := 4 }
  check "clubs hand value" (r.won && r.value == 48 && r.score == 48) s!"{repr r}"
  let r := scoreGame { kind := .grand } 1 18 (cards! "CA C10 DA")
    { declarerPoints := 95, declarerTricks := 8, defenderTricks := 2 }
  check "grand without 4 schneider" (r.won && r.value == (4 + 2) * 24) s!"{repr r}"
  let r := scoreGame { kind := .suit .diamonds } 0 36 (cards! "CJ DA")
    { declarerPoints := 70, declarerTricks := 6, defenderTricks := 4 }
  check "overbid" (!r.won && r.overbid && r.value == 36 && r.score == -72) s!"{repr r}"
  let r := scoreGame { kind := .null } 2 23 ∅
    { declarerPoints := 0, declarerTricks := 0, defenderTricks := 10 }
  check "null won" (r.won && r.score == 23)
  check "lost game tournament points"
    ((scoreGame { kind := .null } 2 23 ∅
      { declarerPoints := 2, declarerTricks := 1, defenderTricks := 0 }).tournamentPoints
      == #[40, 40, -96])
  -- worked examples of the ISkO
  let all10 := { declarerPoints := 120, declarerTricks := 10, defenderTricks := 0 : PlayOutcome }
  let r := scoreGame (Contract.normalize { kind := .suit .clubs, hand := true, ouvert := true }) 0
    18 (cards! "CJ SJ CA") all10
  check "5.2.6 clubs ouvert with 2" (r.won && r.value == 108) s!"{repr r}"
  let r := scoreGame (Contract.normalize { kind := .grand, hand := true, ouvert := true }) 0 18
    (cards! "CJ SJ HJ DJ") all10
  check "5.2.6 grand ouvert with 4" (r.won && r.value == 264) s!"{repr r}"
  let won70 := { declarerPoints := 70, declarerTricks := 6, defenderTricks := 4 : PlayOutcome }
  let r := scoreGame { kind := .suit .hearts } 0 50 (cards! "CJ HA") won70
  check "5.4.1 hearts with 1 overbid" (r.overbid && r.score == -100) s!"{repr r}"
  let r := scoreGame { kind := .suit .clubs } 0 59 (cards! "SJ CA") won70
  check "5.4.1 clubs without 1 overbid" (r.overbid && r.score == -120) s!"{repr r}"
  let r := scoreGame { kind := .suit .hearts, hand := true } 0 36 (cards! "CJ HA") won70
  check "5.4.2 hearts hand overbid" (r.overbid && r.score == -80) s!"{repr r}"
  let c := Contract.normalize { kind := .suit .spades, hand := true, schneiderAnnounced := true }
  let r := scoreGame c 0 18 (cards! "CJ SA") won70
  check "schneider announced, not reached" (!r.won && r.value == 55 && r.score == -110)
    s!"{repr r}"
  let r := scoreGame c 0 18 (cards! "CJ SA") all10
  check "schneider announced, schwarz reached" (r.won && r.value == 66) s!"{repr r}"
  let c := Contract.normalize { kind := .grand, hand := true, schwarzAnnounced := true }
  let oneTrick := { declarerPoints := 110, declarerTricks := 9, defenderTricks := 1 : PlayOutcome }
  check "schwarz announced lost on one trick" (!(scoreGame c 0 18 (cards! "CJ") oneTrick).won)
  check "schwarz implies schneider announced" c.schneiderAnnounced
  let r := invalidNullResult { kind := .null } 0 30 (cards! "CA D7")
  check "3.4.4 null below the bid" (!r.won && r.score == -120 && r.contract.kind == .suit .clubs)
    s!"{repr r}"
  check "bid values" (bidValues.take 6 == #[18, 20, 22, 23, 24, 27] && bidValues.back? == some 264)

def testSolver : TestM Unit := do
  let mut g := Rng.ofSeed 7
  for i in [0:1000] do
    let k := 2 + i % 3
    let (p, g') := randomPosition g k
    g := g'
    match Mode.ofContract p.contract with
    | .points =>
      let expected := bruteForcePoints p
      let (got, _) := runFresh (exactPoints p)
      check "solver exact" (got == expected) s!"{p.contract} k={k}: {got} vs {expected}"
      for t in [31, 61, 90] do
        let (b, _) := runFresh (atLeast p t)
        check "solver threshold" (b == decide (expected ≥ t)) s!"{p.contract} t={t}"
      -- several searches sharing one table must agree
      let ((a, b, c), _) := runFresh do
        let a ← atLeast p 61
        let b ← exactPoints p
        let c ← atLeast p 90
        pure (a, b, c)
      check "shared table"
        (a == decide (expected ≥ 61) && b == expected && c == decide (expected ≥ 90))
    | _ =>
      let expected := bruteForceTrick p
      let (got, _) := runFresh (takesTrick p)
      check "solver trick" (got == expected) s!"{p.contract} k={k}"

/-- Play a random deal with random agents and return the record. -/
def randomGame (seed : Nat) : IO DealRecord := do
  let (deal, _) := Deal.random (Rng.ofSeed seed)
  let agents : Vector Agent 3 := #v[
    ← AI.simpleAgent "a" .random (seed + 1),
    ← AI.simpleAgent "b" .random (seed + 2),
    ← AI.simpleAgent "c" .random (seed + 3)]
  playDeal agents deal

def testEngine : TestM Unit := do
  let mut played := 0
  for seed in [0:200] do
    let r ← randomGame seed
    let some res := r.result | continue
    played := played + 1
    let some c := r.contract | continue
    let cards := r.tricks.foldl (fun acc t => acc ∪ CardSet.ofArray t.cards) ∅
    let n := r.tricks.foldl (fun acc t => acc + t.cards.size) 0
    check "no card played twice" (cards.size == n)
    if c.kind != .null then
      check "all tricks played" (r.tricks.size == 10)
      check "cards conserved" ((cards ∪ r.skat).size == 32) s!"{cards.size} + {r.skat}"
      let teamPts := 120 - res.declarerPoints
      check "points conserved" (res.declarerPoints + teamPts == 120 && res.declarerPoints ≤ 120)
    check "tournament points" ((r.tournamentPoints.foldl (· + ·) 0) ==
      (if res.won then res.score + 50 else res.score - 50 + 80))
  check "some games were played" (played > 20) s!"{played}"

/-- Scripted bidder: says and holds values up to a limit. -/
def limitAgent (limit : Nat) : Agent :=
  { name := s!"limit {limit}"
    bid := fun _ v => pure (if v ≤ limit then some v else none)
    hold := fun _ v => pure (v ≤ limit)
    playHand := fun _ _ => pure true, discard := fun _ _ _ => pure ∅
    declare := fun _ _ _ => pure { kind := .grand }
    play := fun v => pure v.legalMoves.min }

def testAuction : TestM Unit := do
  let hands : Vector CardSet 3 := #v[∅, ∅, ∅]
  let (w, _) ← auction #v[limitAgent 20, limitAgent 30, limitAgent 0] hands none
  check "middlehand outbids forehand" (w == some (1, 22)) s!"{w}"
  let (w, _) ← auction #v[limitAgent 30, limitAgent 20, limitAgent 24] hands none
  check "forehand holds, rearhand passes later" (w == some (0, 24)) s!"{w}"
  let (w, _) ← auction #v[limitAgent 18, limitAgent 0, limitAgent 0] hands none
  check "forehand plays at 18" (w == some (0, 18)) s!"{w}"
  let (w, _) ← auction #v[limitAgent 0, limitAgent 0, limitAgent 0] hands none
  check "all pass" (w == none)
  -- jump bids: middlehand opens with 30, forehand only holds up to 27
  let jumper : Agent := { limitAgent 40 with bid := fun _ v => pure (some (max v 30)) }
  let (w, h) ← auction #v[limitAgent 27, jumper, limitAgent 0] hands none
  check "jump bid" (w == some (1, 30) && h[1] == 30) s!"{w}"
  let odd : Agent := { limitAgent 40 with bid := fun _ v => pure (some (max v 31)) }
  let (w, _) ← auction #v[limitAgent 0, odd, limitAgent 0] hands none
  check "invalid bid rounded up" (w == some (1, 33)) s!"{w}"

/-- A view for a seat after playing `k` random cards of a random suit game. -/
def randomView (g : Rng) (k : Nat) : PlayView × World × Rng := Id.run do
  let (deal, g) := Deal.random g
  let (kindIdx, g) := g.below 6
  let (seatIdx, g) := g.below 3
  let contract : Contract := { kind := GameKind.all[kindIdx]!, hand := kindIdx % 2 == 0 }
  let mut s := PlayState.init contract 0 deal.hands deal.skat
  let mut g := g
  for _ in [0:k] do
    if s.isOver then break
    let moves := s.legalMoves.toArray
    let (i, g') := g.below moves.size
    g := g'
    s := s.play moves[i]!
  let seat := seatOf seatIdx
  let v : PlayView :=
    { seat, hand := s.hands[seat], declarer := 0, contract, bid := 18, tricks := s.tricks
      trick := s.trick, skat := if seat == 0 && !contract.hand then some deal.skat else none
      openHand := none, auction := #v[18, 0, 0] }
  return (v, { hands := s.hands, skat := deal.skat }, g)

def testSampler : TestM Unit := do
  let mut g := Rng.ofSeed 11
  for i in [0:200] do
    let (v, truth, g') := randomView g (i % 28)
    g := g'
    let sampler := Sampler.ofView v
    check "true world is possible" sampler.consistent
    let shown := v.shownOut
    for _ in [0:5] do
      let (w, g') := sampler.sample g
      g := g'
      let all := w.hands[0] ∪ w.hands[1] ∪ w.hands[2] ∪ w.skat ∪ v.played
      let sizes := (w.hands[0].size + w.hands[1].size + w.hands[2].size + w.skat.size
        + v.played.size)
      check "world covers all cards once" (all.size == 32 && sizes == 32)
      check "own hand kept" (w.hands[v.seat] == v.hand)
      check "hand sizes" ((Array.range 3).all fun k =>
        w.hands[seatOf k].size == truth.hands[seatOf k].size)
      check "skat size" (w.skat.size == 2)
      check "voids respected" ((Array.range 3).all fun k =>
        (w.hands[seatOf k] ∩ shown[seatOf k]).isEmpty)
  -- uniformity: two hidden cards, one place forbidden for one of them
  let sampler := Sampler.create
    #[{ target := 1, capacity := 1, forbidden := cards! "HA" },
      { target := 3, capacity := 2, forbidden := ∅ }]
    { hands := #v[∅, ∅, ∅], skat := ∅ } (cards! "HA S7 D7")
  let mut counts := #[0, 0]
  for _ in [0:3000] do
    let (w, g') := sampler.sample g
    g := g'
    if w.hands[1] == cards! "S7" then counts := counts.modify 0 (· + 1)
    if w.hands[1] == cards! "D7" then counts := counts.modify 1 (· + 1)
  check "uniform sampling"
    (counts[0]! + counts[1]! == 3000 && counts[0]! > 1350 && counts[1]! > 1350)
    s!"{counts}"

/-- A record of the ISS archive (game 9 of 2007): Clubs Hand with 2, lost with 56 points. -/
def issRecord : String :=
  "(;GM[Skat]PC[Internet Skat Server]CO[]SE[53]ID[9]DT[2007-10-29/04:58:00/UTC]P0[jeff]" ++
  "P1[Montana]P2[vaun]R0[0.0]R1[0.0]R2[0.0]MV[w S7.ST.CA.DT.CQ.S8.C8.D9.HT.SQ.HQ.DK.H9.DJ.HK." ++
  "HJ.C9.DQ.HA.H8.SA.CJ.CK.DA.H7.C7.S9.CT.SK.D7.SJ.D8 1 18 0 p 2 20 1 p 2 CH 0 SQ 1 H9 2 SA " ++
  "2 SK 0 ST 1 HK 0 D9 1 DQ 2 DA 2 D7 0 DT 1 DK 0 HT 1 H8 2 H7 0 S8 1 HQ 2 S9 2 C7 0 CA 1 DJ " ++
  "1 C9 2 CT 0 C8 2 CK 0 CQ 1 HJ 1 HA 2 CJ 0 S7 ]R[d:2 loss v:-96 m:2 bidok p:56 t:5 s:0 z:0 " ++
  "p0:0 p1:0 p2:0 l:-1 to:-1 r:0] ;)"

def testIss : TestM Unit := do
  check "parse contracts" ((Iss.parseContract? "NOH").map (·.1) ==
    some { kind := .null, hand := true, ouvert := true })
  check "parse pickup" ((Iss.parseContract? "G.HT.H7").map (·.2.size) == some 2)
  let some g := Iss.parseGame? issRecord | check "parse record" false
  check "record players" (g.players == #["jeff", "Montana", "vaun"])
  check "record auction" (g.bid == 20 && g.declarer == some 2 && g.auction == #v[0, 18, 20])
  check "record contract" (g.contract == some { kind := .suit .clubs, hand := true })
  let some s := g.stateBefore g.plays.size | check "replay" false
  let (some d, some c) := (g.declarer, g.contract) | check "declarer" false
  let r := scoreGame c d g.bid (g.deal.hands[d] ∪ g.deal.skat) s.outcome
  check "replayed score matches ISS" (s.isOver && r.score == -96 && g.value == some (-96))
    s!"{repr r}"
  check "view before a card" ((g.viewBefore 3).map (·.seat) == some 2)
  let some v := g.viewBefore 0 | check "first view" false
  let w := AI.encodeView v
  check "encoded view" (w.size == AI.featureWords && w[0]! == (AI.canonical c.kind v.hand).bits)
  check "encoded auction" (w[14]! == (0 ||| (18 <<< 9) ||| (20 <<< 18)).toUInt32)

def testFeatures : TestM Unit := do
  let parse (s : String) := CardSet.ofList ((s.splitOn " ").filterMap Card.parse?)
  check "trump suit becomes clubs"
    (AI.canonical (.suit .hearts) (parse "H7 CJ SA DT") == parse "C7 HJ SA DT")
  check "clubs games unchanged" (AI.canonical (.suit .clubs) (parse "H7 CJ") == parse "H7 CJ")
  check "grand unchanged" (AI.canonical .grand (parse "H7 CJ") == parse "H7 CJ")

/-- Little-endian bytes of a matrix in the weights file format. -/
def matrixBytes (rows cols : Nat) (xs : Array Float) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for w in #[rows.toUInt32, cols.toUInt32] do
    for k in [0:4] do b := b.push (w >>> (8 * k).toUInt32).toUInt8
  for x in xs do
    for k in [0:8] do b := b.push (x.toBits >>> (8 * k).toUInt64).toUInt8
  return b

def testNetworks : TestM Unit := do
  -- 2 inputs → 2 hidden units (rectified) → 1 output
  let bytes := matrixBytes 2 2 #[1.0, -1.0, 2.0, 1.0] ++ matrixBytes 1 2 #[0.0, 0.5] ++
    matrixBytes 2 1 #[1.0, 2.0] ++ matrixBytes 1 1 #[-1.0]
  match AI.Network.parse bytes with
  | .error e => check "parse network" false e
  | .ok m =>
    check "network layers" (m.layers.size == 2)
    -- hidden: relu(3 * 1 + 1 * 2, 3 * -1 + 1 * 1 + 0.5) = (5, 0); output 5 - 1
    let y := m.forward (FloatArray.mk #[3.0, 1.0])
    check "network forward" (y.size == 1 && y[0]! == 4.0) s!"{y}"
  -- a value model with all logits zero predicts every outcome with probability 1/4
  let zero := matrixBytes 72 48 (Array.replicate (72 * 48) 0.0) ++
    matrixBytes 1 48 (Array.replicate 48 0.0)
  let .ok vm := AI.Network.parse zero | check "parse value model" false
  let hand := CardSet.ofList
    (["CJ", "SJ", "HJ", "CA", "CT", "CK", "CQ", "C9", "SA", "HA"].filterMap Card.parse?)
  let opts := AI.valueOptions vm { seat := 0, hand, history := #v[0, 0, 0] } false
  check "value options" (opts.size == 18)
  let clubs := opts.find? (·.contract == { kind := .suit .clubs })
  let near (x y : Float) : Bool := (x - y).abs < 1e-9
  check "value option weights" ((clubs.map fun o => near o.totalWeight 1.0) == some true)
  check "value option win rate" ((clubs.map fun o => near o.winRate 0.5) == some true)
  -- calibrated: lost schneider, lost, won, won schneider win 0, 0.5, 1, 1 of the time
  let rates := #[0.0, 0.5, 1.0, 1.0].flatMap (Array.replicate 12)
  let .ok cm := AI.Network.parse (zero ++ matrixBytes 4 12 rates ++
    matrixBytes 1 12 (Array.replicate 12 0.0)) | check "parse calibrated model" false
  let opts := AI.valueOptions cm { seat := 0, hand, history := #v[0, 0, 0] } false
  let clubs := opts.find? (·.contract == { kind := .suit .clubs })
  check "calibrated win rate" ((clubs.map fun o => near o.winRate 0.625) == some true)
  check "calibrated weights" ((clubs.map fun o => near o.totalWeight 1.0) == some true)


def trickEq (a b : Trick) : Bool := a.leader == b.leader && a.cards == b.cards

open Protocol in
def testProtocol : TestM Unit := do
  -- cards
  let names := Card.all.map cardName
  check "card names distinct" (names.toList.eraseDups.length == 32)
  check "card names round trip" (Card.all.all fun c => cardOf? (cardName c) == some c)
  check "card notation" (cardName (card! "CJ") == "CJ" && cardName (card! "HT") == "H10"
    && cardName (card! "D7") == "D7")
  check "strict card notation" ((cardOf? "c10").isNone && (cardOf? "HT").isNone && (cardOf? "C1").isNone)
  -- game types
  let games := allGames.map gameName
  check "29 game types" (games.size == 29 && games.toList.eraseDups.length == 29) s!"{games}"
  check "game types round trip" (allGames.all fun c => gameOf? (gameName c) == some c.normalize)
  check "game type names" (gameName { kind := .suit .clubs, hand := true, schneiderAnnounced := true }
      == "clubs-hand-schneider" && gameName { kind := .grand, hand := true, ouvert := true } == "grand-ouvert"
    && gameName { kind := .null, hand := true, ouvert := true } == "null-hand-ouvert"
    && gameName { kind := .suit .diamonds } == "diamonds"
    && gameName { kind := .grand, schneiderAnnounced := true } == "grand")
  check "game type parsing" ((gameOf? "grand-hand-schwarz").map (·.schneiderAnnounced) == some true
    && (gameOf? "Grand").isNone && (gameOf? "null-schneider").isNone)
  -- patterns
  let m (p g : String) : Bool := match patternOf? p, gameOf? g with
    | some p, some g => p.matches g
    | _, _ => false
  check "pattern suit" (m "suit" "clubs-hand" && m "suit" "hearts" && !m "suit" "grand")
  check "pattern plain" (m "null-plain" "null" && !m "null-plain" "null-hand" && m "null" "null-hand-ouvert")
  check "pattern variants" (m "suit-hand" "hearts-hand" && !m "suit-hand" "hearts"
    && m "grand-ouvert" "grand-ouvert" && m "spades" "spades-ouvert" && !m "spades" "clubs")
  check "invalid patterns" ((patternOf? "null-schneider").isNone && (patternOf? "foo").isNone
    && (patternOf? "grand-hand-ouvert").isNone)
  -- views, positions and events survive the JSON round trip
  let mut g := Rng.ofSeed 21
  for k in [0:30] do
    let (v, _, g') := randomView g k
    g := g'
    let j := Lean.Json.mkObj (playFields v)
    match playView? (Lean.Json.parse j.compress |>.toOption.getD .null) v.seat with
    | none => check "play view round trip" false j.compress
    | some w =>
      check "play view round trip" (w.hand == v.hand && w.declarer == v.declarer
        && w.contract == v.contract.normalize && w.bid == v.bid && w.skat == v.skat
        && w.tricks.size == v.tricks.size && (w.tricks.zip v.tricks).all (fun (a, b) => trickEq a b)
        && trickEq w.trick v.trick && w.auction == v.auction) j.compress
  for _ in [0:20] do
    let (p, g') := randomPosition g 3
    g := g'
    let r : SolveRequest := { position := p, skat := ∅ }
    match solveRequest? (Lean.Json.mkObj (solveFields r)) with
    | none => check "solve request round trip" false
    | some q =>
      let p' := q.position
      check "solve request round trip" (p'.hands.toArray == p.hands.toArray && p'.leader == p.leader
        && p'.table == p.table && p'.declarer == p.declarer && p'.declarerPoints == p.declarerPoints
        && p'.declarerTricks == p.declarerTricks && p'.defenderTricks == p.defenderTricks)
    let expected := match goalOf p.contract with
      | .points => bruteForcePoints p
      | _ => if bruteForceTrick p then 0 else 1
    check "solve value" (solveValue p == expected) s!"{solveValue p} vs {expected}"
  let events : List Event := [.bid 1 0 (some 18), .bid 2 1 none, .hold 1 0 true, .passedIn,
    .declared 0 { kind := .null, ouvert := true } (some (cards! "C7 C8")), .played 2 (card! "SA")]
  for e in events do
    let back := event? (Lean.Json.mkObj (eventFields e))
    check "event round trip" ((back.map fun b => (Lean.Json.mkObj (eventFields b)).compress)
      == some (Lean.Json.mkObj (eventFields e)).compress)

open Skat.League in
def testRegistry : TestM Unit := do
  let manifest := "# comment\nname = \"x\" # trailing\nauthor = \"A # B\"\nlanguage = \"Rust\"\n" ++
    "protocol = 1\ncapabilities = [\"play\",\n  \"bidding\"]\ngames = [\"suit\"]\nrun = \"./x\"\n"
  match Manifest.parse manifest with
  | .error e => check "manifest" false e
  | .ok m =>
    check "manifest" (m.name == "x" && m.author == "A # B" && m.capabilities == #["play", "bidding"]
      && m.build.isNone && m.code == #["."] && m.protocol == 1)
  check "manifest needs run" (Manifest.parse "name = \"x\"" |>.toOption |>.isNone)
  let sha := "0123456789abcdef0123456789abcdef01234567"
  let reg := s!"[[submission]]\nname = \"a\"\nrepo = \"https://github.com/o/r\"\nrev = \"{sha}\"\n\n" ++
    "[[submission]]\nname = \"b\"\npath = \"examples/b\"\n"
  match parseRegistry reg with
  | .error e => check "registry" false e
  | .ok es =>
    check "registry" (es.size == 2 && es[0]!.name == "a" && es[1]!.name == "b"
      && (es[0]!.source matches .repo _ _) && (es[1]!.source matches .path _))
  let bad (r : String) := (parseRegistry s!"[[submission]]\nname = \"a\"\n{r}").toOption.isNone
  check "registry needs a full sha" (bad "repo = \"https://github.com/o/r\"\nrev = \"0123abc\"")
  check "registry needs a GitHub repo" (bad s!"repo = \"https://example.com/o/r\"\nrev = \"{sha}\"")
  check "registry needs one source" (bad s!"path = \"x\"\nrepo = \"https://github.com/o/r\"\nrev = \"{sha}\"")

  -- names become file names
  for name in ["../x", "a/b", ".", "..", "", ".hidden", "-x", "a b"] do
    check s!"registry rejects the name {name.quote}"
      (parseRegistry s!"[[submission]]\nname = {name.quote}\npath = \"x\"\n").toOption.isNone
    check s!"manifest rejects the name {name.quote}"
      (Manifest.parse (manifest.replace "name = \"x\"" s!"name = {name.quote}")).toOption.isNone
  for name in ["a", "my-engine_2.0", "X1"] do
    check s!"accepts the name {name}" (validName name)

/-- Run a shell command, ignoring its output. -/
def sh (cmd : String) : IO Unit := do
  let _ ← IO.Process.output { cmd := "sh", args := #["-c", cmd] }

/-- Does `s` contain `t`? -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

open Skat.League in
/-- `assets` of `skat-submission.toml`: parsing and strict validation. -/
def testAssetManifest : TestM Unit := do
  let base := "name = \"x\"\nauthor = \"a\"\nlanguage = \"Rust\"\nprotocol = 1\ncapabilities = [\"play\"]\n" ++
    "games = [\"suit\"]\nrun = \"./x\"\n"
  let sha := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
  let url := "https://github.com/jane/my-engine/releases/download/v1.0+1/joint.bin"
  let one (path url sha : String) (extra : String := "") : String :=
    s!"\{ path = {path.quote}, url = {url.quote}, sha256 = {sha.quote}{extra} }"
  let parse (assets : String) (limits : AssetLimits := {}) :=
    Manifest.parse (base ++ s!"assets = {assets}\n") limits
  match parse s!"[\n  {one "weights/joint.bin" url sha ", size = 1234"},\n  {one "book.txt" "data/book.txt" sha} ,\n]" with
  | .error e => check "assets: parse" false e
  | .ok m =>
    check "assets: parse" (m.assets.size == 2 && m.assets[0]!.path == "weights/joint.bin" &&
      m.assets[0]!.url == url && m.assets[0]!.sha256 == sha && m.assets[0]!.size == some 1234 &&
      m.assets[1]!.size.isNone && m.assets[1]!.isLocalSource && !m.assets[0]!.isLocalSource)
  check "assets: none by default" ((Manifest.parse base).toOption.map (·.assets.size) == some 0)
  check "assets: empty array" ((parse "[]").toOption.map (·.assets.size) == some 0)
  check "assets: upper-case hash"
    ((parse s!"[{one "a" url sha.toUpper}]").toOption.map (·.assets[0]!.sha256) == some sha)
  let rejects (name assets : String) (limits : AssetLimits := {}) :=
    check s!"assets: rejects {name}" ((parse assets limits).toOption.isNone)
  for p in ["/etc/passwd", "../x", "a/../../x", "a//b", "./a", "a/./b", "a/", "", ".git/hooks/x",
      "a/.GIT/x", "a b", "a\\b", "~/x", "a:b", "é"] do
    rejects s!"the path {p.quote}" s!"[{one p url sha}]"
  for u in ["http://github.com/jane/e/releases/download/v1/x",
      "https://example.com/jane/e/releases/download/v1/x",
      "https://github.com.evil.com/jane/e/releases/download/v1/x",
      "https://github.com@evil.com/jane/e/releases/download/v1/x",
      "https://github.com/jane/e/archive/v1.tar.gz", "https://github.com/jane/e/releases/download/v1/x?y=1",
      "https://github.com/jane/e/releases/download/../x",
      "https://github.com/jane/e/releases/download/v1/../../x",
      "https://github.com/jane/e/releases/download/v1/", "https://objects.githubusercontent.com/x",
      "https://github.com/jane/e/releases/download/v1/x#y", "/etc/passwd", "../x", "file:///etc/passwd", ""] do
    rejects s!"the url {u.quote}" s!"[{one "a" u sha}]"
  rejects "a missing hash" s!"[\{ path = \"a\", url = {url.quote} }]"
  rejects "a missing url" s!"[\{ path = \"a\", sha256 = {sha.quote} }]"
  rejects "a missing path" s!"[\{ url = {url.quote}, sha256 = {sha.quote} }]"
  rejects "a short hash" s!"[{one "a" url (sha.drop 1).toString}]"
  rejects "a hash that is not hex" s!"[{one "a" url ((sha.drop 1).toString ++ "g")}]"
  rejects "an unknown key" s!"[{one "a" url sha ", mode = \"755\""}]"
  rejects "a string size" s!"[{one "a" url sha ", size = \"1\""}]"
  rejects "a negative size" s!"[{one "a" url sha ", size = -1"}]"
  rejects "a duplicate key" s!"[{one "a" url sha ", path = \"b\""}]"
  rejects "duplicate paths" s!"[{one "a" url sha}, {one "a" url sha}]"
  rejects "nested paths" s!"[{one "w" url sha}, {one "w/x" url sha}]"
  rejects "a list of strings" "[\"a\"]"
  rejects "a string" "\"a\""
  rejects "a file over the cap" s!"[{one "a" url sha ", size = 101"}]" { maxFileBytes := 100 }
  rejects "assets over the total cap" s!"[{one "a" url sha ", size = 60"}, {one "b" url sha ", size = 60"}]"
    { maxFileBytes := 100, maxTotalBytes := 100 }
  rejects "too many assets" s!"[{one "a" url sha}, {one "b" url sha}]" { maxCount := 1 }
  check "assets: caps are configurable"
    ((parse s!"[{one "a" url sha ", size = 300000000"}]"
      { maxFileBytes := 400000000, maxTotalBytes := 400000000 }).toOption.isSome)
  check "assets: default caps" ((parse s!"[{one "a" url sha ", size = 104857601"}]").toOption.isNone &&
    (parse s!"[{one "a" url sha ", size = 104857600"}]").toOption.isSome)
  -- the hosts of downloads and redirects
  for (u, ok) in [("https://github.com/o/r/releases/download/v1/x", true),
      ("https://release-assets.githubusercontent.com/github-production-release-asset/1/2?sp=r&sig=x", true),
      ("https://objects.githubusercontent.com/x", true), ("https://GitHub.com/x", true),
      ("http://release-assets.githubusercontent.com/x", false), ("https://evil.com/x", false),
      ("https://github.com.evil.com/x", false), ("https://github.com@evil.com/x", false),
      ("https://github.com:8443/x", false), ("https://evil.com/github.com", false),
      ("https://evil.com?github.com", false), ("ftp://github.com/x", false), ("", false)] do
    check s!"assets: download from {u.quote} allowed: {ok}" (allowedUrl u == ok)
  -- the harness's image checks the assets after the build
  let a : Asset := { path := "weights/joint.bin", url, sha256 := sha }
  match dockerfileFor "python" (some "make") "" #[a] with
  | .ok f =>
    let lines := (f.splitOn "\n").toArray
    let idx (p : String) := lines.findIdx? (·.startsWith p)
    check "assets: the image checks them after the build"
      (has f s!"'{sha}  weights/joint.bin'" && has f "sha256sum -c" &&
       ((idx "RUN [\"sh\", \"-c\", \"make\"]").getD 99) < ((idx "RUN [\"sh\", \"-c\", \"printf").getD 0)) f
  | .error e => check "assets: the image checks them after the build" false e
  check "assets: no check without assets" (!has ((dockerfileFor "python" none "").toOption.getD "") "sha256sum")

open Skat.League in
/-- Placing assets from local sources (no network): cache by hash, mismatches, existing paths, links. -/
def testAssetPlacement : TestM Unit := do
  let tmp ← IO.FS.createTempDir
  let q := tmp.toString.quote
  sh s!"cd {q} && mkdir -p repo/data sub cache && printf 'weights 1\\n' > repo/data/w.bin"
  let sha ← sha256File (tmp / "repo/data/w.bin")
  let cfg : AssetConfig := { cache := tmp / "cache" }
  let mk (assets : Array Asset) : Manifest :=
    { name := "x", author := "a", language := "Python", protocol := 1, capabilities := #["play"],
      games := #["suit"], build := none, run := "true", code := #["."], assets }
  let a : Asset := { path := "weights/w.bin", url := "data/w.bin", sha256 := sha, size := some 10 }
  let root := tmp / "repo"
  let err (m : Manifest) (d : System.FilePath) (local_ : Bool := true) (c : AssetConfig := cfg) :
      IO String := do
    match ← (placeAssets c root d local_ m).toBaseIO with
    | .ok _ => return ""
    | .error e => return toString e
  match ← (placeAssets cfg root (tmp / "sub") true (mk #[a])).toBaseIO with
  | .ok ps =>
    check "assets: placed" (ps.size == 1 && ps[0]!.bytes == 10 &&
      (← IO.FS.readFile (tmp / "sub/weights/w.bin")) == "weights 1\n")
    check "assets: cached by hash" (← (tmp / "cache" / sha).pathExists)
    let mode ← IO.Process.output { cmd := "stat", args := #["-c", "%a", (tmp / "sub/weights/w.bin").toString] }
    check "assets: placed read-only" (mode.stdout.trimAscii.toString == "444") mode.stdout
    let j := (assetsJson ps).compress
    check "assets: results" (has j "\"bytes\":10" && has j sha && has j "\"path\":\"weights/w.bin\"" &&
      has j "\"url\":\"data/w.bin\"") j
  | .error e => check "assets: placed" false (toString e)
  let e ← err (mk #[a]) (tmp / "sub")
  check "assets: an earlier run's file is kept" e.isEmpty e
  -- from the cache: the source is gone
  sh s!"rm -f {q}/repo/data/w.bin"
  let e ← err (mk #[a]) (tmp / "sub2")
  check "assets: from the cache" (e.isEmpty && (← (tmp / "sub2/weights/w.bin").pathExists)) e
  -- a corrupted cache entry is not used (and here the source is gone)
  sh s!"chmod u+w {q}/cache/{sha}; printf 'x' > {q}/cache/{sha}"
  let e ← err (mk #[a]) (tmp / "sub3")
  check "assets: a corrupted cache entry is not used" (has e "no such file") e
  sh s!"printf 'weights 2\\n' > {q}/repo/data/w.bin"
  let e ← err (mk #[a]) (tmp / "sub3")
  check "assets: a hash mismatch fails with a clear message"
    (has e "asset weights/w.bin" && has e "SHA-256" && has e s!"expected {sha}") e
  check "assets: nothing placed after a mismatch" !(← (tmp / "sub3/weights/w.bin").pathExists)
  check "assets: nothing cached after a mismatch"
    ((← (tmp / "cache").readDir).all fun f => f.fileName == sha)
  let sha2 ← sha256File (tmp / "repo/data/w.bin")
  let b : Asset := { a with sha256 := sha2, size := none }
  let e ← err (mk #[{ b with size := some 11 }]) (tmp / "sub3")
  check "assets: a size mismatch fails" (has e "expected size 11") e
  let e ← err (mk #[b]) (tmp / "sub3")
  check "assets: without size" e.isEmpty e
  let e ← err (mk #[{ b with path := "w3.bin" }]) (tmp / "sub5") (c := { cfg with limits.maxFileBytes := 5 })
  check "assets: over the file cap" (has e "limit") e
  let e ← err (mk #[{ b with path := "w3.bin" }, { b with path := "w4.bin" }]) (tmp / "sub5")
    (c := { cfg with limits.maxTotalBytes := 15 })
  check "assets: over the total cap" (has e "in total") e
  let e ← err (mk #[{ b with path := "w4.bin" }]) (tmp / "sub5") (local_ := false)
  check "assets: no local source for remote submissions" (has e "not a GitHub release download") e
  -- existing paths and links
  sh s!"mkdir -p {q}/sub4/out && printf 'mine' > {q}/sub4/w.bin && ln -s {q}/sub4/out {q}/sub4/link && \
    ln -s /nonexistent {q}/sub4/dangling"
  for p in ["w.bin", "link/w.bin", "dangling", "link"] do
    let e ← err (mk #[{ b with path := p }]) (tmp / "sub4")
    check s!"assets: refuses the existing or linked path {p}" (has e s!"asset {p}") e
  check "assets: nothing written through a link" (← (tmp / "sub4/out").readDir).isEmpty
  -- assets are not code
  sh s!"printf 'a\\nb\\n' > {q}/sub3/main.py"
  let size ← codeSize (tmp / "sub3") #["."] false #["weights/w.bin"]
  check "assets: not counted as code" (size.files == 1 && size.lines == 2) s!"{size.files} files"
  sh s!"chmod -R u+w {q}; rm -rf {q}"

/--
The elan step of the Lean image, run with a fake `uname` and `curl` (which
returns a tarball with a fake `elan-init`): it installs only a binary with the
pinned SHA-256, on a known architecture.
-/
def testElanSetup : TestM Unit := do
  let dir ← IO.FS.createTempDir
  let q := dir.toString.quote
  sh s!"cd {q} && mkdir bin pkg && printf '#!/bin/sh\\ntouch {q}/ran\\n' > pkg/elan-init && \
    chmod +x pkg/elan-init && tar -czf fake.tar.gz -C pkg elan-init && \
    printf '#!/bin/sh\\nwhile [ $# -gt 0 ]; do [ \"$1\" = -o ] && cp {q}/fake.tar.gz \"$2\"; shift; done\\n' > bin/curl && \
    chmod +x bin/curl && sha256sum fake.tar.gz | cut -d' ' -f1 > fake.sha"
  let fakeSha := (← IO.FS.readFile (dir / "fake.sha")).trimAscii.toString
  -- the last RUN of the setup, with its lines joined and its files in `dir`
  let step := ((Skat.League.leanSetup.splitOn "RUN ").getLast!).replace "\\\n" " " |>.replace "/tmp" dir.toString
  let run (arch script : String) : IO (UInt32 × Bool) := do
    sh s!"rm -f {q}/ran && printf '#!/bin/sh\\necho {arch}\\n' > {q}/bin/uname && chmod +x {q}/bin/uname"
    let path := s!"{(dir / "bin").toString}:/usr/bin:/bin"
    let out ← IO.Process.output { cmd := "sh", args := #["-c", script], env := #[("PATH", some path)] }
    return (out.exitCode, ← (dir / "ran").pathExists)
  let (code, ran) ← run "x86_64" step
  check "sandbox: an elan binary with another SHA-256 does not run" (code != 0 && !ran)
  let (code, ran) ← run "mips" step
  check "sandbox: no elan binary for an unknown architecture" (code != 0 && !ran)
  let pinned := (Skat.League.elanSha256.lookup "x86_64").getD ""
  let (_, ran) ← run "x86_64" (step.replace pinned fakeSha)
  check "sandbox: the elan binary with the pinned SHA-256 runs" ran
  sh s!"rm -rf {q}"

open Skat.League in
def testCodeSize : TestM Unit := do
  let dir ← IO.FS.createTempDir
  let q := dir.toString.quote
  sh s!"cd {q} && mkdir src && printf 'a\\nb\\n\\nc\\n' > src/main.x && ln -s . src/loop && \
    ln -s /dev/zero src/zero && ln -s /etc/passwd passwd && mkfifo src/fifo && ln -s / root && \
    head -c 2000000 /dev/zero | tr '\\0' 'a' > src/big"
  let start ← IO.monoMsNow
  let size ← (some <$> codeSize dir #["."] false).toBaseIO
  let ms := (← IO.monoMsNow) - start
  match size with
  | .ok (some s) =>
    check "code size skips links, devices, pipes and big files" (s.files == 1 && s.lines == 3)
      s!"{s.files} files, {s.lines} lines"
  | _ => check "code size skips links, devices, pipes and big files" false "error"
  check "code size is quick" (ms < 5000) s!"{ms} ms"
  for c in ["root/etc", "/etc", "../x", "passwd"] do
    let r ← (codeSize dir #[c] false).toBaseIO
    check s!"code path {c} must stay inside a remote submission" (r matches .error _)
  sh s!"rm -rf {q}"

/-- A submission written in `sh`, in a temporary directory. -/
def shSubmission (body : String) : IO Skat.League.Command := do
  let dir ← IO.FS.createTempDir
  IO.FS.writeFile (dir / "main.sh") (
    "hello() { printf '{\"id\":%s,\"protocol\":1,\"name\":\"t\",\"capabilities\":[\"play\"],\"games\":[\"suit\"]}\\n' \"$1\"; }\n" ++
    "idof() { printf '%s' \"$1\" | sed -n 's/.*\"id\":\\([0-9]*\\).*/\\1/p'; }\n" ++ body)
  return { run := "sh main.sh", dir }

/-- Is the process with this id gone (or a zombie)? -/
def processGone (pid : String) : IO Bool := do
  try
    let s ← IO.FS.readFile s!"/proc/{pid}/status"
    return (s.splitOn "\n").any fun l => l.startsWith "State:" && (l.splitOn "Z").length > 1
  catch _ => return true

/-- Wait until the process with this id is gone, for at most `ms` milliseconds. -/
partial def waitGone (pid : String) (ms : Nat := 10000) : IO Bool := do
  let deadline := (← IO.monoMsNow) + ms
  let rec loop : IO Bool := do
    if ← processGone pid then return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 50
    loop
  loop

/-- The ids in `main.pid` and `sleep.pid` of a test submission, once both are written. -/
partial def waitPids (dir : System.FilePath) (ms : Nat := 5000) : IO (List String) := do
  let deadline := (← IO.monoMsNow) + ms
  let rec loop : IO (List String) := do
    let read (f : String) : IO String := do
      try return (← IO.FS.readFile (dir / f)).trimAscii.toString catch _ => return ""
    let pids ← ["main.pid", "sleep.pid"].mapM read
    if pids.all (!·.isEmpty) || (← IO.monoMsNow) ≥ deadline then return pids
    IO.sleep 50
    loop
  loop

open Skat.League in
def testClient : TestM Unit := do
  let limits : Limits := { helloMs := 3000, requestMs := 300, graceMs := 100, maxLineBytes := 1000 }
  -- a stray line before the first answer: the harness restarts the process to resynchronise
  let stray ← shSubmission "while IFS= read -r line; do
  case \"$line\" in *bye*) exit 0;; esac
  id=$(idof \"$line\"); [ -z \"$id\" ] && continue
  case \"$line\" in *'\"hello\"'*) hello \"$id\"; continue;; esac
  [ -e strayed ] || { touch strayed; echo 'stray line'; }
  printf '{\"id\":%s,\"ok\":true}\\n' \"$id\"
done"
  let (c, hello) ← Client.start "stray" stray limits (← Stats.new)
  check "client: handshake" (hello matches .ok _)
  let r1 ← c.request "x" []
  let r2 ← c.request "x" []
  check "client: a stray line is a failure" (r1 matches .error _)
  check "client: the next request is answered after a restart" (r2 matches .ok _) (match r2 with | .error e => e | .ok j => j.compress)
  check "client: exits after bye" (← c.close)
  -- an answer line over the limit
  let long ← shSubmission "while IFS= read -r line; do
  case \"$line\" in *bye*) exit 0;; esac
  id=$(idof \"$line\"); [ -z \"$id\" ] && continue
  case \"$line\" in *'\"hello\"'*) hello \"$id\"; continue;; esac
  head -c 5000 /dev/zero | tr '\\0' 'a'; echo
done"
  let (c, _) ← Client.start "long" long limits (← Stats.new)
  let r ← c.request "x" []
  check "client: a long line is a failure" (match r with | .error e => (e.splitOn "longer").length > 1 | _ => false)
  let _ ← c.close
  -- ignores SIGTERM, never answers, and leaves a descendant in a session of its own that keeps
  -- stdout open
  let hang ← shSubmission "trap '' TERM
while IFS= read -r line; do
  id=$(idof \"$line\"); [ -z \"$id\" ] && continue
  case \"$line\" in *'\"hello\"'*) hello \"$id\"; continue;; esac
  setsid sh -c 'echo $$ > escaped.pid; trap \"\" TERM; while :; do sleep 1; done' &
  while :; do sleep 1; done
done"
  let (c, _) ← Client.start "hang" hang limits (← Stats.new)
  let start ← IO.monoMsNow
  let r ← c.request "x" []
  let ms := (← IO.monoMsNow) - start
  check "client: a hanging submission times out" (match r with | .error e => e.startsWith "no answer" | _ => false)
  check "client: the timeout is kept" (ms < 2000) s!"{ms} ms"
  let pid := ((← IO.FS.readFile (hang.dir / "escaped.pid")).trimAscii.toString)
  check "client: escaped descendants are killed" (← waitGone pid) pid
  let start ← IO.monoMsNow
  let _ ← c.close
  check "client: close returns" ((← IO.monoMsNow) - start < 5000)
  -- does not read its input: writes block
  let deaf ← shSubmission "IFS= read -r line; hello \"$(idof \"$line\")\"
while :; do sleep 1; done"
  let (c, _) ← Client.start "deaf" deaf limits (← Stats.new)
  let start ← IO.monoMsNow
  c.notify (Lean.Json.mkObj [("type", "x"), ("pad", Lean.Json.str (String.ofList (List.replicate 1000000 'a')))])
  let r ← c.request "x" []
  let ms := (← IO.monoMsNow) - start
  check "client: blocked writes time out" ((r matches .error _) && ms < 3000) s!"{ms} ms"
  let _ ← c.close
  -- abort while the process is being closed: it ignores bye, EOF and SIGTERM, so `close` waits
  let linger ← shSubmission "trap '' TERM
IFS= read -r line; hello \"$(idof \"$line\")\"
sleep 1000 & echo $! > sleep.pid
echo $$ > main.pid
wait"
  let (c, _) ← Client.start "linger" linger limits (← Stats.new)
  let closing ← IO.asTask (prio := .dedicated) c.close
  let pids ← waitPids linger.dir
  IO.sleep 300
  let start ← IO.monoMsNow
  c.abort
  let gone := pids.all (!·.isEmpty) && (← pids.allM (waitGone · 1000))
  check "client: abort kills a process that is being closed" (gone && (← IO.monoMsNow) - start < 1500) s!"{pids}"
  let _ ← IO.wait closing
  -- abort while the process is starting: it never answers the handshake
  let slow ← shSubmission "trap '' TERM
sleep 1000 & echo $! > sleep.pid
echo $$ > main.pid
wait"
  let c ← Client.new "slow" slow limits (← Stats.new)
  let starting ← IO.asTask (prio := .dedicated) c.connect
  let pids ← waitPids slow.dir
  let start ← IO.monoMsNow
  c.abort
  let gone := pids.all (!·.isEmpty) && (← pids.allM (waitGone · 1000))
  check "client: abort kills a process in its handshake" (gone && (← IO.monoMsNow) - start < 1500) s!"{pids}"
  check "client: the handshake fails" ((← IO.wait starting) matches .ok (.error _))
  check "client: an aborted client starts no process" ((← c.connect) matches .error _)
  for cmd in [stray, long, hang, deaf, linger, slow] do sh s!"rm -rf {cmd.dir.toString.quote}"

open Skat.League in
def testSandbox : TestM Unit := do
  let ct : Container := { config := {}, image := "skat-league/x-1", workdir := some "/submission/a" }
  let args := runArgs ct "skat-league-n" "/tmp/n.cid" "m" "python3 main.py"
  let pair (a b : String) : Bool := Id.run do
    for i in [0:args.size - 1] do
      if args[i]! == a && args[i + 1]! == b then return true
    return false
  for (a, b) in [("--network", "none"), ("--cap-drop", "ALL"), ("--security-opt", "no-new-privileges"),
      ("--user", "65534:65534"), ("--memory", "2048m"), ("--memory-swap", "2048m"),
      ("--pids-limit", "256"), ("--cpus", "1"), ("--tmpfs", "/tmp:rw,nosuid,nodev,size=256m"),
      ("--entrypoint", "sh"), ("--workdir", "/submission/a"), ("--cidfile", "/tmp/n.cid"),
      ("--pull", "never")] do
    check s!"sandbox: docker run {a} {b}" (pair a b) (" ".intercalate args.toList)
  check "sandbox: read-only root" (args.contains "--read-only")
  check "sandbox: no privileged flags"
    (!args.any fun a => a == "--privileged" || has a "seccomp" || has a "unconfined" || a == "--network=host")
  check "sandbox: image, then the run command" (args.toList.drop (args.size - 3) == ["skat-league/x-1", "-c", "python3 main.py"])
  let m : Manifest := { name := "My.Engine", author := "a", language := "Python 3", protocol := 1
                        capabilities := #["play"], games := #["suit"], build := some "make \"x\" && echo 'y'"
                        run := "sh main.sh", code := #["."] }
  for (lang, img) in [("Python 3", some "python"), ("python3", some "python"), ("Lean 4", some "lean"),
      ("C++", some "cpp"), ("C", some "c"), ("Go", some "go"), ("Rust", some "rust"),
      ("Haskell", some "haskell"), ("Java", some "java"), ("Brainfuck", none), ("Coq", none)] do
    check s!"sandbox: base image of {lang}" ((baseImageOf { m with language := lang }).toOption == img)
  check "sandbox: image must be on the allow-list"
    ((baseImageOf { m with image := some "ubuntu:latest" }).toOption.isNone)
  check "sandbox: image tags are lower case" (imageTag "My.Engine" == (imageTag "My.Engine").toLower
    && (imageTag "My.Engine").startsWith "skat-league/my-engine-")
  check "sandbox: image tags have only a-z, 0-9 and -"
    (((imageTag "A_b.C-9").drop "skat-league/".length).all fun c => c.isLower || c.isDigit || c == '-')
  check "sandbox: image tags keep different names apart" (imageTag "a.b" != imageTag "a_b")
  check "sandbox: base images are pinned by digest"
    (baseImages.all fun (_, i, _) => has i ":" && has i "@sha256:" && (i.splitOn "@sha256:")[1]!.length == 64)
  check "sandbox: the frontend is pinned by digest"
    (dockerfileFrontend.startsWith "docker/dockerfile:1@sha256:" && (dockerfileFrontend.splitOn "@sha256:")[1]!.length == 64)
  check "sandbox: the elan binary is pinned and checked"
    (has leanSetup s!"/releases/download/{elanVersion}/elan-$arch-unknown-linux-gnu.tar.gz"
      && has leanSetup "| sha256sum -c -" && !has leanSetup "latest" && !has leanSetup "elan-init.sh"
      && elanSha256.all fun (a, h) => h.length == 64 && has leanSetup s!"{a}) sha={h} ;;")
  for (f, d) in [("# syntax=docker/dockerfile:1\nFROM x\n", true), ("#SYNTAX = foo/bar\nFROM x\n", true),
      ("  # syntax=x\n", true), ("FROM x\n# escape=`\nRUN true\n", false), ("FROM x\nRUN echo syntax=1\n", false),
      ("\uFEFF# syntax=x\nFROM x\n", true), ("\uFEFF\uFEFF  #syntax=x\n", true),
      ("#!/usr/bin/env docker\n# syntax=x\nFROM x\n", true), ("// syntax=x\nFROM x\n", true),
      ("\uFEFF//SYNTAX = x\r\nFROM x\r\n", true), ("{\"syntax\": \"x\"}\n", true),
      ("\uFEFF \n{\"Syntax\": \"x\"}", true), ("FROM x\n// a comment\nRUN true\n", false),
      ("FROM x\n# syntaxes are fine\n", false), ("FROM x\nRUN echo '{\"syntax\": 1}'\n", false),
      -- a `#!` line before the JSON form, and white space that only Unicode knows
      ("#!/x\n{\"syntax\":\"evil/frontend\"}", true), ("\uFEFF#!/x\n{\"syntax\":\"evil/frontend\"}", true),
      ("#!/x\r\n \u00A0{\"syntax\":\"x\"}", true), ("#\x0Csyntax=evil/fe\nFROM x", true),
      ("\x0B//\u2003syntax=evil/fe\nFROM x", true), ("# syntax\x0C=evil/fe\nFROM x", true),
      ("\u3000#\u0085syntax\u00A0=x\nFROM x", true), ("\u0085\n\u2028{\"syntax\":\"x\"}", true),
      ("# check=error=true\n#\u200Bsyntax=x\nFROM x", true), ("# a comment about SyNtAx\nFROM x", true),
      ("#!/usr/bin/env docker\nFROM x\n", false), ("\uFEFF# escape=`\n\nFROM x\n", false)] do
    check s!"sandbox: syntax directive in {f.quote}" (hasSyntaxDirective f == d)
  testElanSetup
  match dockerfileFor "python" m.build "sub" with
  | .ok f => check "sandbox: Dockerfile" (has f "FROM python:3.12-slim@sha256:" && has f "WORKDIR /submission/sub"
      && has f "RUN [\"sh\", \"-c\", \"make \\\"x\\\" && echo 'y'\"]") f
  | .error e => check "sandbox: Dockerfile" false e
  let r ← (buildContainer {} { m with context := "../.." } "." false (build := false)).toBaseIO
  check "sandbox: the context of a remote submission stays inside" (r matches .error _)
  let r ← (buildContainer {} { m with dockerfile := some "/etc/Dockerfile" } "." false (build := false)).toBaseIO
  check "sandbox: the Dockerfile of a remote submission stays inside" (r matches .error _)
  -- the container path of the client, with tests/mock-docker/docker in place of Docker
  let state ← IO.FS.createTempDir
  let mock ← IO.FS.realPath "tests/mock-docker/docker"
  let wrapper (name env : String) : IO String := do
    let f := state / name
    IO.FS.writeFile f s!"#!/bin/sh\nMOCK_DOCKER_STATE={state.toString.quote} {env} exec {mock.toString.quote} \"$@\"\n"
    sh s!"chmod +x {f.toString.quote}"
    return f.toString
  let cfg : SandboxConfig := { runtime := ← wrapper "docker" "" }
  let echo ← shSubmission "while IFS= read -r line; do
  case \"$line\" in *bye*) exit 0;; esac
  id=$(idof \"$line\"); [ -z \"$id\" ] && continue
  case \"$line\" in *'\"hello\"'*) hello \"$id\"; continue;; *crash*) exit 1;; esac
  case \"$line\" in *hang*) while :; do sleep 1; done;; esac
  printf '{\"id\":%s,\"ok\":true}\\n' \"$id\"
done"
  let ct ← buildContainer cfg m echo.dir false
  let calls : IO String := IO.FS.readFile (state / "calls")
  check "sandbox: builds the image with the pinned frontend"
    (has (← calls) s!"build -t {imageTag m.name} --build-arg BUILDKIT_SYNTAX={dockerfileFrontend} -f -")
  check "sandbox: the image id is recorded" (ct.imageId.startsWith "sha256:" && ct.base.isSome)
  -- an image with a VOLUME is refused
  IO.FS.writeFile (echo.dir / "Dockerfile") "FROM scratch\nVOLUME /data\n"
  let r ← (buildContainer cfg { m with dockerfile := some "Dockerfile" } echo.dir false (name := "vol")).toBaseIO
  check "sandbox: an image with a VOLUME is refused"
    (match r with | .error e => has (toString e) "VOLUME" | _ => false)
  IO.FS.writeFile (echo.dir / "Dockerfile") "FROM scratch\n"
  let r ← (buildContainer cfg { m with dockerfile := some "Dockerfile" } echo.dir false (name := "novol")).toBaseIO
  check "sandbox: an image without a VOLUME is accepted" (r matches .ok _)
  IO.FS.writeFile (echo.dir / "Dockerfile") "# syntax=evil/frontend\nFROM scratch\n"
  let r ← (buildContainer cfg { m with dockerfile := some "Dockerfile" } echo.dir false (name := "syn")).toBaseIO
  check "sandbox: a Dockerfile with its own frontend is refused" (r matches .error _)
  IO.FS.removeFile (echo.dir / "Dockerfile")
  let limits : Limits := { helloMs := 3000, requestMs := 300, graceMs := 100, stderr := false }
  let cmd : Command := { echo with container := some ct }
  let (c, hello) ← Client.start "c" cmd limits (← Stats.new)
  check "sandbox: handshake through docker run" (hello matches .ok _)
  check "sandbox: answers" ((← c.request "x" []) matches .ok _)
  check "sandbox: runs with the limits" (has (← calls) "--network none")
  let r ← c.request "hang" []
  check "sandbox: a hanging container times out" (match r with | .error e => e.startsWith "no answer" | _ => false)
  check "sandbox: the container is stopped with docker kill" (has (← calls) "kill --signal KILL skat-league-")
  check "sandbox: the container is removed with its volumes" (has (← calls) "rm -f -v skat-league-")
  check "sandbox: restarted after the timeout" ((← c.request "x" []) matches .ok _)
  check "sandbox: exits after bye" (← c.close)
  let left ← System.FilePath.readDir (state / "containers")
  check "sandbox: no container left" left.isEmpty s!"{left.size}"
  -- out of memory: the mock reports every container as OOM-killed
  let oomCfg : SandboxConfig := { cfg with runtime := ← wrapper "docker-oom" "MOCK_DOCKER_OOM=1" }
  let stats ← Stats.new
  let (c, _) ← Client.start "c" { cmd with container := some { ct with config := oomCfg } } limits stats
  let r ← c.request "crash" []
  check "sandbox: an out-of-memory kill is reported"
    (match r with | .error e => has e "out of memory" | _ => false) (match r with | .error e => e | _ => "")
  check "sandbox: out-of-memory kills are counted" ((← stats.oomKills.get) == 1)
  let _ ← c.close
  -- the build time limit
  let slow : SandboxConfig := { cfg with runtime := ← wrapper "docker-slow" "MOCK_DOCKER_BUILD_SLEEP=5"
                                         buildTimeoutS := 1 }
  let start ← IO.monoMsNow
  let r ← (buildContainer slow m echo.dir false).toBaseIO
  let ms := (← IO.monoMsNow) - start
  check "sandbox: the build time limit" ((r matches .error _) && ms < 3000) s!"{ms} ms"
  -- the manifest of a registry entry carries the entry's name
  check "registry name: same name" (checkRegistryName (some "My.Engine") m matches .ok _)
  check "registry name: another name is refused" (checkRegistryName (some "other") m matches .error _)
  check "registry name: no check for --path" (checkRegistryName none m matches .ok _)
  sh s!"rm -rf {state.toString.quote} {echo.dir.toString.quote}"

/-- Every number of `bits`, `test` and `rules` in `j` a string with markup. -/
partial def forgeJson : Lean.Json → Lean.Json
  | .obj kvs => Lean.Json.mkObj (kvs.toList.map fun (k, v) => (k, match k, v with
      | "bits", .num _ => .str "<script>alert(4)</script>"
      | "test", .num _ => .str "<b>x</b>"
      | "rules", .num _ => .str "<i>8</i>"
      | _, v => forgeJson v))
  | .arr xs => .arr (xs.map forgeJson)
  | j => j

open Skat.League Site in
def testSite : TestM Unit := do
  let dir : System.FilePath := "tests/site/runs"
  let mut runs : Array Run := #[]
  for e in ← dir.readDir do
    match Lean.Json.parse (← IO.FS.readFile e.path) with
    | .ok j => runs := runs.push { file := e.fileName, json := j }
    | .error err => check s!"site fixture {e.fileName}" false err
  runs := runs.push { file := "../evil.json", json := runs[0]!.json }
  let files := generate "https://github.com/chrisflav/skat" runs "<p>METHODS</p>"
  let file (p : String) : String := ((files.find? (·.1 == p)).map (·.2)).getD ""
  let index := file "index.html"
  let all := String.join (files.toList.map (·.2))
  check "site: pages" (["index.html", "runs.html", "methods.html", "style.css", "sort.js",
    "data/runs.json", "submissions/house.html", "submissions/evil.html",
    "submissions/random-python.html"].all fun p => files.any (·.1 == p))
  check "site: only safe file names" (files.all fun (p, _) => !has p ".." && !p.startsWith "/")
  check "site: runs in date order, invalid names skipped"
    (file "data/runs.json" == "[\"2026-12-01-3b4553b.json\",\"2026-12-19-ea95d0b.json\"]\n")
  check "site: methods" (has (file "methods.html") "<p>METHODS</p>")
  check "site: leagues" (["id=\"open\"", "id=\"play\"", "id=\"bidding\"", "id=\"full\""].all (has index))
  check "site: the latest run" (has index "2026-12-19T21:15:09Z" && !has index "2026-12-01T10:00:00Z")
  check "site: strength with standard error" (has index "-22.11</span> ± 0")
  let play := ((index.splitOn "id=\"play\"")[1]?).getD ""
  check "site: the strongest first"
    (((play.splitOn "house.html").headD "").length < ((play.splitOn "random-python.html").headD "").length)
  check "site: escapes untrusted strings" (!has all "<script>alert" && !has all "<img src=x"
    && has index "&lt;script&gt;alert(1)&lt;/script&gt;" && has index "&quot;&gt;&lt;img src=x")
  check "site: no javascript links" (!has all "javascript:")
  check "site: links remote submissions at their commit"
    (has index "https://github.com/jane/evil-engine/tree/0123456789abcdef0123456789abcdef01234567")
  check "site: links in-repo submissions at the run's commit"
    (has index "https://github.com/chrisflav/skat/tree/ea95d0b1a01c1b4c013611e239ba571bf9f16a44/examples/house")
  check "site: a failed submission" (has index "did not run: build:")
  let house := file "submissions/house.html"
  check "site: history of a submission" (has house "2026-12-01T10:00:00Z" && has house "2026-12-19T21:15:09Z"
    && has house "-1.5</span> ± 2.25")
  check "site: capabilities on the submission page" (has house "bidding, play" && has house "suit, grand, null")
  check "site: peak memory" (has index ">176<")
  check "site: code size" (has house "lines")
  check "site: model size" (has index ">12.3 MB<" && has index "data-v=\"12345678")
  check "site: assets on the submission page" (has house "12.3 MB (12345678 bytes) in 2 assets" &&
    has house "weights/joint.bin" && has house "abababababababababababababababababababababababababababababababab" &&
    has house "href=\"https://github.com/chrisflav/skat/releases/download/weights-v1/joint.bin\"")
  check "site: asset paths and URLs are escaped" (has house "weights/&lt;b&gt;x.bin" &&
    !has house "href=\"https://evil.example" && has house "<code>https://evil.example/&lt;i&gt;x.bin</code>")
  check "site: no assets" (has (file "submissions/random-python.html") "<dd>no assets</dd>")
  check "site: size text" (sizeText 999 == "999 B" && sizeText 1500 == "1.5 kB" &&
    sizeText 12345678 == "12.3 MB" && sizeText 200000000 == "200 MB" && sizeText 1000000 == "1 MB")
  check "site: league pages without tournaments" (has (file "leagues/play.html") "No tournament yet")
  -- tournaments: ratings, by game type, head to head, history
  let tdir : System.FilePath := "tests/site/tournaments"
  let mut truns := runs.pop
  for e in ← tdir.readDir do
    match Lean.Json.parse (← IO.FS.readFile e.path) with
    | .ok j => truns := truns.push { file := e.fileName, json := j }
    | .error err => check s!"site fixture {e.fileName}" false err
  -- an untrusted name in the ratings and pairs of the tournaments (readDir has no fixed order)
  let evil := "<script>alert(2)</script>"
  let rename (j : Lean.Json) : Lean.Json :=
    Lean.Json.parse ((j.compress.replace "\"random-python\"" s!"\"{evil}\"")) |>.toOption |>.getD j
  truns := truns.map fun r => { r with json := rename r.json }
  let tfiles := generate "https://github.com/chrisflav/skat" truns "<p>METHODS</p>"
  let tfile (p : String) : String := ((tfiles.find? (·.1 == p)).map (·.2)).getD ""
  let tindex := tfile "index.html"
  let tplay := tfile "leagues/play.html"
  check "site: ratings on the overview" (has tindex "95% interval" && has tindex "leagues/play.html"
    && has tindex "id=\"play-house\"")
  check "site: league page" (has tplay "Ratings by game type" && has tplay "Head to head"
    && has tplay "id=\"history\"" && has tplay "<polyline" && has tplay "Against the house agent")
  check "site: tournaments without rule sets: engines on the complexity page"
    (has (tfile "complexity.html") "~" && has (tfile "complexity.html") "<svg")
  -- a tournament with rule sets: the complexity chart with the frontier of the rule sets
  let rdir : System.FilePath := "tests/site/rules"
  let mut rruns : Array Run := #[]
  for e in ← rdir.readDir do
    match Lean.Json.parse (← IO.FS.readFile e.path) with
    | .ok j =>
      let json := (Lean.Json.parse (j.compress.replace "\"rules-minimal\"" s!"\"{evil}\"")).toOption.getD j
      rruns := rruns.push { file := e.fileName, json }
    | .error err => check s!"site fixture {e.fileName}" false err
  let rfiles := generate "https://github.com/chrisflav/skat" rruns "<p>METHODS</p>"
  let rfile (p : String) : String := ((rfiles.find? (·.1 == p)).map (·.2)).getD ""
  let cx := rfile "complexity.html"
  check "site: complexity page" (has cx "class=\"frontier\"" && has cx "club-player" && has cx "~7264"
    && has cx "Frontier (rule sets)" && has cx "id=\"bidding\"" && has cx "id=\"full\"")
  check "site: the bits of each league" (has (rfile "leagues/play.html") "rules-classic: 315 bits"
    && has (rfile "leagues/bidding.html") "rules-classic: 473 bits" && has (rfile "leagues/full.html") "rules-classic: 790 bits")
  check "site: a chart of the difference to the best engine" (has cx "Δ vs the best engine" && has cx "Description length against Δ vs best engine")
  check "site: no frontier across kinds" (!has cx "Frontier (all)")
  check "site: rule sets as circles, engines as squares" (has cx "<circle class=\"rules\"" && has cx "<rect class=\"engine\"")
  check "site: complexity escapes names" (!has cx "<script>alert" && has cx "&lt;script&gt;alert(2)")
  check "site: complexity on the league page" (has (rfile "leagues/play.html") "id=\"complexity\"")
  -- the behavioural complexity of the same participants (`skat-league distill`), merged in
  match Lean.Json.parse (← IO.FS.readFile "tests/site/distill/distill.json") with
  | .error err => check "site: distill fixture" false err
  | .ok distill =>
    let some r0 := rruns.find? (fun r => Site.get r.json ["tournament"] != .null) | check "site: a tournament fixture" false
    let subs := Site.arr (Site.get r0.json ["submissions"])
    -- the tournament fixture with the behavioural complexity of `distill` merged in
    let withDistill (distill : Lean.Json) : Lean.Json :=
      let leagues := match Site.get r0.json ["tournament", "leagues"] with
        | .obj kvs => kvs.toList.map fun (l, lg) => (l, lg.setObjVal! "complexity" (Complexity.json l lg subs distill))
        | _ => []
      (r0.json.setObjVal! "tournament" ((Site.get r0.json ["tournament"]).setObjVal! "leagues" (Lean.Json.mkObj leagues)))
        |>.setObjVal! "distill" distill
    let json := withDistill distill
    let b := Complexity.behaviouralOf distill "rules-minimal" "play"
    check "site: behavioural bits of a rule set" (Site.get b ["bits"] == Lean.toJson (7 : Nat) && Site.get b ["reached"] == .bool true
      && Site.get b ["level"] == .str "90") b.compress
    check "site: the band counts the kinds of decision of all sections" (Site.get b ["agreement_ci_kinds"] == Lean.toJson (1 : Nat))
      (Site.get b ["agreement_ci_kinds"]).compress
    let bb := Complexity.behaviouralOf distill "rules-minimal" "bidding"
    check "site: the band counts every kind of every section" (Site.get bb ["agreement_ci_kinds"] == Lean.toJson (4 : Nat))
      (Site.get bb ["agreement_ci_kinds"]).compress
    check "site: no behavioural bits of an engine not distilled" (Complexity.behaviouralOf distill "nobody" "play" == .null)
    let dfiles := generate "https://github.com/chrisflav/skat" #[{ file := r0.file, json }] "<p>METHODS</p>"
    let dfile (p : String) : String := ((dfiles.find? (·.1 == p)).map (·.2)).getD ""
    let dcx := dfile "complexity.html"
    check "site: behavioural points as diamonds" (has dcx "<path class=\"behavioural" && has dcx "engine, behavioural")
    check "site: an engine that does not reach the level is hollow" (has dcx "class=\"behavioural open\"")
    check "site: behavioural bits in the table" (has dcx "Behavioural bits (90%)" && has dcx "Distilled Δ/game")
    check "site: agreement against size" (has dcx "Agreement against size" && has dcx "≤ 8 rules" && has dcx "No rules")
    check "site: rule sets keep their exact marks only" (!has dcx "rules-minimal: 7 bits behavioural")
    check "site: agreement against size on the league page" (has (dfile "leagues/bidding.html") "Agreement against size")
    let sub := dfile "submissions/rules-classic.html"
    check "site: the distilled rule sets on the submission page" (has sub "id=\"distilled\"" && has sub "<pre class=\"rules\">"
      && has sub "; author: distilled from rules-classic")
    -- the published results keep only what the site renders: the same pages, a smaller file
    let slim := Complexity.publishedDistill distill
    let sfiles := generate "https://github.com/chrisflav/skat" #[{ file := r0.file, json := withDistill slim }] "<p>METHODS</p>"
    check "site: the published distill results render the same" (sfiles.map (·.1) == dfiles.map (·.1) &&
      (sfiles.zip dfiles).all fun ((p, a), (_, b)) => p.startsWith "data/" || a == b)
    check "site: the published distill results are smaller" (slim.compress.length < distill.compress.length)
      s!"{slim.compress.length} of {distill.compress.length}"
    -- every value of the distill results is escaped, strings where numbers belong too
    match (Except.ok (forgeJson distill) : Except String Lean.Json) with
    | .error err => check "site: a forged distill fixture" false err
    | .ok forged =>
      let ffiles := generate "https://github.com/chrisflav/skat" #[{ file := r0.file, json := withDistill forged }] "<p>METHODS</p>"
      let fcx := ((ffiles.find? (·.1 == "complexity.html")).map (·.2)).getD ""
      check "site: distill results are escaped" (has fcx "Agreement against size" && has fcx "&lt;script&gt;alert(4)"
        && !(ffiles.any fun (_, t) => has t "<script>alert(4)" || has t "<b>x</b>" || has t "<i>8</i>"))
  check "site: complexity in the navigation" (has (rfile "index.html") "complexity.html")
  check "site: the bits on the page of a rule set" (has (rfile "submissions/rules-classic.html") "18 rules, 151 nodes, 790 bits")
  -- the fixtures are older than the ranking: by rating, without a ranking section
  check "site: a tournament without a ranking" (!has tplay "id=\"ranking\"")
  let place (name : String) (rank : Nat) (score : Int) : Lean.Json := Lean.Json.mkObj [("name", Lean.Json.str name),
    ("rank", Lean.toJson rank), ("copeland", Lean.toJson score), ("undecided", Lean.toJson (1 : Nat)),
    ("nash", Lean.Json.mkObj [("score", Lean.toJson (-3.25 : Float)), ("weight", Lean.toJson (0.5 : Float))])]
  let rankedLg := (League.Site.tournamentLeague (truns.back!).json "play")
    |>.setObjVal! "ranking" (Lean.Json.arr #[place evil 1 2, place "house agent" 2 0, place "house" 3 (-2)])
    |>.setObjVal! "equal_margin" (Lean.toJson (1.0 : Float))
  let rankedHtml := League.Site.rankingBlurb "" rankedLg ++ League.Site.rankingTable "" rankedLg
  check "site: ranking" (has rankedHtml "Copeland" && has rankedHtml "-3.25" && !has rankedHtml evil)
  check "site: ratings in the order of the ranking" ((League.Site.rankedOf rankedLg).map
    (fun r => League.Site.str (League.Site.get r ["name"])) == #[evil, "house agent", "house"])
  check "site: intervals drawn" (has tplay "class=\"forest\"" && has tplay "class=\"ci\"")
  check "site: the history of every tournament" (has tplay "2026-12-13T03:17:00Z" && has tplay "2026-12-20T03:17:00Z")
  check "site: tournaments escape untrusted names" (!has (String.join (tfiles.toList.map (·.2))) "<script>alert(2)"
    && has tplay "&lt;script&gt;alert(2)&lt;/script&gt;")
  check "site: runs of both kinds" (has (tfile "runs.html") ">tournament<" && has (tfile "runs.html") ">run<")
  check "site: ratings on the submission page" (has (tfile "submissions/house.html") "Play league: rating")
  check "site: model size with the ratings" (has tplay "Model size" && has tplay ">4.5 MB<"
    && has tindex ">4.5 MB<")
  check "site: assets of a tournament on the submission page"
    (has (tfile "submissions/house.html") "model/tables.bin"
      && has (tfile "submissions/house.html") "cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd")

section Ratings
open Skat.League Skat.League.Rating Skat.League.Tournament

def near (x y : Float) (eps : Float := 1e-6) : Bool := (x - y).abs < eps

def testRatings : TestM Unit := do
  let x := (solve #[#[2.0, 1.0], #[1.0, 3.0]] #[3.0, 5.0]).getD #[]
  check "rating: solve" (x.size == 2 && near x[0]! 0.8 && near x[1]! 1.4)
  check "rating: singular" (solve #[#[1.0, 2.0], #[2.0, 4.0]] #[1.0, 2.0]).isNone
  -- consistent pair means are recovered exactly
  let r := fit 3 #[{ i := 1, j := 0, n := 10, mean := 5.0 }, { i := 2, j := 0, n := 10, mean := -3.0 },
    { i := 2, j := 1, n := 10, mean := -8.0 }]
  check "rating: exact fit" (r.size == 3 && near (r[0]!.getD 1) 0 && near (r[1]!.getD 0) 5 && near (r[2]!.getD 0) (-3))
  -- inconsistent means: least squares, weighted by deals
  let r := fit 3 #[{ i := 1, j := 0, n := 1, mean := 3.0 }, { i := 2, j := 0, n := 1, mean := 0.0 },
    { i := 2, j := 1, n := 1, mean := 0.0 }]
  check "rating: least squares" (near (r[1]!.getD 0) 2 && near (r[2]!.getD 0) 1) s!"{repr r}"
  let r := fit 3 #[{ i := 1, j := 0, n := 4, mean := 2.5 }]
  check "rating: unconnected participants have none" (near (r[1]!.getD 0) 2.5 && r[2]!.isNone)
  -- with the house agent as the only opponent the rating is the mean difference
  let ds := #[3.0, -1.0, 4.0, 1.0, -5.0, 9.0, 2.0, 6.0]
  let st : Stratum := { deals := 8, pairs := #[(1, 0, ds)] }
  let rated := rate 2 #[st] 500 7
  let some a := rated[1]! | check "rating: rated" false
  check "rating: mean against the reference" (near a.rating (mean ds))
  check "rating: interval around the rating" (a.lo ≤ a.rating && a.rating ≤ a.hi && a.lo < a.hi)
  check "rating: bootstrap s.e. near the analytic one" ((a.stderr - stdError ds).abs < 0.3 * stdError ds)
    s!"{a.stderr} vs {stdError ds}"
  check "rating: bootstrap is seeded" ((repr (rate 2 #[st] 500 7)).pretty == (repr rated).pretty)
  check "rating: another seed, another bootstrap" ((repr (rate 2 #[st] 500 8)).pretty != (repr rated).pretty)
  let flat := rate 2 #[{ deals := 3, pairs := #[(1, 0, #[2.0, 2.0, 2.0])] }] 100 1
  check "rating: no spread, no uncertainty" (flat[1]!.any fun r => near r.stderr 0 && near r.lo 2 && near r.hi 2)
  check "rating: quantile" (quantile #[1.0, 2.0, 3.0, 4.0] 0.5 == 2.0 && quantile #[1.0, 2.0, 3.0, 4.0] 0.975 == 4.0)
  check "deals for a target s.e." (dealsFor 30.0 2.0 10 1000 == 225 && dealsFor 30.0 0.5 10 1000 == 1000
    && dealsFor 3.0 2.0 10 1000 == 10 && dealsFor 0.0 2.0 10 1000 == 10)
  check "typical gap" (near (typicalGap #[0.0, 10.0, 4.0, 5.0]) 4.0 && near (typicalGap #[1.0]) 0.0)
  -- the bigger the spread, the more deals
  let prev (sd gap : Float) : Lean.Json := Lean.Json.mkObj [("kind", "tournament"),
    ("tournament", Lean.Json.mkObj [("leagues", Lean.Json.mkObj [("full", Lean.Json.mkObj [
      ("pairs", Lean.Json.arr #[Lean.Json.mkObj [("deals", Lean.toJson (100 : Nat)), ("sd", Lean.toJson sd)]]),
      ("ratings", Lean.Json.arr #[Lean.Json.mkObj [("rating", Lean.toJson (0.0 : Float))],
        Lean.Json.mkObj [("rating", Lean.toJson gap)]]), ("deal_seconds", Lean.toJson (10.0 : Float))])])])]
  let dealsIn (p : Lean.Json) : Nat := natOf (Tournament.get p ["deals", "full"])
  let p := plan {} #["full"] #["suit"] 2 (prev 40.0 20.0)
  check "plan: deals from the spread and the gap" (dealsIn p == 64) p.compress
  check "plan: at least min-deals" (dealsIn (plan {} #["full"] #[] 2 (prev 4.0 20.0)) == 30)
  check "plan: without history the default" (dealsIn (plan {} #["full"] #[] 2 .null) == 100)
  check "plan: a fixed target" (dealsIn (plan { targetSe := some 4.0 } #["full"] #[] 2 (prev 40.0 20.0)) == 100)
  let big := plan { maxShards := 2 } #["full"] #[] 40 (prev 40.0 20.0)
  check "plan: fewer deals to fit the shards" (natOf (Tournament.get big ["shards"]) == 2 &&
    dealsIn big < 64 && Tournament.get big ["capped"] == .bool true) big.compress
  let shardsOf (p : Lean.Json) : Nat := natOf (Tournament.get p ["shards"])
  let quick := plan {} #["full"] #[] 10 (prev 40.0 20.0)
  let slow := plan { buildSeconds := 1200.0 } #["full"] #[] 10 (prev 40.0 20.0)
  let slowPrev := (prev 40.0 20.0).setObjVal! "submissions"
    (Lean.Json.arr #[Lean.Json.mkObj [("build_seconds", Lean.toJson (1200 : Nat))]])
  check "plan: the builds take their part of a shard" (shardsOf quick == 1 && shardsOf slow == 3 &&
    shardsOf (plan {} #["full"] #[] 10 slowPrev) == 3) s!"{quick.compress} {slow.compress}"
  -- rule sets: no builds, but pairs like any participant
  let withRules := plan { buildSeconds := 1200.0 } #["full"] #[] 10 (prev 40.0 20.0) 8
  check "plan: rule sets are not built" (shardsOf withRules == 1 &&
    Tournament.floatOf (Tournament.get withRules ["setup_seconds"]) == 2.0 * 1200.0) withRules.compress
  -- histograms of answer times add up across shards
  let xs := #[120000, 250000, 250000, 3000000, 90000000]
  let h := Histogram.ofTimes xs
  let h2 := (Histogram.ofTimes (xs.extract 0 2)).merge (Histogram.ofTimes (xs.extract 2 5))
  check "histogram: merge" (h.json.compress == (Histogram.ofJson h2.json).json.compress)
  check "histogram: median within 6%" ((h.quantile 0.5 - 0.25).abs < 0.015 && h.count == 5)
/-- A stratum whose pairs have the given means, with a spread of `± sd` around them. -/
def leadStratum (means : Array (Nat × Nat × Float)) (sd : Float := 0.0) (deals : Nat := 20) : Stratum :=
  { deals, pairs := means.map fun (i, j, x) =>
      (i, j, (Array.range deals).map fun k => if k % 2 == 0 then x + sd else x - sd) }

/-- Is `p` an equilibrium of the symmetric game `a`? Nobody has a lead against it. -/
def isEquilibrium (a : Array (Array Float)) (p : Array Float) (eps : Float) : Bool :=
  near (p.foldl (· + ·) 0.0) 1.0 && p.all (· ≥ 0.0) && (Ranking.against a p).all (· ≤ eps)

def testRanking : TestM Unit := do
  let nears (xs ys : Array Float) (eps : Float := 1e-4) : Bool :=
    xs.size == ys.size && (xs.zip ys).all fun (x, y) => near x y eps
  -- the example of issue 13: aggressive, solid, house, weak (here with the house agent first)
  let st := leadStratum #[(1, 0, 6), (2, 0, 4), (2, 1, 1), (3, 0, -4), (3, 1, -12), (3, 2, -7)]
  let r := Ranking.rank 4 #[st] 100 7
  let row (k : Nat) : Ranking.Place := (r.places.find? (·.who == k)).getD default
  check "ranking: issue 13, order" (r.places.map (·.who) == #[2, 1, 0, 3]) s!"{repr r.places}"
  check "ranking: issue 13, Copeland" ((List.range 4).map (fun k => (row k).copeland) == [-1, 1, 3, -3])
  check "ranking: issue 13, Nash" (nears ((Array.range 4).map fun k => (row k).nash.rating) #[-4, -1, 0, -7])
  check "ranking: issue 13, the rating puts the aggressive one first"
    (let f := fit 4 (pairMeans #[st]); (f[1]!.getD 0) > (f[2]!.getD 0))
  -- outcomes from the intervals
  check "ranking: outcomes" ([(0.1, 0.5), (-3.0, -0.1), (-0.9, 1.0), (-0.9, 1.1), (0.0, 5.0)].map
    (fun (lo, hi) => Ranking.Outcome.ofInterval lo hi) == [.win, .loss, .equal, .undecided, .undecided])
  let one (x sd : Float) (deals boot : Nat) : Ranking.Outcome :=
    ((Ranking.rank 2 #[leadStratum #[(1, 0, x)] sd deals] boot 1).leads[0]!).outcome
  check "ranking: a noisy lead is undecided" (one 1 20 20 200 == .undecided && one 5 1 20 200 == .win)
  check "ranking: copies are equal" (one 0 0 20 200 == .equal)
  check "ranking: a single deal or no bootstrap decides nothing"
    (one 5 0 1 200 == .undecided && one 5 0 20 0 == .undecided)
  let two := Ranking.rank 2 #[leadStratum #[(1, 0, 2)], leadStratum #[(1, 0, 4)] 0 1] 50 1
  check "ranking: nor a single deal in one game type" (two.leads[0]!.outcome == .undecided)
  -- ties: 1 and 2 have the same score, 2 is rated higher, but 1 beats it
  let lead (i j : Nat) (o : Ranking.Outcome) : Ranking.Lead := { i, j, diff := default, outcome := o }
  let ls := #[lead 1 0 .undecided, lead 2 0 .win, lead 2 1 .loss, lead 3 0 .undecided, lead 3 1 .undecided, lead 3 2 .win]
  let ratings := #[0.0, 1.0, 9.0, 0.5]
  let scores := (Array.range 4).map (Ranking.copeland ls (Array.range 4))
  check "ranking: tied scores" (scores == #[-1, 1, -1, 1]) s!"{scores}"
  let ord := Ranking.order ls (ratings[·]!) 4 (Array.range 4)
  check "ranking: head to head before the rating" (ord == #[1, 3, 2, 0]) s!"{ord}"
  let cyc := #[lead 1 0 .win, lead 2 1 .win, lead 2 0 .loss]
  check "ranking: a cycle goes by the rating" (Ranking.order cyc (ratings[·]!) 3 (Array.range 3) == #[2, 1, 0])
  -- a tied group that splits, with a part that is still tied: 0, 1 and 2, 3 within {0, 1, 2, 3}
  let nested := #[lead 0 2 .win, lead 1 3 .win, lead 1 0 .win, lead 3 2 .win, lead 4 0 .loss, lead 4 1 .win,
    lead 4 2 .loss, lead 4 3 .loss]
  let full := Ranking.order nested (fun k => -k.toFloat) 5 (Array.range 5)
  check "ranking: the order has everyone once" (full.qsort (· < ·) == Array.range 5) s!"{full}"
  -- Nash averaging
  let rps := #[#[0.0, 1.0, -1.0], #[-1.0, 0.0, 1.0], #[1.0, -1.0, 0.0]]
  check "nash: rock paper scissors" (nears (Ranking.nash rps) #[1/3, 1/3, 1/3])
  let skewed := #[#[0.0, 1.0, -2.0], #[-1.0, 0.0, 3.0], #[2.0, -3.0, 0.0]]
  check "nash: unequal cycle" (nears (Ranking.nash skewed) #[3/6, 2/6, 1/6]) s!"{Ranking.nash skewed}"
  let copy := #[#[0.0, 0.0, 1.0, -1.0], #[0.0, 0.0, 1.0, -1.0], #[-1.0, -1.0, 0.0, 1.0], #[1.0, 1.0, -1.0, 0.0]]
  check "nash: copies share the weight" (nears (Ranking.nash copy) #[1/6, 1/6, 1/3, 1/3]) s!"{Ranking.nash copy}"
  check "nash: all equal" (nears (Ranking.nash #[#[0.0, 0.0], #[0.0, 0.0]]) #[1/2, 1/2])
  -- 0 and 1 are even; 1 loses to 2, which 0 beats: many equilibria without 2, with p₁ at most p₀
  let slack := #[#[0.0, 0.0, 2.0], #[0.0, 0.0, -1.0], #[-2.0, 1.0, 0.0]]
  check "nash: maximum entropy among several equilibria" (nears (Ranking.nash slack) #[1/2, 1/2, 0] 1e-3)
    s!"{Ranking.nash slack}"
  let mut g := Rng.ofSeed 13
  let mut bad := #[]
  for t in [0:200] do
    let n := 2 + t % 7
    let mut a := Array.replicate n (Array.replicate n 0.0)
    for i in [0:n] do
      for j in [0:i] do
        let (x, g') := g.below 4001
        g := g'
        let x := (x.toFloat - 2000.0) / 100.0
        a := (a.modify i (·.set! j x)).modify j (·.set! i (-x))
    if !isEquilibrium a (Ranking.nash a) 1e-3 then bad := bad.push t
  check "nash: equilibria of random games" bad.isEmpty s!"{bad}"
  -- participants that did not meet: no result, and the difference of the ratings in the game
  let apart := Ranking.rank 3 #[leadStratum #[(1, 0, 3)], leadStratum #[(2, 0, -2)]] 50 1
  let last := (apart.places.find? (·.who == 2)).getD default
  check "ranking: a pair that did not meet" (last.copeland == -1 && last.wins + last.losses + last.equal +
    last.undecided == 1 && near last.nash.rating (-5) 1e-4) s!"{repr apart.places}"
  let noisy := leadStratum #[(1, 0, 1), (2, 0, 1), (2, 1, 1)] 5
  check "ranking: seeded" ((repr (Ranking.rank 3 #[noisy] 50 3)).pretty == (repr (Ranking.rank 3 #[noisy] 50 3)).pretty)
  check "ranking: intervals of the Nash averages" ((Ranking.rank 3 #[noisy] 200 3).places.any fun p => p.nash.lo < p.nash.hi)

end Ratings

section CrossPlay
open Skat.League Skat.League.CrossPlay

/-- Games of every lineup of `n` participants on `deals` deals whose margins follow the points
model exactly: declarer `dec x`, defenders `def y + def z`, deal `7 d - 3`. -/
def modelGames (n deals : Nat) (dec dfn : Array Int) : Array GameOut := Id.run do
  let mut out := #[]
  for d in [0:deals] do
    for lu in lineups ((List.range n).toArray) do
      let decl := d % 3
      let g0 : GameOut := { stratum := "suit", deal := d, seats := lu, declarer := decl, points := #[0, 0, 0] }
      let (y, z) := g0.defenders
      let m := (7 * d : Int) - 3 + dec[g0.decl]! - dfn[y]! - dfn[z]!
      out := out.push { g0 with points := (#[0, 0, 0] : Array Int).set! decl m }
  return out

/-- Cells of every lineup class with `big` games each and the expected share of wins under the
win model: deal effect `0.3 d - 0.5`. -/
def modelCells (n deals : Nat) (dec dfn self : Array Float) (big : Float := 1.0e6) : Array (Array Cell) :=
  (List.range deals).toArray.map fun d => Id.run do
    let mut cs := #[]
    for x in [0:n] do
      for y in [0:n] do
        for z in [y:n] do
          let eta := 0.3 * d.toFloat - 0.5 + dec[x]! - dfn[y]! - dfn[z]! - (if y == z then self[y]! else 0.0)
          cs := cs.push { x, y, z, games := big, wins := (big * sigmoid eta).round }
    return cs

def testCrossPlay : TestM Unit := do
  let lus := lineups #[0, 1, 2]
  check "crossplay: every lineup" (lus.size == 27 && lus.contains #[0, 0, 0] && lus.contains #[2, 1, 0]
    && lus.toList.eraseDups.length == 27)
  let near2 (xs : Array Float) (ys : Array Float) (eps : Float) : Bool :=
    xs.size == ys.size && (xs.zip ys).all fun (x, y) => (x - y).abs < eps
  let got (r : Result) (f : Components → Option Rating.Rated) : Array Float :=
    r.components.map fun c => ((f c).map (·.rating)).getD 1000.0
  -- points model: recovered exactly, no self-partner term
  let dec : Array Int := #[0, 10, -5, 3]
  let dfn : Array Int := #[0, 4, -2, 6]
  let gs := modelGames 4 5 dec dfn
  let normals := #[(List.range 5).toArray.map fun d => dealNormal 4 (gs.filter (·.deal == d))]
  match ratePoints 4 normals 50 1 with
  | none => check "crossplay: points model fitted" false
  | some r =>
    check "crossplay: points declarer" (near2 (got r (·.dec)) (dec.map Float.ofInt) 1e-6) s!"{got r (·.dec)}"
    check "crossplay: points defender" (near2 (got r (·.dfn)) (dfn.map Float.ofInt) 1e-6) s!"{got r (·.dfn)}"
    check "crossplay: points overall" (near2 (got r (·.overall)) #[0.0, 6.0, -3.0, 5.0] 1e-6)
    check "crossplay: points model has no self-partner term" (r.components.all (·.self.isNone))
    check "crossplay: points, no residuals" (r.residualSd < 1e-6 && r.games == 5 * 64) s!"{r.residualSd}"
    check "crossplay: exact data, no uncertainty" (r.components.all fun c => c.dec.any (·.stderr < 1e-6))
  -- win model: the maximum likelihood of expected counts is the truth, the house agent's bonus too
  let wdec := #[0.0, 0.8, -0.5, 0.2]
  let wdfn := #[0.0, 0.3, -0.6, 0.4]
  let wself := #[0.2, -0.1, 0.5, 0.0]
  let cells := modelCells 4 6 wdec wdfn wself
  match rateWin 4 #[cells] 20 1 with
  | none => check "crossplay: win model fitted" false
  | some r =>
    check "crossplay: win declarer" (near2 (got r (·.dec)) wdec 0.01) s!"{got r (·.dec)}"
    check "crossplay: win defender" (near2 (got r (·.dfn)) wdfn 0.01) s!"{got r (·.dfn)}"
    check "crossplay: win self-partner bonuses" (near2 (got r (·.self)) wself 0.01 && !r.houseSelfFixed)
      s!"{got r (·.self)}"
    check "crossplay: win informative deals" (r.informativeDeals == 6)
  -- a deal the declarer always wins tells nothing
  let sure : Array Cell := cells[0]!.map fun c => { c with wins := c.games }
  let all := cells.push sure
  let a := fitWin 4 cells (cells.map fun _ => 1.0) (winFixed 4 false)
  let b := fitWin 4 all (all.map fun _ => 1.0) (winFixed 4 false)
  let flat (c : Option Coefs) : Array Float := (c.getD #[]).map (·.getD 0.0)
  check "crossplay: uninformative deals are left out" (a.isSome && near2 (flat a) (flat b) 1e-9)
  -- two participants: the house agent's bonus cannot be told from the deals and is fixed at 0
  match rateWin 2 #[modelCells 2 4 #[0.0, 0.5] #[0.0, 0.2] #[0.0, 0.3]] 10 1 with
  | none => check "crossplay: two participants fitted" false
  | some r => check "crossplay: two participants fix the house agent's bonus" (r.houseSelfFixed &&
      (r.components[1]!.self.any fun x => (x.rating - 0.3).abs < 0.01))
  let gs2 := modelGames 2 4 #[0, 5] #[0, 2]
  -- the pair match within a deal: one alone against two copies of the other, in all seats
  let deal0 := gs2.filter (·.deal == 0)
  let manual : Float := Id.run do
    let mut p1 : Int := 0
    let mut p0 : Int := 0
    for g in deal0 do
      if g.seats.contains 0 && g.seats.contains 1 then
        for (s, x) in g.seats.zip g.points do
          if s == 1 then p1 := p1 + x else p0 := p0 + x
    return (Float.ofInt p1 - Float.ofInt p0) / 9.0
  check "crossplay: pair difference as in the tournament" ((pairDiff deal0 1 0).any (near · manual))
    s!"{pairDiff deal0 1 0} vs {manual}"
  check "crossplay: pair difference needs all six games" (pairDiff (deal0.extract 0 5) 1 0).isNone
  -- a real run: three built-in agents on one deal, every lineup, reproducible
  let ps : Array Tournament.Participant :=
    #[{ name := Tournament.houseName, hello := none }, { name := "first", hello := none },
      { name := "random", hello := none }]
  let factory (k : Nat) : IO AgentFactory := pure <|
    if k == 0 then AI.houseAgent else if k == 1 then AI.simpleAgent "first" .firstLegal else AI.simpleAgent "random" .random
  let s : Settings := { games := #["suit"], deals := 1, seed := 3, boot := 50, records := true }
  let (plans, games) ← run s ps factory 1
  let (_, again) ← run s ps factory 1
  check "crossplay: n³ games per deal" (games.size == 27 && plans.size == 1 && plans[0]!.members == #[0, 1, 2]
    && plannedGames plans 1 == 27)
  check "crossplay: one declarer seat per deal" ((games.map (·.declarer)).toList.eraseDups.length == 1)
  check "crossplay: games are reproducible" (games == again)
  let res := report s (ps.map (·.name)) plans games
  let rowsOf (res : Lean.Json) (m : String) (path : List String := ["ratings"]) :=
    Tournament.arrOf (Tournament.get res (path ++ [m, "ratings"]))
  let winErr := Tournament.get res ["ratings", "win", "error"]
  check "crossplay: report has both models" ((rowsOf res "points").size == 3 &&
    ((rowsOf res "win").size == 3 || winErr != .null) &&
    (Tournament.arrOf (Tournament.get res ["game_records"])).size == 27) (res.compress.take 300).toString
  check "crossplay: game records only on request"
    (Tournament.get (report { s with records := false } (ps.map (·.name)) plans games) ["game_records"] == .null)
  -- random wins and losses: suit with three participants, null without the third
  let mut g := Rng.ofSeed 11
  let mut coin : Array GameOut := #[]
  for (st, ms) in [("suit", #[0, 1, 2]), ("null", #[0, 1])] do
    for d in [0:30] do
      for lu in lineups ms do
        let (k, g') := g.below 2
        g := g'
        let pts : Array Int := if k == 0 then #[0, 0, 0] else #[40, 40, 40]
        coin := coin.push { stratum := st, deal := d, seats := lu, declarer := d % 3
                            points := pts.set! (d % 3) (if k == 0 then 72 else -122) }
  let plans2 : Array Plan := #[{ name := "suit", pattern := default, members := #[0, 1, 2] },
    { name := "null", pattern := default, members := #[0, 1] }]
  let res2 := report { s with deals := 30, games := #["suit", "null"] } (ps.map (·.name)) plans2 coin
  check "crossplay: both models fitted" ((rowsOf res2 "win").size == 3 && (rowsOf res2 "points").size == 3)
    (res2.compress.take 300).toString
  check "crossplay: self-partner bonus and pair rating only with the win model"
    ((rowsOf res2 "win").all (fun r => Tournament.get r ["self_partner"] != .null && Tournament.get r ["pair"] != .null) &&
     (rowsOf res2 "points").all (fun r => Tournament.get r ["self_partner"] == .null && Tournament.get r ["pair"] == .null))
  -- by game type: only the participants of that game type, with their games of it
  let gamesOf (rows : Array Lean.Json) : List (String × Nat) :=
    (rows.map fun r => (Tournament.strOf (Tournament.get r ["name"]), Tournament.natOf (Tournament.get r ["games"]))).toList
  let nullRows := rowsOf res2 "points" ["by_game", "null"]
  check "crossplay: a game type lists only its participants, with its games"
    (gamesOf nullRows == [(Tournament.houseName, 7 * 30), ("first", 7 * 30)] &&
     Tournament.natOf (Tournament.get res2 ["by_game", "null", "games"]) == 8 * 30) (toString (gamesOf nullRows))
  check "crossplay: pooled games per participant"
    (gamesOf (rowsOf res2 "points") == [(Tournament.houseName, (19 + 7) * 30), ("first", (19 + 7) * 30),
      ("random", 19 * 30)]) (toString (gamesOf (rowsOf res2 "points")))
  -- game types: only participants that support all of the pattern, whatever their order
  let hello (name : String) (pats : Array String) : Hello :=
    { protocol := 1, name, capabilities := #["play"], games := pats, patterns := pats.filterMap Protocol.patternOf? }
  let part (name : String) (pats : Array String) : Tournament.Participant := { name, hello := some (hello name pats) }
  let house : Tournament.Participant := { name := Tournament.houseName, hello := none }
  let subs := #[part "full" #["suit"], part "clubs" #["clubs"], part "plain" #["suit-plain"], part "null" #["null"]]
  let membersOf (ps : Array Tournament.Participant) (g : String) : List String × List String :=
    match (strata #[g] ps)[0]? with
    | some p => ((p.members.map (ps[·]!.name)).qsort (· < ·) |>.toList, (p.leftOut.map (ps[·]!.name)).toList)
    | none => ([], [])
  let fwd := #[house] ++ subs
  let bwd := #[house] ++ subs.reverse
  check "crossplay: participants of a game type support all of its pattern"
    (membersOf fwd "suit" == (["full", Tournament.houseName, "plain"], ["clubs"])) (toString (membersOf fwd "suit"))
  check "crossplay: participants do not depend on their order"
    (membersOf fwd "suit" == membersOf bwd "suit" && membersOf fwd "clubs" == membersOf bwd "clubs" &&
     (membersOf fwd "clubs").1.length == 4) s!"{membersOf bwd "suit"} {membersOf fwd "clubs"}"
  check "crossplay: a game type nobody else plays is left out" ((strata #["grand"] fwd).isEmpty)
  check "crossplay: unknown game names" (unknownGames #["suit", "bogus", "null-hand"] == #["bogus"])
end CrossPlay

section Shards
open Skat.League Skat.League.Tournament
open Lean (Json)

/-- A submission of the fake tournament, as a shard reports it. -/
def fakeSub (name : String) (caps games : Array String) (k : Nat := 0) : Json :=
  Json.mkObj [("name", Json.str name), ("capabilities", Lean.toJson caps), ("games", Lean.toJson games),
    ("peak_memory_kb", Lean.toJson (1000 : Nat)), ("oom_kills", Lean.toJson (0 : Nat)),
    ("failures", Lean.toJson (if k == 0 then 1 else 0)),
    ("leagues", Json.mkObj (matchLeagues.toList.map fun l =>
      (l, ({ invalid := if k == 0 then 1 else 0 } : LeagueCounters).json)))]

def fakeSettings : Settings :=
  { leagues := #["open", "play", "full"], games := #["suit", "null"]
    deals := #[("play", 7), ("full", 5)], seed := 3, chunk := 3, boot := 200 }

/--
Shard `k` of `n` of a fake tournament: made-up but deterministic points per deal; the
counters of the submissions are all in shard 0.
-/
def fakeShard (k n : Nat) (subs : Array Json) : Json :=
  let subs := subs.map fun s => if k == 0 then s else
    s.setObjVal! "failures" (Lean.toJson (0 : Nat)) |>.setObjVal! "leagues"
      (Json.mkObj (matchLeagues.toList.map fun l => (l, ({} : LeagueCounters).json)))
  -- the jobs of the submissions that started in this shard
  let hellos := (subs.filter (Tournament.get · ["error"] == .null)).filterMap fun s =>
    (helloOf s).map (strOf (Tournament.get s ["name"]), ·)
  let js := shardJobs (jobs fakeSettings hellos) k n
  let outs := js.map fun j =>
    let deals := (List.range (j.hi - j.lo)).toArray.map fun d =>
      let i := j.lo + d
      let h := (fnv s!"{j.key}/{i}").toNat
      ({ i, aPoints := Int.ofNat (h % 400) - 150, bPoints := Int.ofNat (h / 400 % 300) - 100
         aSeats := 9, bSeats := 9, passed := h % 2
         aDeclared := #[("suit", 1, h % 2, 24)]
         games := (Array.range 6).map fun k => if h % 2 == 1 && k == 0 then { deal := i, seatsA := #[true, false, false] } else
           { deal := i, seatsA := (Array.range 3).map fun s => (s == k % 3) == (k < 3), declarer := some (h % 3)
             bid := 18 + k, contract := "clubs-hand", won := k % 2 == 0, overbid := k == 5, cardPoints := 60 + k
             points := #[Int.ofNat k - 3, 40, 0] } } : DealOut)
    ({ job := j, deals, openResult := Json.mkObj [("summary", Json.mkObj [("correct", Lean.toJson (3 : Nat))])]
       seconds := 1.5 } : JobOut)
  Json.mkObj [("kind", Json.str "tournament-shard"), ("shard", Lean.toJson k), ("shards", Lean.toJson n),
    ("protocol", Lean.toJson (1 : Nat)), ("lean", Json.str "v"), ("date", Json.str s!"2026-12-20T00:0{k}:00Z"),
    ("commit", Json.str "abc"), ("config", Json.mkObj fakeSettings.json), ("submissions", Json.arr subs),
    ("jobs", Json.arr (outs.map (·.json)))]

def testShards : TestM Unit := do
  let subs := #[fakeSub "alpha" #["solve", "bidding", "play"] #["suit", "grand", "null"],
    fakeSub "beta" #["play"] #["suit"], fakeSub "gamma" #["bidding", "play"] #["null", "suit"]]
  let all := jobs fakeSettings (subs.filterMap fun s => (helloOf s).map (strOf (Tournament.get s ["name"]), ·))
  -- open: alpha; play: 4 participants, suit 6 pairs, null 3 pairs (beta plays suit only), 3 jobs
  -- each; full: house, alpha, gamma: 3 pairs, 2 jobs each
  check "tournament: jobs" (all.size == 1 + (6 + 3) * 3 + 3 * 2) s!"{all.size}"
  check "tournament: shards split the jobs" ((shardJobs all 0 4).size + (shardJobs all 1 4).size +
    (shardJobs all 2 4).size + (shardJobs all 3 4).size == all.size)
  check "tournament: the deals depend on the seed, league, game type and index only"
    (dealSeed 3 "play" "suit" 5 == dealSeed 3 "play" "suit" 5 && dealSeed 3 "play" "suit" 5 != dealSeed 3 "play" "suit" 6
     && dealSeed 3 "play" "suit" 5 != dealSeed 4 "play" "suit" 5 && dealSeed 3 "play" "suit" 5 < 2 ^ 28)
  let one := merge #[fakeShard 0 1 subs]
  let three := merge #[fakeShard 2 3 subs, fakeShard 0 3 subs, fakeShard 1 3 subs]
  let strip (r : Except String Json) : String := match r with
    | .ok j => (j.setObjVal! "config" .null |>.setObjVal! "date" .null).compress
    | .error e => s!"error {e}"
  check "tournament: merging is independent of the shards" (strip one == strip three) (strip three)
  check "tournament: and of their order"
    (strip three == strip (merge #[fakeShard 1 3 subs, fakeShard 2 3 subs, fakeShard 0 3 subs]))
  check "tournament: a missing shard" (match merge #[fakeShard 0 3 subs, fakeShard 1 3 subs] with
    | .error _ => true | .ok _ => false)
  check "tournament: a shard twice" (match merge #[fakeShard 0 2 subs, fakeShard 0 2 subs] with
    | .error _ => true | .ok _ => false)
  let dropped := (fakeShard 0 1 subs).setObjVal! "jobs"
    (Json.arr ((arrOf (Tournament.get (fakeShard 0 1 subs) ["jobs"])).extract 1 1000))
  check "tournament: a missing job" (match merge #[dropped] with | .error _ => true | .ok _ => false)
  let .ok res := one | check "tournament: merge" false (strip one)
  let play := Tournament.get res ["tournament", "leagues", "play"]
  check "tournament: participants" (Tournament.get play ["participants"] ==
    Lean.toJson #["house agent", "alpha", "beta", "gamma"])
  check "tournament: ratings of everyone" ((arrOf (Tournament.get play ["ratings"])).size == 4)
  check "tournament: ratings per game type" ((arrOf (Tournament.get play ["by_game", "null"])).size == 3)
  check "tournament: every pair" ((arrOf (Tournament.get play ["pairs"])).size == 6)
  let ranking := arrOf (Tournament.get play ["ranking"])
  check "tournament: ranking of everyone" (ranking.map (natOf <| Tournament.get · ["rank"]) == #[1, 2, 3, 4])
  -- beta plays suit games only, gamma suit and null: everyone meets everyone
  check "tournament: every opponent counts once" (ranking.all fun r =>
    ["wins", "losses", "equal", "undecided"].foldl (fun acc k => acc + natOf (Tournament.get r [k])) 0 == 3)
  check "tournament: the outcome of every pair" ((arrOf (Tournament.get play ["pairs"])).all fun p =>
    ["win", "loss", "equal", "undecided"].contains (strOf (Tournament.get p ["outcome"])))
  -- the games: in the shards always, in the merged results on request
  check "tournament: no games without --game-records" (Tournament.get res ["game_records"] == .null)
  let withGames := merge #[fakeShard 1 2 subs, fakeShard 0 2 subs] (records := true)
  check "tournament: the games do not depend on the shards"
    (strip withGames == strip (merge #[fakeShard 0 1 subs] (records := true)))
  let games := arrOf (Tournament.get (withGames.toOption.getD .null) ["game_records"])
  let columns := arrOf (Tournament.get (withGames.toOption.getD .null) ["game_columns"])
  check "tournament: every game" (games.size == 6 * ((6 + 3) * 7 + 3 * 5) &&
    games.all fun g => (arrOf g).size == columns.size) s!"{games.size}"
  let rec1 : GameRecord := { deal := 4, seatsA := #[false, true, false], declarer := some 2, bid := 23, contract := "null"
                             won := true, overbid := true, cardPoints := 7, points := #[0, -5, 73] }
  let passed : GameRecord := { deal := 4, seatsA := #[true, false, true] }
  check "tournament: a game is read back" ([rec1, passed].all fun g => GameRecord.ofRow (Json.arr (g.row "a" "b")) == g)
  check "tournament: a passed deal has no declarer" ((passed.row "x" "y")[4]! == .null && (passed.row "x" "y")[7]! == .null
    && (passed.row "x" "y")[2]! == Json.str "y")
  let bare := (fakeShard 0 1 subs).setObjVal! "jobs" (Json.arr ((arrOf (Tournament.get (fakeShard 0 1 subs) ["jobs"])).map
    (·.setObjVal! "games" (Json.arr #[]))))
  check "tournament: shards without games" ((merge #[bare]).toOption.isSome && (merge #[bare] true).toOption.isNone)
  let alpha := (arrOf (Tournament.get res ["submissions"]))[0]!
  check "tournament: counters summed over the shards" (natOf (Tournament.get alpha ["failures"]) == 1 &&
    natOf (Tournament.get alpha ["leagues", "play", "invalid"]) == 1)
  check "tournament: the open league" (Tournament.get alpha ["leagues", "open", "summary", "correct"] == Lean.toJson (3 : Nat))
  check "tournament: against the house agent as in skat-league run"
    (natOf (Tournament.get alpha ["leagues", "play", "deals"]) == 14 &&
     natOf (Tournament.get alpha ["leagues", "full", "diff", "n"]) == 5 &&
     natOf (Tournament.get alpha ["leagues", "full", "by_game", "suit", "declared"]) == 5)
  -- a submission that failed in one shard is out of the tournament
  let broken := (fakeShard 1 3 subs).setObjVal! "submissions" (Json.arr (subs.modify 1 fun s =>
    s.setObjVal! "error" (Json.str "build failed")))
  let survivors := subs.filter fun s => Tournament.get s ["name"] != Json.str "beta"
  let mixed := merge #[fakeShard 0 3 survivors |>.setObjVal! "submissions" (Json.arr subs), broken,
    fakeShard 2 3 survivors |>.setObjVal! "submissions" (Json.arr subs)]
  check "tournament: a submission that failed in a shard" (match mixed with
    | .ok r => (arrOf (Tournament.get r ["tournament", "leagues", "play", "ratings"])).size == 3 &&
        Tournament.get ((arrOf (Tournament.get r ["submissions"]))[1]!) ["error"] == Json.str "build failed"
    | .error _ => false) (strip mixed)
  -- the first submission fails to start in one shard only: the others keep their jobs
  let failing (name : String) (xs : Array Json) : Array Json := xs.map fun s =>
    if Tournament.get s ["name"] == Json.str name then s.setObjVal! "error" (Json.str "no handshake") else s
  let flaky := merge #[fakeShard 0 2 subs, fakeShard 1 2 (failing "alpha" subs)]
  let flaky3 := merge #[fakeShard 0 3 subs, fakeShard 1 3 subs, fakeShard 2 3 (failing "alpha" subs)]
  let lost := merge #[fakeShard 0 1 (failing "alpha" subs)]
  let tour (r : Except String Json) : String := match r with
    | .ok j => (Tournament.get j ["tournament"]).compress
    | .error e => s!"error {e}"
  check "tournament: a submission that failed in one shard only" (match flaky with
    | .ok r => Tournament.get r ["tournament", "leagues", "play", "participants"] ==
          Lean.toJson #["house agent", "beta", "gamma"] &&
        Tournament.get ((arrOf (Tournament.get r ["submissions"]))[0]!) ["error"] == Json.str "no handshake"
    | .error _ => false) (strip flaky)
  check "tournament: an unhealthy submission, one shard or many"
    (tour lost == tour flaky && tour lost == tour flaky3) s!"{tour lost}\n{tour flaky}\n{tour flaky3}"
  -- a submission that announces other game types in another shard is out of the tournament
  let other := subs.map fun s =>
    if Tournament.get s ["name"] == Json.str "gamma" then s.setObjVal! "games" (Lean.toJson #["suit"]) else s
  let differ := merge #[fakeShard 0 2 subs, fakeShard 1 2 other]
  check "tournament: different handshakes in different shards" (match differ with
    | .ok r => Tournament.get r ["tournament", "leagues", "play", "participants"] ==
          Lean.toJson #["house agent", "alpha", "beta"] &&
        Tournament.get ((arrOf (Tournament.get r ["submissions"]))[2]!) ["error"] ==
          Json.str "different handshakes in different shards"
    | .error _ => false) (strip differ)
end Shards


section Play

open Skat.League Skat.League.Play Skat.Http Skat.Protocol
open Lean (Json)

def playLimits : Limits := { requestMs := 500, helloMs := 5000, graceMs := 100, stderr := false }

/-- The test engine of `tests/play/engine` in a mode: `first-legal`, `hang` or `crash`. -/
def shEngine (mode : String) : IO Engine := do
  let cmd : Command := { run := s!"sh engine.sh {mode}", dir := "tests/play/engine" }
  let stats ← Stats.new
  let (c, hello) ← Client.start "main" cmd playLimits stats
  let _ ← c.close
  match hello with
  | .ok h => return .submission s!"test-{mode}" (← Submission.new cmd playLimits stats) h
  | .error e => throw (IO.userError s!"test engine {mode}: {e}")

def playCfg (mode : String) (deals : Nat) : Play.Config :=
  { mode, deals, seed := 7, lingerMs := 300, verbose := false, games := #["suit", "grand", "null"] }

def hostHeaders (s : Session) : Array (String × String) := #[("Host", s!"127.0.0.1:{s.server.port}")]

def postJson (s : Session) (path : String) (j : Json) : IO Response :=
  Http.request s.server.port "POST" s!"{path}?token={s.token}"
    (hostHeaders s ++ #[("Content-Type", "application/json"), ("Origin", s!"http://127.0.0.1:{s.server.port}")])
    j.compress.toUTF8

/-- What the scripted browser saw. -/
structure Browsed where
  msgs : Array Json := #[]
  ends : Nat := 0
  bye : Bool := false
  /-- Statuses of the answers it got wrong on purpose. -/
  refused : Array Nat := #[]
  /-- Ids of the requests in a stream opened afresh after an answer, and that answer's id. -/
  fresh : Option (Array Nat × Nat) := none
  reconnects : Nat := 0
  errors : Array String := #[]

/-- The scripted browser's answer: it bids and holds in odd deals, picks the first option. -/
def browserAnswer (j : Json) (deal : Nat) : Json := Id.run do
  let id := Lean.toJson ((nat? j "id").getD 0)
  let firstOf (k : String) : Json := match field? j k with
    | some (.arr xs) => xs[0]?.getD .null
    | _ => .null
  let fields : List (String × Json) := match (str? j "type").getD "" with
    | "hello" => [("protocol", Lean.toJson (1 : Nat)), ("name", "scripted browser"),
        ("capabilities", Lean.toJson #["bidding", "play"]), ("games", Lean.toJson #["suit", "grand", "null"])]
    | "bid" => [("bid", if deal % 2 == 1 then firstOf "values" else .null)]
    | "hold" => [("hold", Lean.toJson (deal % 2 == 1))]
    | "hand_game" => [("hand_game", Lean.toJson false)]
    | "discard" => match field? j "hand" with
      | some (.arr xs) => [("discard", Json.arr (xs.extract 0 2))]
      | _ => []
    | "declare" => [("game", firstOf "games")]
    | "play" => [("card", firstOf "legal")]
    | ty => [("error", Json.str s!"unknown request {ty}")]
  return Json.mkObj (("id", id) :: fields)

/--
Play a session as a browser would: read the event stream, answer every request
by `POST /answer`. With `reconnect` the stream is dropped after the first `start`
and opened again with `Last-Event-ID`; with `wrongFirst` the first card is first
answered with an illegal card and a wrong id; `quitAfter` deals it quits.
-/
partial def browse (s : Session) (reconnect wrongFirst : Bool := false) (quitAfter : Option Nat := none) :
    IO Browsed := do
  let out ← IO.mkRef ({} : Browsed)
  let deal ← IO.mkRef 0
  let wrong ← IO.mkRef wrongFirst
  let quitSent ← IO.mkRef false
  let rec session (last : Option String) (tries : Nat) : IO Unit := do
    if tries > 20 then
      out.modify fun b => { b with errors := b.errors.push "too many reconnects" }
      return
    let hs := hostHeaders s ++ (match last with | some l => #[("Last-Event-ID", l)] | none => #[])
    let st ← Http.openRequest s.server.port "GET" s!"/events?token={s.token}" hs
    if st.status != 200 then
      out.modify fun b => { b with errors := b.errors.push s!"events: {st.status}" }
      return
    let rec lines (last : Option String) : IO (Option String × Bool) := do
      let some line ← st.line 30000 | return (last, false)
      if line.startsWith "id: " then return ← lines (some (line.drop 4).toString)
      if !line.startsWith "data: " then return ← lines last
      let .ok j := Json.parse (line.drop 6).toString | return ← lines last
      out.modify fun b => { b with msgs := b.msgs.push j }
      match str? j "type" with
      | some "bye" =>
        out.modify fun b => { b with bye := true }
        return (last, true)
      | some "start" =>
        deal.set ((nat? j "deal").getD 0)
        if reconnect && (← out.get).reconnects == 0 then
          out.modify fun b => { b with reconnects := b.reconnects + 1 }
          return (last, false)
      | some "end" =>
        out.modify fun b => { b with ends := b.ends + 1 }
        if let some n := quitAfter then
          if (← out.get).ends ≥ n && !(← quitSent.get) then
            quitSent.set true
            let r ← postJson s "/quit" (Json.mkObj [])
            if r.status != 204 then out.modify fun b => { b with errors := b.errors.push s!"quit: {r.status}" }
      | _ => pure ()
      if let some id := nat? j "id" then
        if str? j "type" == some "play" && (← wrong.get) then
          wrong.set false
          let bad ← postJson s "/answer" (Json.mkObj [("id", Lean.toJson id), ("card", "XX")])
          let stale ← postJson s "/answer" (Json.mkObj [("id", Lean.toJson (id + 100)),
            ("card", (browserAnswer j 0).getObjValD "card")])
          out.modify fun b => { b with refused := b.refused ++ #[bad.status, stale.status] }
        let r ← postJson s "/answer" (browserAnswer j (← deal.get))
        -- a page loaded now gets the deal so far, without the requests answered already
        if reconnect && str? j "type" == some "play" && (← out.get).fresh.isNone then
          let st ← Http.openRequest s.server.port "GET" s!"/events?token={s.token}" (hostHeaders s)
          let rec ids (acc : Array Nat) : IO (Array Nat) := do
            let some line ← st.line 300 | return acc
            match Json.parse (line.drop 6).toString with
            | .ok m => ids (if line.startsWith "data: " then acc ++ (nat? m "id").toArray else acc)
            | .error _ => ids acc
          let got ← ids #[]
          st.close
          out.modify fun b => { b with fresh := some (got, id) }
        -- 409: the session ended (a quit) before the answer
        if r.status != 204 && r.status != 409 then
          out.modify fun b => { b with errors := b.errors.push s!"answer {id}: {r.status} {r.text}" }
      lines last
    let (last', done) ← lines last
    st.close
    if !done then session last' (tries + 1)
  session none 0
  out.get

/-- The checks of requests that must be refused, against a fresh session. -/
def testPlaySecurity (s : Session) : TestM Unit := do
  let port := s.server.port
  let host := hostHeaders s
  let get (target : String) (hs : Array (String × String)) : IO Response := Http.request port "GET" target hs
  let ok ← get s!"/?token={s.token}" host
  check "play: the page with the token" (ok.status == 200 && (ok.text.splitOn s!"play.js?token={s.token}").length == 2)
  check "play: a content security policy" ((ok.header? "content-security-policy").any (·.startsWith "default-src 'none'"))
  check "play: no referrer" (ok.header? "referrer-policy" == some "no-referrer")
  check "play: the token in a header" ((← get "/play.js" (host.push ("X-Skat-Token", s.token))).status == 200)
  check "play: localhost is this server too"
    ((← get s!"/play.css?token={s.token}" #[("Host", s!"localhost:{port}")]).status == 200)
  check "play: no token" ((← get "/" host).status == 403)
  check "play: a wrong token" ((← get s!"/?token={s.token.drop 1}0" host).status == 403)
  check "play: a token in a cookie is not one" ((← get "/" (host.push ("Cookie", s!"token={s.token}"))).status == 403)
  check "play: a foreign Host (DNS rebinding)"
    ((← get s!"/?token={s.token}" #[("Host", s!"evil.example:{port}")]).status == 421)
  check "play: another port in Host" ((← get s!"/?token={s.token}" #[("Host", s!"127.0.0.1:{port + 1}")]).status == 421)
  check "play: no Host" ((← get s!"/?token={s.token}" #[]).status == 421)
  check "play: a foreign Origin"
    ((← get s!"/events?token={s.token}" (host.push ("Origin", "http://evil.example"))).status == 403)
  check "play: Origin null" ((← get s!"/?token={s.token}" (host.push ("Origin", "null"))).status == 403)
  check "play: a cross-site fetch" ((← get s!"/?token={s.token}" (host.push ("Sec-Fetch-Site", "cross-site"))).status == 403)
  let post (path ct : String) (hs : Array (String × String) := host) : IO Response :=
    Http.request port "POST" s!"{path}?token={s.token}" (hs.push ("Content-Type", ct)) "{\"id\":0}".toUTF8
  check "play: answers must be JSON" ((← post "/answer" "text/plain").status == 415)
  check "play: a form cannot quit" ((← post "/quit" "application/x-www-form-urlencoded").status == 415)
  check "play: a cross-origin answer"
    ((← post "/answer" "application/json" (host.push ("Origin", "http://evil.example"))).status == 403)
  check "play: an answer without a token"
    ((← Http.request port "POST" "/answer" (host.push ("Content-Type", "application/json")) "{\"id\":0}".toUTF8).status == 403)
  check "play: GET of the answer endpoint" ((← get s!"/answer?token={s.token}" host).status == 405)
  check "play: no other paths" ((← get s!"/etc/passwd?token={s.token}" host).status == 404)
  check "play: nothing to answer yet" ((← post "/answer" "application/json").status == 409)
  let big ← Http.request port "POST" s!"/answer?token={s.token}" (host.push ("Content-Type", "application/json"))
    (ByteArray.mk (Array.replicate (70 * 1024) 32))
  check "play: a body too large" (big.status == 413)
  check "play: a duplicate Host"
    ((← get s!"/?token={s.token}" (host.push ("Host", s!"evil.example:{port}"))).status == 400)

/-- The HTTP server's parser, connection limit and accept loop, and the token comparison. -/
def testHttp : TestM Unit := do
  check "token: equal" (sameToken "00ff" "00ff" && sameToken "" "")
  check "token: differs in the first or the last position" (!sameToken "10ff" "00ff" && !sameToken "00fe" "00ff")
  check "token: a prefix or a longer string is not the token"
    (!sameToken "00f" "00ff" && !sameToken "00ff0" "00ff" && !sameToken "" "00ff")
  check "token: a NUL after the token is not padding" (!sameToken "00ff\x00" "00ff")
  let parsed (hs : List String) : Bool :=
    (Http.parseHead ("\r\n".intercalate ("GET / HTTP/1.1" :: hs))).toOption.isSome
  check "http: headers" (parsed ["Host: a", "Accept: x", "accept: y", "X-Time: 10:30"])
  check "http: a header line without a colon" (!parsed ["Host: a", "garbage"])
  check "http: a header name with a space" (!parsed ["Bad Name: a"])
  check "http: duplicate Host, Content-Length or Origin"
    (!parsed ["Host: a", "host: b"] && !parsed ["Content-Length: 1", "Content-Length: 1"] &&
     !parsed ["Origin: http://a", "ORIGIN: http://a"])
  check "http: transient accept errors"
    (Http.transientAcceptError (.resourceExhausted none 24 "too many open files") &&
     Http.transientAcceptError (.interrupted "accept" 4 "interrupted system call") &&
     Http.transientAcceptError (.otherError Http.econnaborted "software caused connection abort") &&
     Http.transientAcceptError (.permissionDenied none Http.econnaborted "x") &&
     Http.transientAcceptError (.otherError (0 - Http.econnaborted) "x"))
  check "http: a permanent accept error"
    (!Http.transientAcceptError (.invalidArgument none 9 "bad file descriptor") &&
     !Http.transientAcceptError (.otherError 5 "software caused connection abort"))
  -- connections over the limit get a 503 from the accept loop, the others are not disturbed
  let srv ← Http.Server.listen
  let log ← IO.mkRef (#[] : Array String)
  let served ← IO.asTask (prio := .dedicated)
    (srv.serve { maxConns := 2 } (fun _ c => do let _ ← Http.respond c 200 #[] "hi".toUTF8)
      (log := fun m => log.modify (·.push m)))
  let idle ← (List.range 2).mapM fun _ => Http.connect srv.port
  IO.sleep 100
  let start ← IO.monoMsNow
  let over ← try some <$> Http.request srv.port "GET" "/" #[("Host", "x")] (ms := 3000) catch _ => pure none
  check "http: a connection over the limit gets 503 at once"
    (over.any (·.status == 503) && (← IO.monoMsNow) - start < 2000) s!"{over.map (·.status)}"
  -- the request is drained, not left unread: closing with unread data would send a reset
  let bigBody := ByteArray.mk (Array.replicate 200000 97)
  let big ← try some <$> Http.request srv.port "POST" "/" #[("Host", "x")] bigBody (ms := 3000)
    catch _ => pure none
  check "http: a refused request with a large body still gets its 503" (big.any (·.status == 503))
    s!"{big.map (·.status)}"
  for c in idle do try c.close catch _ => pure ()
  IO.sleep 200
  let ok ← Http.request srv.port "GET" "/" #[("Host", "x")]
  check "http: below the limit again" (ok.status == 200)
  -- a permanent error of accept (the socket closed under the loop) ends it, logged
  try srv.sock.close catch _ => pure ()
  let res ← IO.wait served
  check "http: a permanent accept error ends the loop"
    (match res with | .ok (some _) => true | _ => false) s!"{(← log.get)}"
  check "http: and is logged" ((← log.get).any (·.startsWith "cannot accept connections any more"))
  -- in a session, the referee ends the session with an error then
  let s ← Play.create (playCfg "full" 1) #[.builtin "house agent" AI.houseAgent, .builtin "house agent" AI.houseAgent]
  let run ← IO.asTask (prio := .dedicated) s.run
  IO.sleep 200
  try s.server.sock.close catch _ => pure ()
  check "play: the session ends when the server cannot accept any more"
    (match ← IO.wait run with
      | .error e => ((toString e).splitOn "stopped accepting connections").length > 1
      | .ok _ => false)

def testPlay : TestM Unit := do
  testHttp
  -- whole deals with an auction against the house agent and an engine process, through HTTP
  let s ← Play.create (playCfg "full" 3) #[.builtin "house agent" AI.houseAgent, ← shEngine "first-legal"]
  check "play: the URL" (s.url == s!"http://127.0.0.1:{s.server.port}/?token={s.token}" && s.token.length == 64)
  testPlaySecurity s
  let run ← IO.asTask (prio := .dedicated) s.run
  let b ← browse s (reconnect := true) (wrongFirst := true)
  let summary ← IO.ofExcept (← IO.wait run)
  check "play: three whole deals" (b.ends == 3 && b.bye && summary.deals == 3 && b.errors.isEmpty)
    s!"{b.ends} {b.bye} {summary.deals} {b.errors}"
  check "play: the handshake goes to the page" ((b.msgs[0]?.bind (str? · "type")) == some "hello")
  check "play: reconnected with Last-Event-ID" (b.reconnects == 1 &&
    (b.msgs.filter (str? · "type" == some "start")).size == 3)
  check "play: a new page does not get answered requests again"
    (b.fresh.any fun (ids, answered) => ids.all (· > answered)) s!"{repr b.fresh}"
  check "play: an illegal card and a stale id are refused" (b.refused == #[400, 409]) s!"{b.refused}"
  let ends := b.msgs.filter (str? · "type" == some "end")
  check "play: every end has the points of every seat"
    (ends.all fun j => match field? j "points" with | some (.arr xs) => xs.size == 3 | _ => false)
  let starts := b.msgs.filter (str? · "type" == some "start")
  check "play: your seat moves on" (starts.map (nat? · "seat") == #[some 0, some 1, some 2])
  check "play: the names of the players"
    (starts.all fun j => field? j "players" |>.any fun p => p.compress.startsWith "[" && (p.compress.splitOn "\"you\"").length == 2)
  let total := summary.records.foldl (fun acc r => acc + r.tournamentPoints.foldl (· + ·) 0) 0
  check "play: the scores add up" (summary.points.foldl (· + ·) 0 == total)
  let requests := b.msgs.filter fun j => (nat? j "id").isSome && str? j "type" != some "hello"
  check "play: requests carry the protocol's fields" (requests.all fun j =>
    (str? j "table").isSome && (nat? j "seat").isSome && (field? j "hand").isSome)
  check "play: the legal cards come from the server" (requests.all fun j =>
    str? j "type" != some "play" || (field? j "legal").isSome)
  check "play: the server stopped"
    ((← (try (do let _ ← Http.request s.server.port "GET" "/" (hostHeaders s) (ms := 1000); pure false)
      catch _ => pure true)))
  -- the play league's games against engines that hang and crash: the house agent answers
  let s ← Play.create { playCfg "play" 2 with seed := 11 } #[← shEngine "hang", ← shEngine "crash"]
  let run ← IO.asTask (prio := .dedicated) s.run
  let b ← browse s
  let summary ← IO.ofExcept (← IO.wait run)
  check "play: failing engines do not hold up the table" (b.ends == 2 && b.bye && b.errors.isEmpty)
    s!"{b.ends} {b.errors}"
  check "play: their answers are the house agent's" (summary.invalid > 0)
  check "play: and the page is told" (b.msgs.any (str? · "type" == some "notice"))
  check "play: only card play in the play league" (b.msgs.all fun j =>
    !#["bid", "hold", "hand_game", "discard", "declare"].contains ((str? j "type").getD "") || (nat? j "id").isNone)
  -- quitting an endless session
  let s ← Play.create (playCfg "full" 0) #[.builtin "house agent" AI.houseAgent, .builtin "house agent" AI.houseAgent]
  let run ← IO.asTask (prio := .dedicated) s.run
  let b ← browse s (quitAfter := some 1)
  let summary ← IO.ofExcept (← IO.wait run)
  check "play: quit ends the session" (b.bye && summary.deals ≥ 1 && summary.deals ≤ 2 && b.errors.isEmpty)
    s!"{summary.deals} {b.errors}"
  let solver : Hello := { protocol := 1, name := "solver", capabilities := #["solve"], games := #["suit"]
                          patterns := #[] }
  let sub ← Submission.new { run := "true", dir := "." } playLimits (← Stats.new)
  check "play: engines are refused that cannot play"
    (match Engine.check (.submission "solver" sub solver) "full" with
      | .error _ => true | .ok _ => false)

end Play

section RuleSets
open Skat.RuleSet
open Lean (Json)

def parse! (t : String) : RuleSet := (parse t).toOption.getD {}

def parseErr (t : String) : String := match parse t with
  | .error e => e
  | .ok _ => ""

/-- A play view: `seat` to play with `hand`, the trick so far led by `leader`. -/
def ruleView (seat declarer leader : Nat) (kind : GameKind) (hand : String) (trick : String := "")
    (tricks : Array Trick := #[]) (skat : Option CardSet := none) : PlayView :=
  { seat := seatOf seat, hand := cards! hand, declarer := seatOf declarer, contract := { kind }, bid := 18
    tricks, trick := { leader := seatOf leader, cards := if trick.isEmpty then #[] else ((trick.splitOn " ").map card!).toArray }
    skat, openHand := none, auction := #v[0, 0, 0] }

/-- A card set in context `x`, within a generous budget. -/
def setOf (x : RuleSet.Ctx) (e : SetE) : CardSet :=
  match (x.set e).run 1000 with
  | .ok c _ => c
  | .error _ _ => ∅

def playWith (rules : String) (v : PlayView) : Card :=
  match (parse! rules).play with
  | some l => (playCard l v).1
  | none => default

def testRuleSets : TestM Unit := do
  -- the examples: they parse, read back from their canonical text, and keep their bits
  let expected : List (String × Nat × Nat) :=
    [("minimal", 3, 56), ("trump-out", 6, 204), ("classic", 18, 790), ("club-player", 31, 1767)]
  -- the sections each league charges: play the play rules, bidding game, hand and discard, full all
  let leagueBits : List (String × Nat × Nat × Nat) :=
    [("minimal", (7, 47, 56)), ("trump-out", (130, 72, 204)), ("classic", (315, 473, 790)), ("club-player", (838, 927, 1767))]
  for (f, n, bits) in expected do
    let text ← IO.FS.readFile s!"rules/{f}.skr"
    match parse text with
    | .error e => check s!"rules: {f} parses" false e
    | .ok rs =>
      check s!"rules: {f} reads back from its canonical text" ((parse rs.render).toOption == some rs)
      check s!"rules: {f} has {n} rules" (rs.ruleCount == n) s!"{rs.ruleCount}"
      check s!"rules: {f} is {bits} bits" (rs.bits == bits) s!"{rs.bits}"
      let lb := (rs.leagueBits "play", rs.leagueBits "bidding", rs.leagueBits "full")
      check s!"rules: {f} per league (play, bidding, full)" (lb == ((leagueBits.lookup f).getD (0, 0, 0))) s!"{lb}"
      let code := rs.encode
      check s!"rules: the code word of {f} has its bits" (code.size == bits) s!"{code.size}"
      check s!"rules: {f} reads back from its code word" (RuleSet.decode code == some rs)
      check s!"rules: a part of the code word of {f} is none" (RuleSet.decode code.pop == none)
      check s!"rules: more than the code word of {f} is none" (RuleSet.decode (code.push false) == none)
      check s!"rules: {f} has an author" ((metadata text).lookup "author" == some "Skat leaderboard")
  -- the code, by hand: 4 section bits, then per rule a bit and its parts
  check "rules: bits of the smallest play rules" ((parse! "(play (default legal))").bits == 4 + 1 + 6)
  check "rules: bits of a game rule" ((parse! "(game (when forehand pass) (default grand))").bits == 4 + (1 + 5 + 3) + (1 + 3))
  check "rules: bits of numbers and arities"
    ((parse! "(play (when (and leading last (> tricks 6)) legal) (default hand))").bits ==
      4 + (1 + (5 + 2 + 5 + 5 + (5 + 4 + (4 + 5))) + 6) + (1 + 6))
  check "rules: bits do not depend on spaces and comments"
    ((parse! "; x\n(play\n  (default   legal)) ; y").bits == (parse! "(play (default legal))").bits)
  check "rules: Elias gamma" (natBits 0 == 1 && natBits 1 == 3 && natBits 2 == 3 && natBits 3 == 5 && natBits 6 == 5)
  check "rules: symbol classes" (setBits == 6 && numBits == 4 && condBits == 5 && gameBits == 3 && handBits == 1)
  -- parse errors name the place
  check "rules: unclosed" ((parseErr "(play\n  (default legal)").startsWith "1:1:") (parseErr "(play\n  (default legal)")
  check "rules: unknown set" ((parseErr "(play\n  (default spades-and-hearts))").startsWith "2:12:")
    (parseErr "(play\n  (default spades-and-hearts))")
  check "rules: a default is needed" (parseErr "(play (when leading legal))" != "")
  check "rules: nothing after the default" (parseErr "(play (default legal) (when leading legal))" != "")
  check "rules: sections in order" (parseErr "(play (default legal)) (game (default pass))" != "")
  check "rules: sections once" (parseErr "(play (default legal)) (play (default legal))" != "")
  check "rules: and needs two" (parseErr "(play (when (and leading) legal) (default legal))" != "")
  check "rules: hand needs game" (parseErr "(hand (default hand)) (play (default legal))" != "")
  check "rules: no leading zeros" (parseErr "(play (when (> tricks 07) legal) (default legal))" != "")
  check "rules: game actions" (parseErr "(game (default legal))" != "")
  check "rules: unexpected character" (parseErr "(play (default \"legal\"))" != "")
  -- the bounds of a rule file
  let lim : Limits := { maxBytes := 100, maxNodes := 20, maxDepth := 4, maxRules := 3 }
  let errWith (t : String) (l : Limits := lim) : String := match parse t l with
    | .error e => e
    | .ok _ => ""
  let hasSub (s t : String) : Bool := (s.splitOn t).length > 1
  check "rules: within the bounds" ((parse "(play (when leading legal) (default hand))" lim).toOption.isSome)
  check "rules: too many bytes" (hasSub (errWith ("(play (default legal))" ++ "".pushn ' ' 100)) "at most 100")
    (errWith ("(play (default legal))" ++ "".pushn ' ' 100))
  check "rules: too many nodes" (hasSub (errWith "(play (when leading legal) (when last legal) (default legal))" { lim with maxNodes := 10 }) "more than 10 nodes")
  check "rules: too deep" (hasSub (errWith "(play (when (not (not (not leading))) legal) (default legal))") "1:23: lists nested more than 4 deep")
  check "rules: too many rules" (hasSub (errWith "(play (when leading legal) (when last legal) (when leading legal) (default legal))") "4 rules, at most 3")
  -- the default bounds: a million open lists are refused at the 25th, not on the stack
  let deep := "".pushn '(' 1000000
  check "rules: deep nesting is refused early" (hasSub (errWith deep { maxBytes := 2000000 }) "1:25: lists nested more than 24 deep")
    (errWith deep { maxBytes := 2000000 })
  let many := "(play " ++ String.join (List.replicate 300 "(when leading legal) ") ++ "(default legal))"
  check "rules: at most 256 rules by default" (hasSub (errWith many {}) "301 rules") (errWith many {})
  let wide := "(play (default (or " ++ String.join (List.replicate 5000 "legal ") ++ ")))"
  check "rules: at most 5000 nodes by default" (hasSub (errWith wide {}) "nodes") (errWith wide {})
  check "rules: at most 64 KiB by default" (hasSub (errWith ("(play (default legal))" ++ "".pushn ';' 70000) {}) "at most 65536")
  -- a file over the bound is refused before it is read
  IO.FS.createDirAll ".lake/test-rules"
  IO.FS.writeFile ".lake/test-rules/big.skr" ("(play (default legal))\n" ++ "".pushn ';' 70000)
  let loaded ← (League.loadRuleFile ".lake/test-rules/big.skr" |>.map (fun _ => "")).toBaseIO
  check "rules: a large file is not loaded"
    (match loaded with | .error e => hasSub (toString e) "big.skr: the file has 70023 bytes" | .ok _ => false)
    (match loaded with | .error e => toString e | .ok _ => "loaded")
  -- the step budget of a decision: out of steps, the lowest legal card and a report
  let classic := parse! (← IO.FS.readFile "rules/classic.skr")
  let vLead := ruleView 0 0 0 (.suit .clubs) "CJ SJ CA S10 S9 HA"
  let (cFull, outFull) := playCard classic.play.get! vLead
  let (cOut, outOut) := playCard classic.play.get! vLead (steps := 3)
  check "rules: the examples decide within the budget" (!outFull && cFull != card! "S9")
  check "rules: out of steps: the lowest legal card" (outOut && cOut == card! "S9") s!"{repr cOut}"
  check "rules: out of steps in the auction: pass" ((wantsBid classic.game.get! (cards! "CJ SJ HJ DJ CA C10 CK SA HA DA") 18 false 3) == (false, true))
  -- whole deals out of steps: legal, every exhausted decision reported
  let reports ← IO.mkRef (0 : Nat)
  let mkOut : IO (Vector Agent 3) := do
    let simple ← AI.simpleAgent "simple" .firstLegal 1
    let a ← agent "classic" classic simple 4 (fun _ => reports.modify (· + 1))
    return #v[a, a, a]
  let rOut ← playDeal (← mkOut) (Deal.random (Rng.ofSeed 5)).1
  check "rules: a deal out of steps is played" (rOut.result.isSome || rOut.declarer.isNone)
  check "rules: exhausted decisions are reported" ((← reports.get) > 0)
  -- in a league: as invalid answers
  let tallyX ← League.Tally.new
  -- (larger than any rule file may be: those never run out of steps)
  let huge : RuleSet := { play := some { default := .union (List.replicate (defaultSteps + 1) (.atom .legal)) } }
  let fx := League.rulesFactory "x" huge (← League.Stats.new) tallyX false true
  let houseX ← fx 1
  let _ ← houseX.play (ruleView 1 0 0 (.suit .clubs) "SA S10 H7 CJ" "S7")
  check "rules: out of steps in a league is an invalid answer" ((← tallyX.invalid.get).size == 1)
  -- the largest rule file within the bounds decides within the budget
  let wideOk := "(play (default (or " ++ String.join (List.replicate 4990 "legal ") ++ ")))"
  match parse wideOk with
  | .error e => check "rules: a file at the bound of nodes parses" false e
  | .ok rs =>
    let (_, outWide) := playCard rs.play.get! (ruleView 1 0 0 (.suit .clubs) "SA S10 H7 CJ" "S7")
    check "rules: a file at the bound of nodes never runs out of steps" (!outWide)
  -- a hand game decision out of steps in both its steps is one exhausted decision
  let handReports ← IO.mkRef (0 : Nat)
  let simpleH ← AI.simpleAgent "simple" .firstLegal 1
  let aH ← agent "h" (parse! "(game (when forehand grand) (default grand)) (hand (when forehand hand) (default hand))")
    simpleH 0 (fun _ => handReports.modify (· + 1))
  let vH : AuctionView := { seat := 0, hand := cards! "CJ SJ HJ DJ CA C10 CK SA HA DA", history := #v[0, 0, 0] }
  let _ ← aH.playHand vH 18
  check "rules: a hand game decision out of steps counts once" ((← handReports.get) == 1) s!"{← handReports.get}"
  let discardReports ← IO.mkRef (0 : Nat)
  let aD ← agent "d" (parse! "(game (when forehand grand) (default grand)) (discard (when forehand hand) (default hand))")
    simpleH 0 (fun _ => discardReports.modify (· + 1))
  let _ ← aD.discard vH (vH.hand ∪ cards! "S7 H7") 18
  check "rules: a discard out of steps counts once" ((← discardReports.get) == 1) s!"{← discardReports.get}"
  -- hidden information: a defender sees no skat, and its points are those of the tricks
  let t1 : Trick := { leader := seatOf 0, cards := #[card! "SA", card! "S10", card! "SK"] }
  let t2 : Trick := { leader := seatOf 1, cards := #[card! "HK", card! "H8", card! "H9"] }
  let skat := cards! "D10 DA"
  let decl := playCtx (ruleView 0 0 0 (.suit .clubs) "CJ H7" (tricks := #[t1, t2]) (skat := some skat))
  let defn := playCtx (ruleView 1 0 0 (.suit .clubs) "HA H10" (tricks := #[t1, t2]))
  check "rules: the declarer knows the skat" (decl.skat == skat && (decl.out ∩ skat).isEmpty)
  check "rules: a defender sees an empty skat" (defn.skat == ∅ && skat.subset defn.out)
  check "rules: the declarer's points include the skat" (decl.myPoints == 25 + 21 && decl.theirPoints == 4)
    s!"{decl.myPoints} {decl.theirPoints}"
  check "rules: a defender's points exclude the skat" (defn.myPoints == 4 && defn.theirPoints == 25)
    s!"{defn.myPoints} {defn.theirPoints}"
  -- and in a whole deal: no defender's view has the skat
  let leaks ← IO.mkRef (0 : Nat)
  let deal5 := (Deal.random (Rng.ofSeed 5)).1
  let mkSpy : IO (Vector Agent 3) := do
    let simple ← AI.simpleAgent "simple" .firstLegal 1
    let a ← agent "classic" classic simple
    let spy : Agent := { a with play := fun v => do
      let x := playCtx v
      if v.seat != v.declarer && (!x.skat.isEmpty || !(deal5.skat.subset (x.out ∪ x.played))) then
        leaks.modify (· + 1)
      a.play v }
    return #v[spy, spy, spy]
  let rSpy ← playDeal (← mkSpy) deal5
  check "rules: defenders never see the skat" (rSpy.declarer.isSome && (← leaks.get) == 0)
  -- the interpreter: the first rule that holds and names a legal card
  let v := ruleView 1 0 0 (.suit .clubs) "SA S10 H7 CJ" "S7"
  check "rules: must follow suit" (playWith "(play (default (lowest legal)))" v == card! "S10")
  check "rules: an illegal card falls through"
    (playWith "(play (when leading legal) (when (any hand) (highest hand)) (default (richest legal)))" v == card! "SA")
  check "rules: the last resort is the lowest legal card" (playWith "(play (default (highest hand)))" v == card! "S10")
  check "rules: an empty set falls through"
    (playWith "(play (when (not leading) (and legal trumps)) (default (poorest legal)))" v == card! "S10")
  check "rules: beats" (playWith "(play (default (and legal beats)))" v == card! "S10")
  -- Schmieren: partner (seat 2) leads and wins, declarer (seat 0) has played
  let schmier := "(play (when (and partner-winning (not declarer-to-play)) (richest (minus legal jacks))) (default (poorest legal)))"
  let v2 := ruleView 1 0 2 (.suit .clubs) "SA S10 S8 CJ" "SK S7"
  check "rules: Schmieren" (playWith schmier v2 == card! "SA")
  let v3 := ruleView 1 2 0 (.suit .clubs) "SA S10 S8 CJ" "SK"
  check "rules: no Schmieren before the declarer" (playWith schmier v3 == card! "S8")
  check "rules: declarer-to-play" ((playCtx v3).declarerToPlay && !(playCtx v2).declarerToPlay)
  check "rules: partner-winning" ((playCtx v2).partnerWinning && (playCtx v3).partnerWinning
    && !(playCtx (ruleView 1 0 2 (.suit .clubs) "SA S10 S8 CJ" "S7 SK")).partnerWinning)
  -- masters: the ace of spades is master; the ten only when the ace is gone
  let x := playCtx (ruleView 0 0 0 (.suit .clubs) "SA S10 CJ")
  check "rules: masters" (x.masters.contains (card! "SA") && x.masters.contains (card! "S10")
    && x.masters.contains (card! "CJ") && !x.masters.contains (card! "HK"))
  let y := playCtx (ruleView 0 0 0 (.suit .clubs) "S10 S9 HA")
  check "rules: not masters" (!y.masters.contains (card! "S10") && y.masters.contains (card! "HA"))
  check "rules: long suit" (y.longSuit == (CardSet.ofSuit .spades).erase (card! "SJ") && (setOf y (.pick .longest (.atom .hand)) == cards! "S10 S9"))
  check "rules: plain suits without trumps" (x.suits[3] == ∅ && x.trumps.contains (card! "SJ"))
  -- bidding: the long suit game while its value reaches the bid
  let g := (parse! "(game (when (>= (count (and hand trumps)) 6) long-suit) (default pass))").game.get!
  let hand := cards! "CJ SJ HA H10 HK HQ H9 S7 D7 D8"
  -- hearts with 2 matadors: 10 × (2 + 1) = 30
  check "rules: bids up to the value of the game" ((wantsBid g hand 30 false).1 && !(wantsBid g hand 33 false).1)
  check "rules: passes without the trumps" (!(wantsBid g (cards! "CJ HA H10 HK HQ S7 S8 D7 D8 D9") 18 false).1)
  check "rules: declares the long suit" ((declareGame g hand 30 false false).1 == { kind := .suit .hearts })
  check "rules: the last resort declaration" ((declareGame g hand 48 false false).1 == { kind := .suit .hearts })
  let twelve := hand ∪ cards! "C7 S8"
  let (d, _) := discardTwo (parse! "(game (default hearts)) (discard (default (poorest (minus hand trumps))))").discard
    { kind := .suit .hearts } twelve 18 false (cards! "C7 S8")
  check "rules: two cards to discard, no trump" (d.size == 2 && d.subset twelve && (d ∩ (Rules.of (.suit .hearts)).trumps).isEmpty)
  -- whole deals: legal, and deterministic
  let rs := parse! (← IO.FS.readFile "rules/classic.skr")
  let deal := (Deal.random (Rng.ofSeed 5)).1
  let mk : IO (Vector Agent 3) := do
    let simple ← AI.simpleAgent "simple" .firstLegal 1
    return #v[← agent "classic" rs simple, ← agent "classic" rs simple, ← agent "classic" rs simple]
  let r1 ← playDeal (← mk) deal
  let r2 ← playDeal (← mk) deal
  check "rules: a deal of three rule sets" (r1.result.isSome || r1.declarer.isNone)
  check "rules: deterministic" (r1.bid == r2.bid && r1.declarer == r2.declarer &&
    (r1.tricks.map (·.cards)) == (r2.tricks.map (·.cards)))
  -- in the leagues: the handshake it stands for, the registry and the complexity of a league
  let h := League.rulesHello "x" (parse! "(play (default legal))")
  check "rules: play only" (h.capabilities == #["play"] && h.supports { kind := .null, hand := true })
  check "rules: bidding and play" ((League.rulesHello "x" rs).capabilities == #["bidding", "play"])
  let sha := "0123456789abcdef0123456789abcdef01234567"
  let reg := s!"[[submission]]\nname = \"r\"\nkind = \"rules\"\npath = \"rules/x.skr\"\n\n" ++
    s!"[[submission]]\nname = \"s\"\nkind = \"rules\"\nrepo = \"https://github.com/o/r\"\nrev = \"{sha}\"\nfile = \"a/b.skr\"\n"
  match League.parseRegistry reg with
  | .error e => check "rules: registry" false e
  | .ok es => check "rules: registry" (es.size == 2 && es[0]!.rules == some "rules/x.skr" && es[1]!.rules == some "a/b.skr")
  let bad (r : String) := (League.parseRegistry s!"[[submission]]\nname = \"a\"\n{r}").toOption.isNone
  check "rules: a repository rule set needs its file" (bad s!"kind = \"rules\"\nrepo = \"https://github.com/o/r\"\nrev = \"{sha}\"")
  check "rules: the file stays inside" (bad s!"kind = \"rules\"\nrepo = \"https://github.com/o/r\"\nrev = \"{sha}\"\nfile = \"../x\"")
  check "rules: file only for rule sets" (bad s!"repo = \"https://github.com/o/r\"\nrev = \"{sha}\"\nfile = \"x\"")
  check "rules: known kinds" (bad "kind = \"model\"\npath = \"x\"")
  -- a league: house 0, an engine of 8 × 100 bits at 5, rule sets of 50 bits at -10, 60 at 3 and 70 at -1
  let rated (n : String) (r : Float) : Json := Json.mkObj [("name", Json.str n), ("rating", Lean.toJson r),
    ("ci_low", Lean.toJson (r - 2.0)), ("ci_high", Lean.toJson (r + 2.0))]
  let pair (a b : String) (m : Float) : Json := Json.mkObj [("a", Json.str a), ("b", Json.str b),
    ("mean", Lean.toJson m), ("stderr", Lean.toJson (1.0 : Float)), ("ci_low", Lean.toJson (m - 2.0)),
    ("ci_high", Lean.toJson (m + 2.0))]
  let lg := Json.mkObj [("ratings", Json.arr #[rated "house agent" 0.0, rated "e" 5.0, rated "a" (-10.0),
      rated "b" 3.0, rated "c" (-1.0)]),
    ("pairs", Json.arr #[pair "e" "house agent" 5.0, pair "a" "e" (-15.0), pair "e" "b" 2.0, pair "c" "e" (-6.0)])]
  let sub (n : String) (bits : Option Nat) (gz : Nat) (files : Nat := 1) : Json := Json.mkObj ([("name", Json.str n),
    ("code", Json.mkObj [("gzip_bytes", Lean.toJson gz), ("files", Lean.toJson files)])] ++
    (match bits with
     | some b => [("kind", Json.str "rules"), ("complexity", Json.mkObj [("bits", Lean.toJson (b + 1000)),
         ("league_bits", Json.mkObj [("play", Lean.toJson b)])])]
     | none => []))
  let cx := League.Complexity.json "play" lg #[sub "e" none 100, sub "a" (some 50) 30, sub "b" (some 60) 30, sub "c" (some 70) 30]
  let pts := (match League.Tournament.get cx ["points"] with | .arr xs => xs | _ => #[])
  let ptOf (n : String) := (pts.find? (League.Tournament.get · ["name"] == Json.str n)).getD .null
  check "rules: the best engine" (League.Tournament.get cx ["best_engine"] == Json.str "e")
  check "rules: engines at 8 × gzip bytes" (League.Tournament.floatOf (League.Tournament.get (ptOf "e") ["bits"]) == 800.0
    && League.Tournament.get (ptOf "e") ["exact"] == .bool false && League.Tournament.get (ptOf "a") ["exact"] == .bool true)
  check "rules: the difference to the best engine, either way round"
    (League.Tournament.floatOf (League.Tournament.get (ptOf "a") ["vs_best", "mean"]) == -15.0
      && League.Tournament.floatOf (League.Tournament.get (ptOf "b") ["vs_best", "mean"]) == -2.0
      && League.Tournament.floatOf (League.Tournament.get (ptOf "b") ["vs_best", "ci_high"]) == 0.0
      && League.Tournament.get (ptOf "e") ["vs_best"] == .null)
  let front (k : String) := pts.filterMap fun p => if League.Tournament.get p [k] == .bool true then some (League.Tournament.strOf (League.Tournament.get p ["name"])) else none
  check "rules: the bits of the league" (League.Tournament.floatOf (League.Tournament.get (ptOf "a") ["bits"]) == 50.0)
  check "rules: no frontier across kinds" (pts.all (League.Tournament.get · ["pareto"] == .null))
  -- a league without league_bits (older results) has the total; an engine without code files no bits
  let cx2 := League.Complexity.json "bidding" lg #[sub "e" none 100 0, sub "a" (some 50) 30, sub "b" (some 60) 30, sub "c" (some 70) 30]
  let pts2 := (match League.Tournament.get cx2 ["points"] with | .arr xs => xs | _ => #[])
  let pt2 (n : String) := (pts2.find? (League.Tournament.get · ["name"] == Json.str n)).getD .null
  check "rules: the total bits without league bits" (League.Tournament.floatOf (League.Tournament.get (pt2 "a") ["bits"]) == 1050.0)
  check "rules: no gzip bits without code files" (League.Tournament.get (pt2 "e") ["bits"] == .null)
  check "rules: the frontier of the rule sets" (front "pareto_rules" == #["a", "b"]) s!"{front "pareto_rules"}"
  -- a job of the play league with a rule set: interpreted, timed
  let stats ← League.Stats.new
  let sub ← League.Submission.new { run := "", dir := "." } {} stats
  let tally ← League.Tally.new
  let e : League.Tournament.Entrant :=
    { name := "classic", hello := League.rulesHello "classic" rs, rules := some rs, sub := sub, tallies := #[("play", tally)] }
  let s : League.Tournament.Settings := { leagues := #["play"], games := #["suit"], deals := #[("play", 1)], seed := 2, chunk := 1 }
  let js := League.Tournament.jobs s #[(e.name, e.hello)]
  check "rules: a rule set gets jobs" (js.size == 1) s!"{js.size}"
  let outs ← League.Tournament.runLeague s "play" js #[e] 1
  check "rules: the job is played" (outs.size == 1 && outs[0]!.deals.size == 1 && outs[0]!.deals[0]!.games.size == 6)
  let times ← stats.times.get
  check "rules: its decisions are timed" (!times.isEmpty && times.all (·.1 == "play"))

end RuleSets

section Distillation
open Skat.RuleSet Skat.RuleSet.Distill

/-- The decisions of rule set `rs` on `deals` duplicate deals against simple agents. -/
def collectRules (rs : RuleSet) (deals seed : Nat) (bidding play : Bool) (parallel : Nat := 1) :
    IO League.Distill.Log := do
  let log ← League.Distill.Log.new
  let mk : AgentFactory := fun s => do RuleSet.agent "x" rs (← AI.simpleAgent "simple" .firstLegal s)
  let _ ← runArena (League.Distill.record log bidding play 4 mk) (fun s => AI.simpleAgent "simple" .firstLegal s)
    deals seed parallel
  return log

/-- The agreeing samples of every point of a curve, by the interpreter. -/
def interpreted {α β : Type} [Inhabited α] (p : Problem α) (pts : Array Distill.Point) (samples : Array β)
    (agrees : β → Option (RuleList α) → Bool) : Array Nat :=
  pts.map fun pt => (samples.filter fun x => agrees x (pt.list.map (·.toRules p))).size

def testDistill : TestM Unit := do
  -- sets of rows
  let r := Rows.ofFn 130 (fun i => i % 3 == 0)
  check "distill: Markdown cells are text" (League.Distill.mdEsc "a|b <script>*x*\n`y` [l](u)" ==
    "a\\|b &lt;script&gt;\\*x\\* \\`y\\` \\[l\\](u)")
  check "distill: rows" (r.count == 44 && r.get 129 && !r.get 128 && r.toArray.size == 44
    && (r.and (Rows.ofFn 130 (· < 10))).toArray == #[0, 3, 6, 9]) s!"{r.count}"
  check "distill: all rows" ((Rows.ofFn 200 fun _ => true).count == 200)
  -- a tree as a rule list: the yes side first, the last leaf the default
  let nodes : Array Node := #[.split 0 1 2, .leaf 3, .split 1 3 4, .leaf 5, .leaf 6]
  check "distill: a tree as a rule list" (treeList nodes == { rules := #[(#[0], 3), (#[1], 5)], default := 6 })
    s!"{repr (treeList nodes)}"
  check "distill: a deeper tree" (treeList #[.split 0 1 2, .split 1 3 4, .leaf 0, .leaf 1, .leaf 2] ==
    { rules := #[(#[0, 1], 1), (#[0], 2)], default := 0 })
  -- the vocabulary of the imitation is the rule language's, and parses back from its text
  let conds := playConds ++ gameConds ++ handConds ++ discardConds
  check "distill: conditions are rule language" (conds.all fun c =>
    (parse s!"(play (when {c.render} legal) (default legal))").toOption.any (·.play == some { rules := #[(c, .atom .legal)], default := .atom .legal }))
  check "distill: actions are rule language" ((playActions ++ discardActions).all fun a =>
    (parse s!"(play (default {a.render}))").toOption.any (·.play == some { default := a }))
  -- a synthetic engine: a rule set the vocabulary can express
  let rs := parse! ("(game (when (>= (count (and hand jacks)) 2) grand) (when (>= (count (and hand trumps)) 5) long-suit) (default pass))\n" ++
    "(discard (default (poorest (minus hand trumps))))\n" ++
    "(play (when declarer (highest legal)) (when last (richest (and legal beats))) (default (poorest legal)))")
  let log ← collectRules rs 40 3 true true
  let cfg : Distill.Config := {}
  let plays := League.Distill.sorted (← log.play.get) 4000
  let pp := playProblem plays
  let pc := curve pp cfg false
  check "distill: play decisions collected" (plays.size > 500 && (plays.filter (·.heldOut)).size > 100) s!"{plays.size}"
  check "distill: rows and interpreter agree (play)"
    (pc.map (fun pt => pt.agreeing.all) == interpreted pp pc plays PlaySample.agrees)
  let own := rs.play.get!.bits SetE.bits
  match atLevel pp pc 1.0 with
  | some (pt, true) =>
    check "distill: the play rules are found again, with their bits" (pt.bits == own)
      s!"{pt.bits} bits, the rule set {own}"
  | _ => check "distill: the play rules are imitated exactly" false s!"{pc.map (·.agreement pp)}"
  let games := League.Distill.sorted (← log.game.get) 4000
  let gp := gameProblem games
  let gc := curve gp cfg false
  check "distill: bids and declarations collected" (games.any (·.auction) && games.any (!·.auction)) s!"{games.size}"
  check "distill: rows and interpreter agree (game)"
    (gc.map (fun pt => pt.agreeing.all) == interpreted gp gc games GameSample.agrees)
  let ownGame := rs.game.get!.bits fun _ => gameBits
  match atLevel gp gc 1.0 with
  | some (pt, true) =>
    check "distill: the game rules are found again, with their bits" (pt.bits == ownGame)
      s!"{pt.bits} bits, the rule set {ownGame}"
  | _ => check "distill: the game rules are imitated exactly" false s!"{gc.map (·.agreement gp)}"
  let discards := League.Distill.sorted (← log.discard.get) 4000
  let dp := discardProblem rs.game discards
  let dc := curve dp cfg true
  check "distill: discards collected" (discards.size > 5) s!"{discards.size}"
  check "distill: rows and interpreter agree (discard)"
    (dc.map (fun pt => pt.agreeing.all) == interpreted dp dc discards (DiscardSample.agrees rs.game))
  check "distill: the discard is imitated" ((atLevel dp dc 1.0).any (·.2))
  let hands := League.Distill.sorted (← log.hand.get) 4000
  let hp := handProblem rs.game hands
  let hc := curve hp cfg true
  check "distill: rows and interpreter agree (hand)"
    (hc.map (fun pt => pt.agreeing.all) == interpreted hp hc hands (HandSample.agrees rs.game))
  check "distill: no hand rules: none needed" ((atLevel hp hc 1.0).any fun (pt, ok) => ok && pt.bits == 0)
  -- no skat information in the hand game: an engine that declares grand after picking up a jack
  -- in the skat, and plays a hand game exactly when its game on the ten cards is grand
  let rsH := parse! ("(game (when (any (and skat jacks)) grand) (when (>= (count (and hand jacks)) 2) grand) " ++
    "(when (>= (count (and hand trumps)) 5) long-suit) (default pass))\n(hand (when grand-game hand) (default pickup))")
  let logH ← collectRules rsH 60 5 true false
  let handsH := League.Distill.sorted (← logH.hand.get) 4000
  let declH := (League.Distill.sorted (← logH.game.get) 4000).filter (!·.auction)
  check "distill: hand games with and without a grand from the skat" (handsH.any (·.plays) && handsH.any (!·.plays)
    && declH.any fun d => !d.hand && d.kind == .grand && (declareGame rsH.game.get! (d.cards.diff d.skat) d.bid true d.forehand).1.kind != .grand)
    s!"{handsH.size} hand decisions"
  check "distill: the hand rules see the game of the ten cards" (handsH.all fun h =>
    (handGame rsH.game h) == (declareGame rsH.game.get! h.cards h.bid true h.forehand).1)
  let hpH := handProblem rsH.game handsH
  let hcH := curve hpH cfg true
  check "distill: a hand rule on the game of the ten cards is found again" ((atLevel hpH hcH 1.0).any (·.2))
    s!"{hcH.map (·.agreement hpH)}"
  check "distill: rows and interpreter agree (hand, a game from the skat)"
    (hcH.map (fun pt => pt.agreeing.all) == interpreted hpH hcH handsH (HandSample.agrees rsH.game))
  -- and with the agent of the rule set itself, which sees nothing but the ten cards
  let simpleA ← AI.simpleAgent "simple" .firstLegal 1
  let mut byAgent : Array Nat := #[]
  for pt in hcH do
    let a ← RuleSet.agent "h" { game := rsH.game, hand := pt.list.map (·.toRules hpH) } simpleA
    let mut n := 0
    for h in handsH do
      let v : AuctionView := { seat := if h.forehand then 0 else 1, hand := h.cards, history := #v[0, 0, 0] }
      if (← a.playHand v h.bid) == h.plays then n := n + 1
    byAgent := byAgent.push n
  check "distill: rows and the rule agent agree (hand)"
    (hcH.map (fun pt => pt.agreeing.all) == byAgent) s!"{byAgent}"
  -- the held-out deals: every fourth, every other of those for the test, the rest validate
  let splits := (List.range 16).map fun d => League.Distill.heldOutOf 4 (7 * d + 3)
  check "distill: validation and test deals" (splits == (List.range 16).map fun d =>
    (d % 4 == 3, d % 8 == 7))
  let np := sizes pp
  check "distill: decisions to validate and to test" (np.valid.all (· > 0) && np.test.all (· > 0)) s!"{repr np}"
  check "distill: the agreement of a point is that of the validation"
    (pc.all fun pt => pt.agreement pp == agreementOf pp pt.agreeing .valid && pt.testAgreement pp == agreementOf pp pt.agreeing .test)
  let (lo, hi) := wilson 45 50
  check "distill: a Wilson interval" (lo > 0.78 && lo < 0.79 && hi > 0.95 && hi < 0.96) s!"{lo} {hi}"
  -- pruning the game rules never lowers the weaker of bids and declarations
  check "distill: pruning keeps the weaker kind" ((grow gp cfg).all fun nodes =>
    let l0 := treeList nodes
    weakestTrainShare gp (score gp (decisions gp (prune gp l0))) + 1.0e-9 ≥ weakestTrainShare gp (score gp (decisions gp l0))
      && (score gp (decisions gp (prune gp l0))).total ≥ (score gp (decisions gp l0)).total)
  -- the bits of a point are those of its rule list
  check "distill: bits of a point" (pc.all fun pt => pt.list.all fun l => (l.toRules pp).bits SetE.bits == pt.bits)
  -- deterministic: the same decisions with deals played in parallel
  let log3 ← collectRules rs 40 3 true true (parallel := 3)
  let plays3 := League.Distill.sorted (← log3.play.get) 4000
  check "distill: the same decisions in parallel" (plays3.map (·.card) == plays.map (·.card)
    && plays3.map (·.heldOut) == plays.map (·.heldOut))
  check "distill: the same curve in parallel" ((curve (playProblem plays3) cfg false).map (·.bits) == pc.map (·.bits))
  -- a whole league: the rule sets parse back, with the bits reported
  let stats ← League.Stats.new
  let e : League.Distill.Engine :=
    { name := "x", kind := "rules", hello := League.rulesHello "x" rs, stats
      factory := fun tally b p => League.rulesFactory "x" rs stats tally b p }
  let written ← IO.mkRef (0 : Nat)
  let j ← League.Distill.distill e { leagues := #["play"], games := #["suit"], deals := #[("play", 1)], play := false }
    (fun _ _ _ _ => written.modify (· + 1))
  let lv := (j.getObjValD "leagues").getObjValD "play" |>.getObjValD "levels" |>.getObjValD "90"
  let text := (lv.getObjValD "text").getStr?.toOption.getD ""
  check "distill: a distilled rule set parses, with its bits" (match parse text with
    | .ok d => some (d.leagueBits "play") == (lv.getObjValD "bits").getNat?.toOption && d.play.isSome && d.game.isNone
    | .error _ => false) text
  check "distill: a rule set per level" ((← written.get) == League.Distill.levels.size)
  check "distill: its source in the header" ((metadata text).lookup "author" == some "distilled from x")

end Distillation

section Frontier
open Skat.RuleSet Skat.RuleSet.Distill Skat.RuleSet.Search

/-- The difference of a match without the seconds it took. -/
def withoutSeconds (j : Lean.Json) : Lean.Json :=
  match j with
  | .obj kvs => Lean.Json.mkObj (kvs.toList.filter (·.1 != "seconds"))
  | j => j

def testFrontier : TestM Unit := do
  -- mutants fit their budget, are rule language and parse back with their bits
  let classics ← #["minimal", "trump-out", "classic", "club-player"].mapM fun n => do
    let (rs, _) ← League.loadRuleFile s!"rules/{n}.skr"
    pure (s!"rules-{n}", rs)
  let v : Vocab := {}
  let mut g := Rng.ofSeed 5
  let mut ok := true
  let mut changed := 0
  let mut bad := ""
  for l in #["play", "bidding", "full"] do
    for (_, rs) in classics do
      let rs := restrictTo rs l
      let budget := rs.leagueBits l + 40
      for _ in [0:60] do
        let (m, g') := mutant v l budget rs g
        g := g'
        let some m := m | continue
        changed := changed + 1
        let back := parse m.render
        if !(fits m l budget) || !(back.toOption.any (· == m)) || back.toOption.any (·.leagueBits l != m.leagueBits l) then
          ok := false
          bad := m.render
  check "frontier: mutants fit the budget and parse back" (ok && changed > 500) s!"{changed} {bad}"
  check "frontier: a budget too small for every mutant" ((mutant v "play" 7 (parse! "(play (default legal))") (Rng.ofSeed 1)).1.isNone)
  -- constants of conditions
  let c : Cond := .and [.cmp .ge (.count (.atom .hand)) (.lit 3), .cmp .lt (.atom .bid) (.lit 40)]
  check "frontier: change a constant" (c.lits == 2 && c.mapLit (· + 1) 1 ==
    .and [.cmp .ge (.count (.atom .hand)) (.lit 3), .cmp .lt (.atom .bid) (.lit 41)])
  check "frontier: shrinks drop one rule or condition" ((shrinks "play"
    (parse! "(play (when (and last declarer) (highest legal)) (default legal))")).map (·.render) ==
    #["(play\n  (default legal))\n", "(play\n  (when declarer (highest legal))\n  (default legal))\n",
      "(play\n  (when last (highest legal))\n  (default legal))\n"])
  -- a synthetic teacher: the decisions of a known small rule set on positions of simple agents
  let target := parse! "(play (when last (richest (and legal beats))) (default (poorest legal)))"
  let log ← collectRules (parse! "(play (default legal))") 12 9 false true
  let ctxs := (League.Distill.sorted (← log.play.get) 4000).map (·.ctx)
  let tl := target.play.get!
  let labelled := ctxs.map fun x =>
    let card := (tl.decide x (x.cardOf x.legal)).getD ((x.lowest x.legal).getD x.legal.min) |>.1
    ({ ctx := x, good := CardSet.single card } : LabelledPlay)
  let agreeScore (rs : RuleSet) : IO Float := pure (playAgreement labelled (rs.play.getD { default := .atom .legal }))
  let tiny := parse! "(play (default (richest legal)))"
  let tinyBits := tiny.leagueBits "play"
  -- the search alone finds the best of the smallest budget: a default
  let tinyLabels := labelled.map fun s =>
    let x := s.ctx
    let card := (tiny.play.get!.decide x (x.cardOf x.legal)).getD x.legal.min |>.1
    { s with good := CardSet.single card }
  let sc ← League.Frontier.cachedScore fun rs => pure #[playAgreement tinyLabels (rs.play.getD { default := .atom .legal })]
  match ← League.Frontier.searchBudget sc v "play" tinyBits #[("start", parse! "(play (default legal))")]
      { generations := 8, children := 4, seed := 3 } with
  | some r => check "frontier: the search finds a known small rule set" (r.best.score == 1.0 && r.best.rs == tiny &&
      r.best.bits == tinyBits) s!"{r.best.rs.render} {r.best.score}"
  | none => check "frontier: the search finds a known small rule set" false
  -- induction against the teacher, then the search: the target's agreement within its bits
  let pp := labelledPlayProblem labelled
  let (_, pts) := League.Frontier.seedPoints pp {} false
  let budget := target.leagueBits "play"
  let seeds := (bestWithin pp pts budget).toList.filterMap (fun pt => pt.list.map fun l => ("induced", ({ play := some (l.toRules pp) } : RuleSet)))
  let sc2 ← League.Frontier.cachedScore fun rs => do return #[← agreeScore rs]
  let params : League.Frontier.SearchParams := { generations := 4, children := 2 }
  let found ← League.Frontier.searchBudget sc2 v "play" budget seeds.toArray params
  let detail := (found.map fun r => s!"{r.best.rs.render} {r.best.score}").getD "none"
  check "frontier: induced from the teacher, within the target's bits"
    (found.any fun r => r.best.score ≥ 0.999 && r.best.bits ≤ budget) detail
  -- the house agent with a memo plays the same games
  let rs := parse! "(play (when last (richest (and legal beats))) (default (poorest legal)))"
  let memo ← AI.HouseMemo.new
  let s : League.Frontier.Settings :=
    { leagues := #["play"], games := #["suit"], deals := #[("play", 1)]
      freshDeals := #[("play", 1)], teacherDeals := #[("play", 1)], budgets := #[("play", #[8, 16])]
      generations := 1, children := 2, parallel := 2 }
  let plain ← (do
    let stats ← League.Stats.new
    let (_, r) ← League.runMatchReport (fun tally b p => League.rulesFactory "x" rs stats tally b p) stats (pure ())
      (League.rulesHello "x" rs) (s.config "play" 1 7) "play" (quiet := true)
    pure r.diffs)
  let cold ← League.Frontier.matchOf memo s "play" rs 1 7
  let warm ← League.Frontier.matchOf memo s "play" rs 1 7
  check "frontier: the house agent's memo changes no game" (plain == cold.diffs && plain == warm.diffs &&
    (← memo.hits.get) > 0) s!"{plain} {cold.diffs} {warm.diffs}"
  -- the rule set of a budget is the best found within it, whichever budget's search found it
  let cand (bits : Nat) (x : Float) : League.Frontier.Candidate := { rs := default, bits, diffs := #[x], origin := "" }
  let sel := League.Frontier.selectWithin #[(8, cand 8 1.0), (16, cand 14 0.5), (32, cand 32 2.0), (64, cand 20 2.0), (128, cand 100 1.0)]
  check "frontier: the selected rule set is the best within the budget" (sel == #[0, 0, 3, 3, 3]) s!"{sel}"
  check "frontier: a budget keeps its own rule set when nothing else fits" (League.Frontier.selectWithin #[(8, cand 8 1.0)] == #[0])
  -- mutants and shrinks scored at the same time are distinct, so the matches played are deterministic
  let r1 := parse! "(play (default legal))"
  let r2 := parse! "(play (default (poorest legal)))"
  check "frontier: duplicates are dropped, the first stays" ((League.Frontier.dedupe #[r1, r2, r1, r2, r1]).map (·.render) == #[r1.render, r2.render])
  let calls ← IO.mkRef 0
  let counted ← League.Frontier.cachedScore fun rs => do
    calls.modify (· + 1)
    pure #[playAgreement tinyLabels (rs.play.getD { default := .atom .legal })]
  let params2 : League.Frontier.SearchParams := { generations := 6, children := 6 }
  let res1 ← League.Frontier.searchBudget counted v "play" tinyBits #[("start", parse! "(play (default legal))")] params2
  let n1 ← calls.get
  check "frontier: every match played is counted once" (res1.any fun r => r.evaluations == n1) s!"{res1.map (·.evaluations)} {n1}"
  -- the chart: a point beaten on the fresh deals by one with fewer bits is greyed, not on the line
  let bj (budget bits : Nat) (m : Float) : Lean.Json := Lean.Json.mkObj [("budget", Lean.toJson budget), ("bits", Lean.toJson bits),
    ("fresh", Lean.Json.mkObj [("mean", Lean.toJson m), ("stderr", Lean.toJson (1.0 : Float))])]
  let synth := Lean.Json.mkObj [("frontier", Lean.Json.mkObj [("leagues", Lean.Json.mkObj [("play", Lean.Json.mkObj [
    ("budgets", Lean.Json.arr #[bj 8 8 (-9.0), bj 16 12 (-5.0), bj 32 30 (-6.0), bj 64 12 (-5.0)])])])])]
  let pts := League.Site.searchedOf synth "play"
  check "frontier: dominated points are marked, repeats are one point"
    (pts.map (·.dominated) == #[false, false, true] && pts.map (·.budget) == #["8", "16", "32"]) s!"{pts.map (·.dominated)} {pts.map (·.budget)}"
  let chart := League.Site.complexityChart "play" (Lean.Json.mkObj []) League.Site.ratingAxis pts
  check "frontier: a dominated point is drawn grey, with a tooltip" (has chart "searched-mark dominated" && has chart "(dominated)")
  check "frontier: the line does not pass through the dominated point" (
    match (chart.splitOn "<polyline class=\"searched\" points=\"")[1]? with
    | some r => ((r.splitOn "\"")[0]!.splitOn " ").length == 2
    | none => false)
  -- a tiny search: deterministic, its rule sets parse with the bits it reports
  let marks := classics.filter (·.1 == "rules-minimal")
  let files ← IO.mkRef (#[] : Array (String × String))
  let a ← League.Frontier.searchLeague (← AI.HouseMemo.new) s "play" marks (write := fun f t => files.modify (·.push (f, t)))
  let b ← League.Frontier.searchLeague (← AI.HouseMemo.new) { s with parallel := 1 } "play" marks
  check "frontier: deterministic" (withoutSeconds a == withoutSeconds b)
  let res := Lean.Json.mkObj [("kind", .str "frontier"), ("leagues", Lean.Json.mkObj [("play", a)])]
  let budgets := (League.Site.get a ["budgets"]).getArr?.toOption.getD #[]
  check "frontier: a rule set per budget" (budgets.size == 2 && (← files.get).map (·.1) == #["play-8.skr", "play-16.skr"])
  check "frontier: the rule sets parse with the bits reported" ((← files.get).all fun (f, t) =>
    (budgets.find? (League.Site.get · ["file"] == .str f)).any fun bj =>
      League.Site.get bj ["text"] == .str t && (parse t).toOption.any fun rs =>
        League.Site.get bj ["bits"] == Lean.toJson (rs.leagueBits "play") &&
          (rs.leagueBits "play").toFloat ≤ (League.Site.num? (League.Site.get bj ["budget"])).getD 0.0)
  let trains := budgets.filterMap fun b => League.Site.num? (League.Site.get b ["train"])
  check "frontier: the training score does not fall with the budget"
    (trains.size == budgets.size && (trains.zip (trains.extract 1 trains.size)).all fun (x, y) => y + 1.0e-9 ≥ x) s!"{trains}"
  check "frontier: the header says where it comes from" ((← files.get).all fun (_, t) =>
    (metadata t).lookup "author" == some "skat-league frontier")
  match League.Frontier.checked res with
  | none => check "frontier: the results pass the check" false
  | some c =>
    check "frontier: the results pass the check" ((League.Site.get c ["leagues", "play", "budgets"]).getArr?.toOption.map (·.size) == some 2
      && (League.Site.get c ["leagues", "play", "landmarks"]).getArr?.toOption.map (·.size) == some 1)
    -- tampered results: the rule sets that do not have the bits they say, or do not parse, are left out
    let tamper (f : Lean.Json → Lean.Json) : Lean.Json :=
      res.setObjVal! "leagues" (Lean.Json.mkObj [("play", a.setObjVal! "budgets" (Lean.Json.arr (budgets.map f)))])
    let kept (j : Lean.Json) : Nat :=
      ((League.Frontier.checked j).map fun c => ((League.Site.get c ["leagues", "play", "budgets"]).getArr?.toOption.getD #[]).size).getD 99
    check "frontier: wrong bits are left out" (kept (tamper fun b => b.setObjVal! "bits" (Lean.toJson (3 : Nat))) == 0)
    check "frontier: a rule set over its budget is left out" (kept (tamper fun b => b.setObjVal! "budget" (Lean.toJson (1 : Nat))) == 0)
    check "frontier: text that does not parse is left out" (kept (tamper fun b => b.setObjVal! "text" (.str "(play (default nonsense))")) == 0)
    check "frontier: a rule set of another league is left out" (kept (tamper fun b => b.setObjVal! "text" (.str "(game (default pass))")) == 0)
    check "frontier: not results of frontier" ((League.Frontier.checked (res.setObjVal! "kind" (.str "distill"))).isNone)
  -- the site: the searched frontier as a line in the chart of its league, a table, escaped
  match ← (do pure (Lean.Json.parse (← IO.FS.readFile "tests/site/rules/2026-12-30-rules.json")) : IO _) with
  | .error err => check "frontier: site fixture" false err
  | .ok run =>
    let some fr := League.Frontier.checked res | check "frontier: site fixture" false
    let evilText := "; author: <script>alert(7)</script>\n(play (default legal))\n"
    let forged := fr.setObjVal! "leagues" (Lean.Json.mkObj [("play",
      (League.Site.get fr ["leagues", "play"]).setObjVal! "landmarks" (Lean.Json.arr #[Lean.Json.mkObj [
        ("name", .str "<b>evil</b>"), ("bits", Lean.toJson (7 : Nat)),
        ("fresh", Lean.Json.mkObj [("mean", Lean.toJson (1.5 : Float)), ("stderr", Lean.toJson (0.5 : Float)), ("n", Lean.toJson (3 : Nat))])]])
      |>.setObjVal! "budgets" (Lean.Json.arr ((League.Site.arr (League.Site.get fr ["leagues", "play", "budgets"])).map
          (·.setObjVal! "text" (.str evilText)))))])
    let files := League.Site.generate "https://github.com/chrisflav/skat" #[{ file := "r.json", json := run.setObjVal! "frontier" forged }] "<p>M</p>"
    let page (p : String) : String := ((files.find? (·.1 == p)).map (·.2)).getD ""
    let cx := page "complexity.html"
    check "frontier: the searched line in the chart" (has cx "<polyline class=\"searched\"" && has cx "searched frontier (best rule set")
    check "frontier: the table on the league page" (has (page "leagues/play.html") "Searched frontier" &&
      has (page "leagues/play.html") "class=\"searched-mark\"")
    check "frontier: no line in a league without one" (!has (page "leagues/bidding.html") "class=\"searched\"")
    check "frontier: the site escapes the frontier" (!(files.any fun (_, t) => has t "<script>alert(7)" || has t "<b>evil</b>") &&
      has cx "&lt;script&gt;alert(7)")
  check "frontier: Markdown" (((League.Frontier.markdown res).splitOn "| ≤ 8 |").length == 2)

end Frontier

def main : IO UInt32 := do
  let ((), t) ← (do
    testRules
    testScoring
    testSolver
    testEngine
    testAuction
    testSampler
    testIss
    testFeatures
    testNetworks
    testProtocol
    testRegistry
    testCodeSize
    testAssetManifest
    testAssetPlacement
    testClient
    testSandbox
    testSite
    testRatings
    testRanking
    testCrossPlay
    testShards
    testPlay
    testRuleSets
    testDistill
    testFrontier).run {}
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed == 0 then 0 else 1