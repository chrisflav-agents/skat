import Skat
import Skat.League.Manifest
import Skat.League.Client
import Skat.League.Site
import Skat.League.Assets
import Skat.League.Sandbox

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
  for cmd in [stray, long, hang, deaf] do sh s!"rm -rf {cmd.dir.toString.quote}"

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
    testSite).run {}
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed == 0 then 0 else 1