import Skat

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
  check "bid values" (bidValues.take 6 == #[18, 20, 22, 23, 24, 27] && bidValues.back? == some 264)

def testSolver : TestM Unit := do
  let mut g := Rng.ofSeed 7
  for i in [0:300] do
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
    bid := fun _ v => pure (v ≤ limit), hold := fun _ v => pure (v ≤ limit)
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

def benchSolver : IO Unit := do
  let mut g := Rng.ofSeed 99
  for kind in GameKind.all do
    let mut nodes := 0
    let mut wins := 0
    let start ← IO.monoMsNow
    let n := 40
    for _ in [0:n] do
      let (deal, g') := Deal.random g
      g := g'
      let s := PlayState.init { kind } 0 deal.hands deal.skat
      let (o, k) := runFresh (outcome (Position.ofState s))
      nodes := nodes + k
      if o == .won || o == .wonSchneider then wins := wins + 1
    let ms := (← IO.monoMsNow) - start
    let perDeal := ms.toFloat / n.toFloat
    IO.println s!"{kind}: {n} deals in {ms} ms ({perDeal} ms/deal, {nodes / n} nodes/deal)"
    IO.println s!"  declarer wins {wins}"

def main (args : List String) : IO UInt32 := do
  if args == ["bench"] then
    benchSolver
    return 0
  let ((), t) ← (do
    testRules
    testScoring
    testSolver
    testEngine
    testAuction
    testSampler).run {}
  IO.println s!"{t.passed} passed, {t.failed} failed"
  return if t.failed == 0 then 0 else 1