import Skat

open Skat Skat.AI Skat.Iss

/-!
# Evaluation against recorded games

`skat-eval rules FILE [N]` replays ISS records with our rules and compares our
scores with the recorded ones. Further modes compare the engine's decisions
with the players' decisions at the same positions.
-/

def readGames (path : String) (limit : Nat) : IO (Array Game) := do
  let h ← IO.FS.Handle.mk path .read
  let mut games := #[]
  while games.size < limit do
    let line ← h.getLine
    if line.isEmpty then break
    if let some g := parseGame? line then games := games.push g
  return games

def rulesCheck (games : Array Game) : IO Unit := do
  let mut checked := 0
  let mut illegal := 0
  let mut mismatched := 0
  let mut early := 0
  let mut shown := 0
  for g in games do
    if g.incomplete then continue
    let (some d, some c, some v) := (g.declarer, g.contract, g.value) | continue
    let some s := g.stateBefore g.plays.size
      | illegal := illegal + 1
        if shown < 5 then
          IO.println s!"illegal play in game {g.id}"
          shown := shown + 1
        continue
    checked := checked + 1
    let r := if c.kind == .null && c.baseValue < g.bid then
        invalidNullResult c d g.bid (g.deal.hands[d] ∪ g.deal.skat)
      else scoreGame c d g.bid (g.deal.hands[d] ∪ g.deal.skat) s.outcome
    -- the ISS stops announced games once the announcement failed; we play on (ISkO 4.3.1)
    if !s.isOver then early := early + 1
    if r.score != v then
      mismatched := mismatched + 1
      if shown < 10 then
        IO.println s!"game {g.id}: {c} bid {g.bid}: ours {r.score} ({r.describe}), ISS {v}"
        shown := shown + 1
  IO.println (s!"{checked} complete games replayed, {illegal} with illegal plays, {mismatched} " ++
    s!"scored differently ({early} decided before the last trick)")

/-- Are two legal cards interchangeable: same group, equal value, no other player's card between? -/
def equivalent (v : PlayView) (a b : Card) : Bool := Id.run do
  if a == b then return true
  let r := v.rules
  if r.groupOf a != r.groupOf b then return false
  let doneCards := v.tricks.foldl (fun acc t => acc ∪ CardSet.ofArray t.cards) ∅
  let relevant := CardSet.full.diff doneCards
  let (lo, hi) := if r.powerOf a < r.powerOf b then (a, b) else (b, a)
  let isNull := v.contract.kind == .null
  for c in r.groupOrder[r.groupOf a]! do
    if r.powerOf c < r.powerOf lo || r.powerOf c > r.powerOf hi then continue
    if !relevant.contains c then continue
    if !v.hand.contains c then return false
    if !isNull && c.points != a.points then return false
  return true

/-- Statistics of one class of positions. -/
structure Stats where
  positions : Nat := 0
  agree : Nat := 0
  playerRegret : Float := 0.0
  engineRegret : Float := 0.0
  playerErrors : Nat := 0
  engineErrors : Nat := 0
deriving Inhabited

namespace Stats

def add (s : Stats) (agree : Bool) (pr er : Float) : Stats :=
  { positions := s.positions + 1, agree := s.agree + (if agree then 1 else 0)
    playerRegret := s.playerRegret + pr, engineRegret := s.engineRegret + er
    playerErrors := s.playerErrors + (if pr > 0.0 then 1 else 0)
    engineErrors := s.engineErrors + (if er > 0.0 then 1 else 0) }

/-- A non-negative number with one decimal. -/
def fmt1 (x : Float) : String :=
  let n := (x * 10.0).round.toUInt64.toNat
  s!"{n / 10}.{n % 10}"

def pct (a b : Nat) : String := fmt1 (100.0 * a.toFloat / (max 1 b).toFloat) ++ "%"

def line (s : Stats) (name : String) : String :=
  let n := (max 1 s.positions).toFloat
  s!"{name}: {s.positions} positions, agreement {pct s.agree s.positions}, " ++
    s!"open-hand errors player {pct s.playerErrors s.positions} engine " ++
    s!"{pct s.engineErrors s.positions}, regret per move player {fmt1 (s.playerRegret / n)} " ++
    s!"engine {fmt1 (s.engineRegret / n)}"

end Stats

/--
Score of every legal move in the actual deal with all cards open, from the
mover's point of view (tournament score of the outcome).
-/
def openScores (s : PlayState) (moves : Array Card) (mats : Nat) (tt : Solver.TT) :
    Array Float × Solver.TT := Id.run do
  let pos := Solver.Position.ofState s
  let sign : Float := if s.toMove == s.declarer then 1.0 else -1.0
  let (outs, tt) := Solver.runReusing tt (moves.mapM fun m => Solver.outcome (pos.play m))
  return (outs.map fun o => sign * outcomeScore s.contract mats o, tt)

def selected (who : String) (name : String) : Bool :=
  match who with
  | "all" => true
  | "humans" => !isBot name
  | "bots" => isBot name
  | n => (name.splitOn ":").head? == some n

/-- Compare the engine's card play with the recorded players' choices. -/
def playEval (games : Array Game) (who : String) (cfg : PimcConfig) (perGame limit : Nat) :
    IO Unit := do
  let mut g := Rng.ofSeed 42
  let mut byStage : Array Stats := #[{}, {}, {}]
  let mut byRole : Array Stats := #[{}, {}]
  let mut total : Stats := {}
  let mut tt := Solver.emptyTable 30
  let start ← IO.monoMsNow
  for game in games do
    if total.positions ≥ limit then break
    -- decisions of the selected players with a real choice
    let mut candidates := #[]
    for n in [0:game.plays.size] do
      let (seat, _) := game.plays[n]!
      if !selected who game.players[seat.val]! then continue
      let some v := game.viewBefore n | break
      let reps := representatives v.rules v.legalMoves
        (CardSet.full.diff (v.tricks.foldl (fun acc t => acc ∪ CardSet.ofArray t.cards) ∅))
        (v.contract.kind == .null)
      if reps.size ≥ 2 then candidates := candidates.push n
    let (picked, g') := g.shuffle candidates
    g := g'
    for n in picked.take perGame do
      let some v := game.viewBefore n | continue
      let some s := game.stateBefore n | continue
      let played := game.plays[n]!.2
      -- the engine's randomness does not influence which positions are chosen
      let (engine, _, _) := pimcChoose cfg v (Rng.ofSeed (game.id * 31 + n))
      let moves := s.legalMoves.toArray
      let d := s.declarer
      let mats := matadors s.contract.kind (game.deal.hands[d] ∪ game.deal.skat)
      let (scores, tt') := openScores s moves mats tt
      tt := tt'
      let best := scores.foldl max (-100000.0)
      let scoreOf (c : Card) := (moves.zip scores).find? (·.1 == c) |>.map (·.2) |>.getD best
      let pr := best - scoreOf played
      let er := best - scoreOf engine
      let agree := equivalent v engine played
      let stage := if s.tricks.size < 3 then 0 else if s.tricks.size < 6 then 1 else 2
      byStage := byStage.modify stage (·.add agree pr er)
      byRole := byRole.modify (if v.seat == v.declarer then 0 else 1) (·.add agree pr er)
      total := total.add agree pr er
    if total.positions > 0 && total.positions % 100 < perGame then
      let secs := ((← IO.monoMsNow) - start).toFloat / 1000.0
      IO.println s!"[{secs}s] {total.line "so far"}"
  IO.println (total.line "all")
  IO.println (byRole[0]!.line "declarer")
  IO.println (byRole[1]!.line "defenders")
  IO.println (byStage[0]!.line "tricks 1-3")
  IO.println (byStage[1]!.line "tricks 4-6")
  IO.println (byStage[2]!.line "tricks 7-10")

/-- Compare the engine's skat, game and bidding decisions with the recorded declarers'. -/
def declareEval (games : Array Game) (who : String) (cfg : BidConfig) (limit : Nat) : IO Unit := do
  let mut g := Rng.ofSeed 7
  let mut n := 0
  let mut sameKind := 0
  let mut sameDiscard := 0
  let mut pickups := 0
  let mut hands := 0
  let mut sameHand := 0
  let mut wouldBid := 0
  let mut bidDiff : Int := 0
  let start ← IO.monoMsNow
  for game in games do
    if n ≥ limit then break
    let (some d, some c) := (game.declarer, game.contract) | continue
    if !selected who game.players[d.val]! || game.bid == 0 then continue
    n := n + 1
    let hand := game.deal.hands[d]
    let (g1, g2) := g.split
    g := g2
    let (handOpts, _) := evaluateHand cfg d hand g1
    let mb := maxBid cfg handOpts
    if mb ≥ game.bid then wouldBid := wouldBid + 1
    bidDiff := bidDiff + (mb : Int) - game.bid
    if c.hand then
      hands := hands + 1
      if let some o := bestOption handOpts game.bid then
        if o.contract.hand && o.contract.kind == c.kind then sameHand := sameHand + 1
    else
      pickups := pickups + 1
      let twelve := hand ∪ game.deal.skat
      let (g1, g2) := g.split
      g := g2
      let (opts, _) := evaluateSkat cfg d twelve g1
      if let some o := bestOption opts game.bid then
        if o.contract.kind == c.kind then sameKind := sameKind + 1
        if o.discard == game.skat then sameDiscard := sameDiscard + 1
    if n % 50 == 0 then
      let secs := ((← IO.monoMsNow) - start).toFloat / 1000.0
      IO.println s!"[{secs}s] {n} declarers"
  let avgDiff := Float.ofInt bidDiff / (max 1 n).toFloat
  IO.println (s!"{n} declarers: engine bids at least as high in {Stats.pct wouldBid n}, " ++
    s!"maximum bid minus actual bid on average {avgDiff}")
  IO.println (s!"{pickups} games with the skat picked up: same game " ++
    s!"{Stats.pct sameKind pickups}, same two cards put away {Stats.pct sameDiscard pickups}")
  IO.println s!"{hands} hand games: engine plays the same hand game {Stats.pct sameHand hands}"

/-- Time the bidding evaluations of a few recorded declarers. -/
def bidTiming (games : Array Game) (cfg : BidConfig) (count : Nat) : IO Unit := do
  let mut done := 0
  for game in games do
    if done ≥ count then break
    let (some d, some c) := (game.declarer, game.contract) | continue
    if c.hand then continue
    done := done + 1
    let hand := game.deal.hands[d]
    let t0 ← IO.monoMsNow
    let (opts, _) := evaluateHand cfg d hand (Rng.ofSeed done)
    let t1 ← IO.monoMsNow
    let _ := opts.size
    let (opts2, _) := evaluateSkat cfg d (hand ∪ game.deal.skat) (Rng.ofSeed done)
    let t2 ← IO.monoMsNow
    let kinds := opts.map (·.contract.name)
    IO.println (s!"{c}: hand evaluation {t1 - t0} ms ({opts.size} options {kinds}), " ++
      s!"skat evaluation {t2 - t1} ms ({opts2.size} options)")

/-- Append words as little-endian bytes. -/
def pushWords (b : ByteArray) (ws : Array UInt32) : ByteArray :=
  ws.foldl (init := b) fun b (w : UInt32) =>
    ((b.push w.toUInt8).push (w >>> 8).toUInt8 |>.push (w >>> 16).toUInt8).push (w >>> 24).toUInt8

/--
Probabilities that each hidden card is in relative place 0 (next seat), 1 (the seat after) or 2
(skat), from `n` uniformly sampled worlds, unweighted and weighted by `worldWeight`. Indexed by
place * 32 + canonical card, scaled to 0-65535.
-/
def sampledMarginals (v : PlayView) (n : Nat) (g : Rng) : Array UInt32 × Array UInt32 := Id.run do
  let sampler := Sampler.ofView v
  let mut uni := Array.replicate 96 0.0
  let mut inf := Array.replicate 96 0.0
  if !sampler.consistent then return (uni.map fun _ => 0, inf.map fun _ => 0)
  let canon := canonical v.contract.kind
  let mut g := g
  let mut total := 0.0
  for _ in [0:n] do
    let (w, g') := sampler.sample g
    g := g'
    let wt := worldWeight v w
    total := total + wt
    let places := #[w.hands[v.seat + 1], w.hands[v.seat + 2], w.skat]
    for p in [0:3] do
      for c in canon places[p]! do
        let i := p * 32 + c.idx.toNat
        uni := uni.set! i (uni[i]! + 1.0)
        inf := inf.set! i (inf[i]! + wt)
  let scale (t : Float) (x : Float) : UInt32 := (x / t * 65535.0).round.toUInt32
  return (uni.map (scale n.toFloat), inf.map (scale (if total > 0.0 then total else 1.0)))

/--
Export every card play position of the games (the mover's view, `featureWords` words) with the
true locations of the cards of the other places (3 words). Every 200th game goes to the test
file, with sampled marginals (192 more words).
-/
def exportPositions (games : Array Game) (train test : String) (samples : Nat) : IO Unit := do
  let ht ← IO.FS.Handle.mk train .write
  let he ← IO.FS.Handle.mk test .write
  let mut g := Rng.ofSeed 1
  let mut counts := (0, 0)
  for i in [0:games.size] do
    let game := games[i]!
    let (some d, some c) := (game.declarer, game.contract) | continue
    let isTest := i % 200 == 0
    let mut s := PlayState.init c d game.startHands game.skat
    let mut buf := ByteArray.empty
    for (seat, card) in game.plays do
      unless s.toMove == seat && s.legalMoves.contains card do break
      let v := game.viewOf s
      let canon := canonical c.kind
      let truth := #[(canon s.hands[seat + 1]).bits, (canon s.hands[seat + 2]).bits,
        (canon game.skat).bits]
      buf := pushWords buf (encodeView v ++ truth)
      if isTest then
        let (g1, g2) := g.split
        g := g2
        let (uni, inf) := sampledMarginals v samples g1
        buf := pushWords buf (uni ++ inf)
        counts := (counts.1, counts.2 + 1)
      else counts := (counts.1 + 1, counts.2)
      s := s.play card
    (if isTest then he else ht).write buf
  IO.println s!"{counts.1} training positions, {counts.2} test positions"

/--
Log loss (nats per hidden card) of the true card locations in the test games of
`exportPositions`: the model's direct predictions, and the location frequencies of `samples`
sampled worlds, uniform and weighted by the model with temperatures `alphas`.
-/
def locationEval (games : Array Game) (m : LocationModel) (samples : Nat) (alphas : Array Float)
    (limit : Nat) : IO Unit := do
  let mut g := Rng.ofSeed 3
  let mut cards := 0
  let mut direct := 0.0
  let mut uniform := 0.0
  let mut weighted := Array.replicate alphas.size 0.0
  let mut positions := 0
  let loss (counts : Array Float) (total : Float) (truth : Array (Nat × Nat)) : Float :=
    truth.foldl (init := 0.0) fun acc (p, c) =>
      -- the same smoothing as for exported marginals
      let q := (Array.range 3).map fun p' => max 1.0e-3 (counts[p' * 32 + c]! / total)
      acc - Float.log (q[p]! / (q.foldl (· + ·) 0.0))
  for i in [0:games.size] do
    if i % 200 != 0 || positions ≥ limit then continue
    let game := games[i]!
    let (some d, some c) := (game.declarer, game.contract) | continue
    let canon := canonical c.kind
    let mut s := PlayState.init c d game.startHands game.skat
    for (seat, card) in game.plays do
      unless s.toMove == seat && s.legalMoves.contains card do break
      let v := game.viewOf s
      let sampler := Sampler.ofView v
      let known := (v.skat.getD ∅) ∪ (if seat == d then ∅ else v.openHand.getD ∅)
      let truePlaces := #[s.hands[seat + 1], s.hands[seat + 2], game.skat]
      let truth := (Array.range 3).flatMap fun p =>
        (canon (truePlaces[p]!.diff known)).toArray.map fun c => (p, c.idx.toNat)
      s := s.play card
      if !sampler.consistent || truth.isEmpty then continue
      positions := positions + 1
      cards := cards + truth.size
      let probs := locationProbs m v
      direct := direct + loss probs.toList.toArray 1.0 truth
      let mut worlds := #[]
      for _ in [0:samples] do
        let (w, g') := sampler.sample g
        g := g'
        worlds := worlds.push w
      let count (wts : Array Float) : Array Float := Id.run do
        let mut acc := Array.replicate 96 0.0
        for k in [0:worlds.size] do
          let w := worlds[k]!
          let places := #[w.hands[seat + 1], w.hands[seat + 2], w.skat]
          for p in [0:3] do
            for c in canon (places[p]!.diff known) do
              let j := p * 32 + c.idx.toNat
              acc := acc.set! j (acc[j]! + wts[k]!)
        return acc
      uniform := uniform + loss (count (worlds.map fun _ => 1.0)) samples.toFloat truth
      let logs := worlds.map (modelLogWeight v probs 1.0)
      for a in [0:alphas.size] do
        let top := logs.foldl max (-1.0e30)
        let wts := logs.map fun l => Float.exp (alphas[a]! * (l - top))
        let total := wts.foldl (· + ·) 0.0
        weighted := weighted.modify a (· + loss (count wts) total truth)
  let per (x : Float) := x / (max 1 cards).toFloat
  IO.println s!"{positions} positions, {cards} hidden cards"
  IO.println s!"model directly: {per direct}, uniform worlds: {per uniform}"
  for a in [0:alphas.size] do
    IO.println s!"worlds weighted with alpha {alphas[a]!}: {per weighted[a]!}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["rules", path] => rulesCheck (← readGames path 1000000000); return 0
  | ["rules", path, n] => rulesCheck (← readGames path (n.toNat?.getD 1000)); return 0
  | "declare" :: path :: who :: count :: settings =>
    let cfg ← IO.ofExcept (parseEngineConfig (",".intercalate settings))
    declareEval (← readGames path 1000000000) who cfg.bid (count.toNat?.getD 200)
    return 0
  | "bidtime" :: path :: count :: settings =>
    let cfg ← IO.ofExcept (parseEngineConfig (",".intercalate settings))
    bidTiming (← readGames path 2000) cfg.bid (count.toNat?.getD 5)
    return 0
  | "play" :: path :: who :: positions :: settings =>
    let cfg ← IO.ofExcept (parseEngineConfig (",".intercalate settings))
    playEval (← readGames path 1000000000) who (← cfg.pimc.load) 2 (positions.toNat?.getD 500)
    return 0
  | "locations" :: path :: model :: samples :: limit :: alphas =>
    let m ← LocationModel.load model
    let alphas := alphas.toArray.map fun a => (a.toNat?.getD 100).toFloat / 100.0
    locationEval (← readGames path 1000000000) m (samples.toNat?.getD 400) alphas
      (limit.toNat?.getD 5000)
    return 0
  | ["export", path, train, test, samples] =>
    exportPositions (← readGames path 1000000000) train test (samples.toNat?.getD 400)
    return 0
  | _ =>
    IO.eprintln "usage: skat-eval rules FILE [N]"
    IO.eprintln "       skat-eval play FILE (all|humans|bots|NAME) POSITIONS [ENGINE-SETTINGS]"
    IO.eprintln "       skat-eval declare FILE (all|humans|bots|NAME) DECLARERS [ENGINE-SETTINGS]"
    IO.eprintln "  e.g. skat-eval play data/iss-recent.sgf humans 2000 worlds=32,inference=0"
    return 1