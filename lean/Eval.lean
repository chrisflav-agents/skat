import Skat

open Skat Skat.AI Skat.Iss

/-!
# Evaluation against recorded games

`skat-eval rules FILE [N]` replays ISS records with our rules and compares our
scores with the recorded ones. Further modes compare the engine's decisions
with the players' decisions at the same positions.
-/

/-- Run `f` on the games of a record file (`-` for standard input) until it returns false. -/
def forGames (path : String) (f : Game → IO Bool) : IO Unit := do
  let h ← if path == "-" then IO.getStdin
    else IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk path .read
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    if let some g := parseGame? line then
      unless ← f g do break

def readGames (path : String) (limit : Nat) (keep : Game → Bool := fun _ => true) :
    IO (Array Game) := do
  let games ← IO.mkRef #[]
  forGames path fun g => do
    if keep g then games.modify (·.push g)
    return (← games.get).size < limit
  games.get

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

/-- Losses against the exact endgame solution, for one class of positions. -/
structure EndStats where
  positions : Nat := 0
  /-- Positions where the best card with all cards open is not the exact best. -/
  fused : Nat := 0
  openLoss : Float := 0.0
  engineLoss : Float := 0.0
  playerLoss : Float := 0.0
  engineErrors : Nat := 0
  playerErrors : Nat := 0
  /-- How much the open-hand value overestimates the exact one. -/
  optimism : Float := 0.0
deriving Inhabited

def EndStats.line (s : EndStats) (name : String) : String :=
  let n := (max 1 s.positions).toFloat
  s!"{name}: {s.positions} positions, open-hand best card wrong {Stats.pct s.fused s.positions}" ++
    s!" (loss {Stats.fmt1 (s.openLoss / n)}), engine errors {Stats.pct s.engineErrors s.positions}" ++
    s!" (loss {Stats.fmt1 (s.engineLoss / n)}), player errors " ++
    s!"{Stats.pct s.playerErrors s.positions} (loss {Stats.fmt1 (s.playerLoss / n)}), " ++
    s!"open-hand optimism {Stats.fmt1 (s.optimism / n)}"

/--
Compare open-hand play, the engine and the recorded players with the exact solution of
endgames with `left` tricks to go, the hidden cards weighted by the joint model `joint`.
-/
def endgameEval (games : Array Game) (who : String) (cfg : PimcConfig) (joint : JointModel)
    (left limit : Nat) : IO Unit := do
  let mut g := Rng.ofSeed 7
  let mut byRole : Array EndStats := #[{}, {}]
  let start ← IO.monoMsNow
  for game in games do
    if byRole[0]!.positions + byRole[1]!.positions ≥ limit then break
    let mut candidates := #[]
    for n in [0:game.plays.size] do
      let (seat, _) := game.plays[n]!
      if !selected who game.players[seat.val]! then continue
      let some v := game.viewBefore n | break
      if v.tricks.size + left != 10 || v.legalMoves.size < 2 then continue
      candidates := candidates.push n
    let (picked, g') := g.shuffle candidates
    g := g'
    for n in picked.take 1 do
      let some v := game.viewBefore n | continue
      let values := solveEndgame v (some joint)
      if values.isEmpty then continue
      let exactOf (c : Card) := (values.find? (·.card == c)).map (·.exact) |>.getD 0.0
      let best := values.foldl (fun acc e => max acc e.exact) (-1.0e30)
      let opened := values.foldl (fun acc e => if e.opened > acc.opened then e else acc) values[0]!
      let (engine, _, _) := pimcChoose cfg v (Rng.ofSeed (game.id * 31 + n))
      let el := best - exactOf engine
      let pl := best - exactOf game.plays[n]!.2
      let ol := best - opened.exact
      let role := if v.seat == v.declarer then 0 else 1
      byRole := byRole.modify role fun s =>
        { positions := s.positions + 1, fused := s.fused + (if ol > 1.0e-9 then 1 else 0)
          openLoss := s.openLoss + ol, engineLoss := s.engineLoss + el
          playerLoss := s.playerLoss + pl
          engineErrors := s.engineErrors + (if el > 1.0e-9 then 1 else 0)
          playerErrors := s.playerErrors + (if pl > 1.0e-9 then 1 else 0)
          optimism := s.optimism + (opened.opened - best) }
    let done := byRole[0]!.positions + byRole[1]!.positions
    if done > 0 && done % 50 == 0 then
      let secs := ((← IO.monoMsNow) - start).toFloat / 1000.0
      IO.println s!"[{secs}s] {done} positions"
  let total : EndStats :=
    { positions := byRole[0]!.positions + byRole[1]!.positions
      fused := byRole[0]!.fused + byRole[1]!.fused
      openLoss := byRole[0]!.openLoss + byRole[1]!.openLoss
      engineLoss := byRole[0]!.engineLoss + byRole[1]!.engineLoss
      playerLoss := byRole[0]!.playerLoss + byRole[1]!.playerLoss
      engineErrors := byRole[0]!.engineErrors + byRole[1]!.engineErrors
      playerErrors := byRole[0]!.playerErrors + byRole[1]!.playerErrors
      optimism := byRole[0]!.optimism + byRole[1]!.optimism }
  IO.println (total.line "all")
  IO.println (byRole[0]!.line "declarer")
  IO.println (byRole[1]!.line "defenders")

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
  -- predicted and real wins of the declared game (with the value model)
  let mut predicted := 0.0
  let mut won := 0
  let start ← IO.monoMsNow
  for game in games do
    if n ≥ limit then break
    let (some d, some c) := (game.declarer, game.contract) | continue
    if !selected who game.players[d.val]! || game.bid == 0 then continue
    n := n + 1
    let hand := game.deal.hands[d]
    let (g1, g2) := g.split
    g := g2
    -- the declarer's last call is judged with the auction until then
    let (views, after) := game.callViews
    let last := (views.filter (·.seat == d)).back?.getD after[d]
    let (handOpts, mb) := match cfg.value with
      | none =>
        let o := (evaluateHand cfg d hand g1 (some last)).1
        (o, maxBid cfg o)
      | some m => (valueOptions m after[d] true, maxBid cfg (valueOptions m last false))
    if mb ≥ game.bid then wouldBid := wouldBid + 1
    if cfg.value.isSome then
      if let some o := handOpts.find? fun o => o.contract.kind == c.kind &&
          o.contract.hand == c.hand && !o.contract.ouvert && !o.contract.schneiderAnnounced then
        predicted := predicted + o.winRate
      if game.value.getD 0 > 0 then won := won + 1
    bidDiff := bidDiff + (mb : Int) - game.bid
    if c.hand then
      hands := hands + 1
      if let some o := bestOption handOpts game.bid then
        if o.contract.hand && o.contract.kind == c.kind then sameHand := sameHand + 1
    else if cfg.samples > 0 then
      pickups := pickups + 1
      let twelve := hand ∪ game.deal.skat
      let (g1, g2) := g.split
      g := g2
      let (opts, _) := evaluateSkat cfg d twelve g1 (some after[d])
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
  if cfg.value.isSome then
    IO.println (s!"declared games: predicted win rate {predicted / (max 1 n).toFloat}, " ++
      s!"won {Stats.pct won n}")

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
true locations of the cards of the other places (3 words). Held-out games go to the test file,
with sampled marginals (192 more words).
-/
def exportPositions (path train test : String) (samples : Nat) : IO Unit := do
  let ht ← IO.FS.Handle.mk train .write
  let he ← IO.FS.Handle.mk test .write
  let rng ← IO.mkRef (Rng.ofSeed 1)
  let counts ← IO.mkRef (0, 0)
  forGames path fun game => do
    let (some d, some c) := (game.declarer, game.contract) | return true
    let isTest := game.heldOut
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
        let (uni, inf) := sampledMarginals v samples (← rng.modifyGet fun g => g.split)
        buf := pushWords buf (uni ++ inf)
        counts.modify fun (a, b) => (a, b + 1)
      else counts.modify fun (a, b) => (a + 1, b)
      s := s.play card
    (if isTest then he else ht).write buf
    return true
  let (a, b) ← counts.get
  IO.println s!"{a} training positions, {b} test positions"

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
    if !games[i]!.heldOut || positions ≥ limit then continue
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

def outcomeCode : Solver.Outcome → Nat
  | .lostSchneider => 0
  | .lost => 1
  | .won => 2
  | .wonSchneider => 3

/--
Open-hand outcomes of the twelve options of `seat` declaring in a deal: every kind of
`GameKind.all` played hand (bits 4i, 4i+1) and after picking up the skat (bits 4i+2, 4i+3).
-/
def optionLabels (deal : Deal) (seat : Seat) (tt : Solver.TT) : UInt32 × Solver.TT := Id.run do
  let hand := deal.hands[seat]
  let twelve := hand ∪ deal.skat
  let mut code := 0
  let mut tt := tt
  for i in [0:GameKind.all.size] do
    let kind := GameKind.all[i]!
    let (a, tt') := trial { kind, hand := true } seat deal.hands deal.skat twelve tt
    let d := (bestDiscards kind twelve 1)[0]?.getD deal.skat
    let (b, tt') := trial { kind } seat (deal.hands.set seat (twelve.diff d)) d twelve tt'
    tt := tt'
    code := code ||| (outcomeCode a.outcome <<< (4 * i)) ||| (outcomeCode b.outcome <<< (4 * i + 2))
  return (code.toUInt32, tt)

/--
Rows of `bidWords` words and the label word for a game: for one seat (chosen by the game id), the
view of its every call in the auction and, if it declared, its view after the auction, labelled
with the outcomes of its options.
-/
def valueRows (game : Game) (tt : Solver.TT) : ByteArray × Solver.TT := Id.run do
  let labelled := seatOf game.id
  let (label, tt) := optionLabels game.deal labelled tt
  let (views, after) := game.callViews
  let mut buf := ByteArray.empty
  for v in views do
    if v.seat == labelled then buf := pushWords buf (encodeBid v false ++ #[label])
  if game.declarer == some labelled then
    buf := pushWords buf (encodeBid after[labelled] true ++ #[label])
  return (buf, tt)

/-- Can a declared game be labelled: no announcements, no ouvert game. -/
def labelled (game : Game) : Bool :=
  match game.declarer, game.contract with
  | some _, some c => !(c.ouvert || c.schneiderAnnounced || c.schwarzAnnounced)
  | _, _ => false

/-- The row of `realValueRows` for the declared game of `game` with the given outcome. -/
def declaredRow (game : Game) (outcome : Solver.Outcome) (tt : Solver.TT) :
    ByteArray × Solver.TT := Id.run do
  let (some d, some c) := (game.declarer, game.contract) | return (.empty, tt)
  if !labelled game then return (.empty, tt)
  let some i := GameKind.all.findIdx? (· == c.kind) | return (.empty, tt)
  let twelve := game.deal.hands[d] ∪ game.deal.skat
  let (solved, tt) := trial c d (game.deal.hands.set d (twelve.diff game.skat)) game.skat twelve tt
  let option := 2 * i + (if c.hand then 0 else 1)
  let label := (outcomeCode outcome <<< (2 * option)) ||| (option <<< 24) |||
    (outcomeCode solved.outcome <<< 28)
  let w := encodeBid game.callViews.2[d] true
  return (pushWords .empty (w.set! 1 (w[1]! ||| 64) ++ #[label.toUInt32]), tt)

/--
For the declarer of a game, its view after the auction (with bit 6 of the info word set) and a
label word with the real result of the declared game in the bits of the declared option, that
option's index (2 * kind + 1 if the skat was picked up) in bits 24 to 27 and the open-hand
outcome of the declared game, with the cards actually put away, in bits 28 and 29.
-/
def realValueRows (game : Game) (tt : Solver.TT) : ByteArray × Solver.TT := Id.run do
  let (some c, some v, some p) := (game.contract, game.value, game.points) | return (.empty, tt)
  let schneider := game.schneider && c.kind != .null
  let outcome : Solver.Outcome :=
    if v > 0 then (if schneider then .wonSchneider else .won)
    else if schneider && p ≤ 30 then .lostSchneider else .lost
  declaredRow game outcome tt

/-- Export the `rows` of up to `limit` games (held-out games to `test`), solving in parallel. -/
def exportSolved (rows : Game → Solver.TT → ByteArray × Solver.TT) (path train test : String)
    (limit : Nat) : IO Unit := do
  let ht ← IO.FS.Handle.mk train .write
  let he ← IO.FS.Handle.mk test .write
  let batch ← IO.mkRef (#[] : Array Game)
  let done ← IO.mkRef 0
  let start ← IO.monoMsNow
  let flush : IO Unit := do
    let games ← batch.get
    batch.set #[]
    let tasks := (Array.range 16).map fun t => Task.spawn fun _ => Id.run do
      let mut tt := Solver.emptyTable 30
      let mut out := (ByteArray.empty, ByteArray.empty)
      for i in [0:games.size] do
        if i % 16 != t then continue
        let (b, tt') := rows games[i]! tt
        tt := tt'
        out := if games[i]!.heldOut then (out.1, out.2 ++ b) else (out.1 ++ b, out.2)
      return out
    for task in tasks do
      ht.write task.get.1
      he.write task.get.2
    done.modify (· + games.size)
    let secs := ((← IO.monoMsNow) - start).toFloat / 1000.0
    IO.println s!"[{secs}s] {← done.get} games"
  forGames path fun g => do
    batch.modify (·.push g)
    if (← batch.get).size ≥ 1600 then flush
    return (← done.get) + (← batch.get).size < limit
  flush

/-- The outcome of a game played to the end (no announcements), as the solver classifies it. -/
def finalOutcome (c : Contract) (s : PlayState) : Solver.Outcome :=
  if c.kind == .null then (if s.declarerTricks == 0 then .won else .lost)
  else
    let d := s.declarerPoints
    if d ≥ 90 then .wonSchneider else if d ≤ 30 then .lostSchneider
    else if d ≥ 61 then .won else .lost

/--
Export rows like `realValueRows` for up to `limit` declared games of `path` (not held out),
labelled with the result of the engine `spec` playing the declared game, with the cards
actually put away, in all three seats; `parallel` games at a time.
-/
def exportSelfPlay (path out : String) (limit : Nat) (spec : String) (parallel : Nat) :
    IO Unit := do
  let games ← readGames path limit fun g => !g.heldOut && labelled g
  let make ← IO.ofExcept (agentOfSpec spec (max 1 (16 / parallel)))
  let h ← IO.FS.Handle.mk out .write
  let lock ← Std.Mutex.new ()
  let start ← IO.monoMsNow
  let playOne (i : Nat) (game : Game) : IO Unit := do
    let (some d, some c) := (game.declarer, game.contract) | return
    let agents : Vector Agent 3 := #v[← make (3 * i), ← make (3 * i + 1), ← make (3 * i + 2)]
    for k in [0:3] do agents[seatOf k].newDeal (seatOf k) game.deal.hands[seatOf k]
    let twelve := game.deal.hands[d] ∪ game.deal.skat
    let hands := if c.hand then game.deal.hands else game.deal.hands.set d (twelve.diff game.skat)
    let state ← playCards agents c d game.bid hands game.skat game.auction
    let (row, _) := declaredRow game (finalOutcome c state) (Solver.emptyTable 30)
    lock.atomically do
      h.write row
      h.flush
  for b in [0:(games.size + parallel - 1) / parallel] do
    let batch := (games.extract (b * parallel) ((b + 1) * parallel)).zipIdx
    let tasks ← batch.mapM fun (g, j) =>
      IO.asTask (prio := .dedicated) (playOne (b * parallel + j) g)
    for t in tasks do
      if let .error e := t.get then IO.eprintln s!"self-play failed: {e}"
    let secs := ((← IO.monoMsNow) - start).toFloat / 1000.0
    IO.println s!"[{secs}s] {min games.size ((b + 1) * parallel)} games"

/--
Export the auction views of all calls and the declarer's view after the auction (`bidWords`
words) with the true cards of the next seat, the seat after and the skat (3 words).
-/
def exportAuctions (path train test : String) : IO Unit := do
  let ht ← IO.FS.Handle.mk train .write
  let he ← IO.FS.Handle.mk test .write
  forGames path fun game => do
    let (views, after) := game.callViews
    let row (v : AuctionView) (over : Bool) : Array UInt32 :=
      encodeBid v over ++
        #[game.deal.hands[v.seat + 1].bits, game.deal.hands[v.seat + 2].bits, game.deal.skat.bits]
    let mut buf := views.foldl (fun b v => pushWords b (row v false)) ByteArray.empty
    if let some d := game.declarer then buf := pushWords buf (row after[d] true)
    (if game.heldOut then he else ht).write buf
    return true

def main (args : List String) : IO UInt32 := do
  match args with
  | ["rules", path] => rulesCheck (← readGames path 1000000000); return 0
  | ["rules", path, n] => rulesCheck (← readGames path (n.toNat?.getD 1000)); return 0
  | "declare" :: path :: who :: count :: settings =>
    let cfg ← IO.ofExcept (parseEngineConfig (",".intercalate settings))
    let games ← readGames path 1000000000 (·.heldOut)
    declareEval games who (← cfg.bid.load) (count.toNat?.getD 200)
    return 0
  | "bidtime" :: path :: count :: settings =>
    let cfg ← IO.ofExcept (parseEngineConfig (",".intercalate settings))
    bidTiming (← readGames path 2000) cfg.bid (count.toNat?.getD 5)
    return 0
  | "play" :: path :: who :: positions :: settings =>
    let cfg ← IO.ofExcept (parseEngineConfig (",".intercalate settings))
    let games ← readGames path 1000000000 (·.heldOut)
    playEval games who (← cfg.pimc.load) 2 (positions.toNat?.getD 500)
    return 0
  | "endgame" :: path :: who :: left :: positions :: joint :: settings =>
    let cfg ← IO.ofExcept (parseEngineConfig (",".intercalate settings))
    let games ← readGames path 1000000000 (·.heldOut)
    endgameEval games who (← cfg.pimc.load) (← Network.load joint) (left.toNat?.getD 3)
      (positions.toNat?.getD 200)
    return 0
  | "locations" :: path :: model :: samples :: limit :: alphas =>
    let m ← Network.load model
    let alphas := alphas.toArray.map fun a => (a.toNat?.getD 100).toFloat / 100.0
    locationEval (← readGames path 1000000000) m (samples.toNat?.getD 400) alphas
      (limit.toNat?.getD 5000)
    return 0
  | ["values", path, train, test, limit] =>
    exportSolved valueRows path train test (limit.toNat?.getD 1000)
    return 0
  | "selfplay" :: path :: out :: limit :: parallel :: spec =>
    exportSelfPlay path out (limit.toNat?.getD 1000) (":".intercalate spec |>.trimAscii.toString)
      (max 1 (parallel.toNat?.getD 4))
    return 0
  | ["realvalues", path, train, test, limit] =>
    exportSolved realValueRows path train test (limit.toNat?.getD 1000)
    return 0
  | ["auctions", path, train, test] => exportAuctions path train test; return 0
  | ["export", path, train, test, samples] =>
    exportPositions path train test (samples.toNat?.getD 400)
    return 0
  | _ =>
    IO.eprintln "usage: skat-eval rules FILE [N]"
    IO.eprintln "       skat-eval play FILE (all|humans|bots|NAME) POSITIONS [ENGINE-SETTINGS]"
    IO.eprintln "       skat-eval declare FILE (all|humans|bots|NAME) DECLARERS [ENGINE-SETTINGS]"
    IO.eprintln "  e.g. skat-eval play data/iss-recent.sgf humans 2000 worlds=32,inference=0"
    return 1