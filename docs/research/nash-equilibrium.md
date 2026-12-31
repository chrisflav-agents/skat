# Nash equilibria and the game value of Skat

A research report. The owner asked what the optimal play, or a Nash equilibrium, of Skat is, or
at least its optimal value. The short answer: for the whole three-player game there is no single
"value of Skat" to compute. For the card play of a fixed contract there is one: the value of a
two-team zero-sum game. The defenders' information structure decides how it is defined (with or
without correlation between them), and it can be computed exactly only for the last two or three
tricks. This report fixes the definitions, measures the size of the game, computes exact
equilibria of small endgames cut from real games of the play league (246 two-trick positions,
each solved as three different games, and a sample of 63 three-trick positions), and checks how
far the double-dummy value and the engines' play are from them. It ends with what a statement
about "the value of Skat" could honestly look like, and what it would cost.

All numbers come from scripts in this repository and can be reproduced (section 8). Card points
are the declarer's card points out of 120 (skat included). "±" is a 95% interval (1.96 standard
errors over positions, paired where a difference is shown).

## Contents

1. [Summary](#1-summary)
2. [What "optimal" means for Skat](#2-what-optimal-means-for-skat)
3. [The size of the game](#3-the-size-of-the-game)
4. [Bounds on the value, and exact endgame equilibria](#4-bounds-on-the-value-and-exact-endgame-equilibria)
5. [What is achievable for the whole game](#5-what-is-achievable-for-the-whole-game)
6. [Limitations](#6-limitations)
7. [Next steps, ranked](#7-next-steps-ranked)
8. [Reproducing the results](#8-reproducing-the-results)
9. [References](#9-references)

## 1. Summary

- **The whole game has no value.** Skat with its auction and Seeger-Fabian scoring is a
  three-player general-sum game of imperfect information. It has Nash equilibria (Nash 1951;
  finite, perfect recall), but they are not unique, are not interchangeable, and give different
  payoffs. "The value of Skat" is not defined without extra assumptions (section 2.1).
- **The card play of a fixed contract has a value**, if one models the two defenders as a team
  and the declarer's score as a zero-sum payoff. Which value depends on what the defenders may
  coordinate: the **team-maxmin equilibrium with correlation (TMECor)**, where they agree on a
  joint plan (possibly randomized) before the deal and do not talk afterwards, is the natural
  definition. It is the minimax value of a two-player zero-sum game, so it is unique, and it is
  the definition used here (D3 in section 2.4). The uncorrelated team-maxmin equilibrium (TME,
  von Stengel & Koller 1997) also has a unique value, but is harder to compute.
- **Size.** 2.75·10¹⁵ deals. For a fixed contract, the card play has about 10³⁰ histories and
  10³⁰ information sets (Monte Carlo estimate, section 3). The public auction alone has 1.2·10²¹
  histories. This is 3·10¹⁵–2·10¹⁶ times heads-up limit hold'em, the largest imperfect-information game
  solved so far (3.2·10¹⁴ information sets; Bowling et al. 2015). An exact equilibrium of Skat
  card play is out of reach. So is a certified ε-equilibrium of the full game.
- **Exact endgame equilibria** (new tool, `scripts/research/endgame.py`). The tool solves the
  two-team game of the last two tricks exactly, and the last three tricks with the skat made
  public. It uses a correlation-plan relaxation, uncorrelated profiles and column generation
  with an exact MILP team best response, and gives a certificate of optimality. Results on 246
  two-trick positions from play-league games of house agents, with the deal of the unseen cards
  uniform:
  - The **relaxation is exact in 97–98%** of positions, and TMECor and TME coincide there.
    Coordination before the deal is worth almost nothing to the defenders this late.
    Communication during play (pooling hands) would be worth 0.08–0.13 card points.
  - The **double-dummy value is no bound**, and it errs on the declarer's *pessimistic* side.
    The mean open-hand value is 0.09 (suit) and 0.18 (grand) card points *below* the TMECor
    value. It is below in 35–63% of positions and above in 9–13%: the defenders know less than
    the declarer (they don't see the skat), and the open-hand value removes their ignorance.
  - **PIMC over all consistent deals is close to optimal** at two tricks. Its declarer and
    defender strategies lose 0.04–0.05 card points against a best response. As declarer it is
    exactly optimal in 70% (suit) and 57% (grand) of positions.
  - **The house agent** (PIMC with 8 sampled worlds and inference) loses **0.9 card points as
    declarer and 0.8–1.0 as the defenders** against the worst case, up to 6.9 points in a single
    position. Its losses come from sampling and its beliefs (section 4.5), not from what PIMC
    is; part of them may be due to the set-up, whose fixed auction misleads its inference.
  - **Three tricks left** (skat public, a sample of 63 solved positions of ≤ 30,000 terminal
    histories; section 4.4): the same picture, with every error larger. The relaxation is still
    nearly exact (mean gap ≤ 0.003). The open-hand average underestimates the declarer in grand
    games by 0.21 ± 0.12 card points. Exhaustive PIMC loses 0.07–0.19, the house agent 3.1–3.2 as
    declarer and 1.6–2.4 as the defenders.
- **What can honestly be claimed** about the "optimal value of Skat": the TMECor value of the
  card play of a contract, for a given declarer hand, averaged over the deals. It can be computed
  exactly for endgames, bounded for whole games only by the strategies one finds (a declarer
  strategy's guarantee from below, a defence's best response from above), and approximated with
  CFR-type methods plus abstraction and search at poker-scale cost (section 5).

## 2. What "optimal" means for Skat

### 2.1 The whole game

Skat (rules: `docs/rules.md`, ISkO) is a finite extensive-form game with three players and
chance (the deal). It has perfect recall, since every player remembers its cards and every
public event. By Nash (1951), and Kuhn (1953) for behaviour strategies, it has a Nash
equilibrium in behaviour strategies. Three things block a "value":

1. **It is not zero-sum.** Seeger-Fabian scoring gives the declarer `value + 50` when it wins
   and `−2·value − 50` when it loses, and each defender 40 when the declarer loses. The sum over
   the three seats is not constant (`docs/protocol.md`, "end"). So it is a general-sum game.
2. **Three players.** Even a constant-sum three-player game has equilibria with different payoffs
   that cannot be exchanged. A player cannot secure its equilibrium payoff by playing its
   equilibrium strategy if the others pick a different equilibrium. The auction makes this
   concrete: whether middlehand or rearhand ends up defending next to forehand decides who is
   partners with whom. Conventions on bidding and play (as in Bridge) select among equilibria.
3. **Coalitions change every deal.** After the auction the game is 1 vs 2, but which two is
   endogenous.

So the Nash equilibria of the whole game exist but are neither unique nor have a common value.
An "optimal strategy for Skat" can only be defined relative to opponents (as on the leaderboard)
or after reducing the game to a two-sided zero-sum one.

### 2.2 The card play as a two-team zero-sum game

After the declaration the contract, the declarer and the bid are fixed. From then on the
declarer's payoff depends only on the card play. For the card play we use a zero-sum *surrogate*
payoff `u`: the declarer maximizes `u`, and both defenders minimize it. Three choices of `u` are
implemented (`--utility`):

| `u` | meaning | remark |
| --- | --- | --- |
| `points` | the declarer's final card points (0–120) | what the open-hand solver computes (`Skat.Solver`); the default here |
| `win` | 1 if the declarer wins (≥ 61, null: no trick), else 0 | the main payoff component in Seeger-Fabian |
| `score` | the declarer's Seeger-Fabian points (game value with matadors, schneider, schwarz, ±50) | what the declarer cares about; the defenders' +40 is a function of `win` |

The defenders' Seeger-Fabian payoff depends only on whether the declarer loses, while the
declarer's also depends on schneider and schwarz. So Seeger-Fabian makes the card play a
general-sum game. Making it zero-sum (the defenders minimize the declarer's score) is the
"paranoid" assumption of multi-player search (Sturtevant & Korf 2000). It is the standard model
for Skat and Bridge card play, and the one used by all engines here.

The game is then: chance deals the cards nobody has seen; the declarer (one player) plays against
a team of two players with *different information*, who cannot communicate except through the
cards they play. This is an **adversarial team game**.

### 2.3 Solution concepts for a team

Let `x_L`, `x_R` be the defenders' strategies (left defender `L` = the seat after the declarer,
`R` the other), and `y` the declarer's. With `u(y, x_L, x_R)` the expected payoff:

- **Nash equilibrium** of the three-player zero-sum-in-teams game. It exists but can be bad for
  the team (the defenders can be stuck in a miscoordinated equilibrium). It is not unique in
  value.
- **TME** (team-maxmin equilibrium; von Stengel & Koller 1997):
  `V_TME = min_{x_L, x_R} max_y u` with *independent* (uncorrelated) mixed strategies of the
  defenders. The value is unique, and the TME is the Nash equilibrium best for the team. But
  `max_y min_{x_L,x_R} u` can be smaller (the strategy set of the team is not convex), and
  computing it is NP-hard (Hansen et al. 2008; Basilico et al. 2017).
- **TMECor** (TME with correlation; Celli & Gatti 2018; Farina et al. 2018): the defenders may
  agree before the deal on a *distribution over joint pure plans*, e.g. a shared random seed, but
  do not exchange information during play. The team's strategy set is then the convex hull of
  the joint pure plans. The minimax theorem holds, so
  `V_TMECor = min_μ max_y u = max_y min_μ u`, and the declarer has an optimal *guarantee*. This
  is the concept that turns team card play into a two-player zero-sum game with a value.
- Communicating defenders (one player who sees both defenders' hands): a two-player game with
  perfect recall, solvable by one linear program (Koller, Megiddo & von Stengel 1996). It favours
  the team. Omniscient defenders (who see every card) favour it even more.

In declarer terms, these satisfy (proved in `scripts/research/endgame.py`'s docstring, checked by
its tests):

    V_omni ≤ V_comm ≤ V_TMECor ≤ V_TME,       V_omni ≤ E[V_DD],
    guarantee(any declarer strategy) ≤ V_TMECor ≤ best-response value(any defence).

`V_DD` is the open-hand (double-dummy) value of each deal. It is **not** a bound on `V_TMECor`:
it removes the declarer's uncertainty, which helps it, and the defenders', which hurts it.
Section 4.3 shows that in Skat endgames the second effect dominates.

Correlation is not unrealistic. The defenders' "shared random seed" is just a convention fixed in
advance ("lead the higher of two touching cards", "count signals"), and conventions are exactly
what human partners agree on before a session. But in the leaderboard's matches, two copies of an
engine defend together with the seeds `7 · dealSeed + seat`. Each copy knows its seat, so it can
recover `dealSeed` and its partner's seed: the copies share randomness and could correlate as in
TMECor, through their code and a common random draw (the house agent does not try). If they do
not, they play the same strategy without correlation, which restricts TME further: such a defence
is worth at most `V_TME` to the team, so its value for the declarer is at least `V_TME`.

### 2.4 Definitions used in the rest of this report

- **D1 (card-play game).** For a contract `C`, the declarer's seat and its hand after putting the
  skat away, the card-play game `G(C, H)`: chance deals the other 20 + 2 cards uniformly (a model;
  the real distribution depends on the auction), the declarer knows `H` and the skat it put away,
  each defender knows its hand, and every card played is public. Payoff `u` as in 2.2.
- **D2 (endgame game).** A position of a real game at the start of a trick with `k` tricks left
  defines `G_k`. Chance deals the cards unseen by the public uniformly among the deals consistent
  with the play so far (every seat's remaining cards; a seat that failed to follow suit holds no
  card of that suit), and otherwise as in D1. A variant makes the skat public (`--skat-public`),
  which is a smaller game in which the defenders know more.
- **D3 (value).** The value of a card-play game is its **TMECor value** `V_TMECor`, the declarer's
  max-min (= min-max) payoff against the correlated team.
- **D4 (distance from equilibrium).** For a declarer strategy, its *loss* is `V_TMECor` minus its
  guarantee (its payoff against the defenders' best joint response). For a defence (both defenders'
  strategies), its loss is the declarer's best-response payoff minus `V_TMECor`. Both are ≥ 0, and
  0 exactly for equilibrium strategies. Their sum is the exploitability of the profile.

### 2.5 What the leaderboard's score means for "value"

The leaderboard scores a submission by the duplicate difference Δ of Seeger-Fabian points per
seat-game against the house agent (`Skat.Arena`). For two engines A and B, Δ(A, B) = −Δ(B, A) by
construction, since every deal is played in all six seatings. So the duplicate match is a
**symmetric two-player zero-sum meta-game** between engines, with value 0. An "optimal engine" in
this sense would be a mixed engine with Δ ≥ 0 against every engine. It exists (finite symmetric
zero-sum game) but it is a different object from D3:

- It scores Seeger-Fabian points of all three seats, not the declarer's card points.
- In half the seatings an engine defends next to its own copy, so conventions that only copies
  share count as skill. That is a team of identical strategies that can share randomness through
  their seeds (2.3), not TMECor against arbitrary partners (cross-play, `skat-league crossplay`,
  measures this).
- The house agent is the reference. Δ against it measures improvement over a fixed opponent, not
  closeness to equilibrium: a strategy can beat the house by exploiting it while being
  exploitable itself.

The leaderboard's "Nash average" (`Skat/League/Ranking.lean`, Balduzzi et al. 2018) is a Nash
equilibrium of the *empirical* meta-game between the participants. It is not an equilibrium of
Skat.

## 3. The size of the game

From `scripts/research/sizes.py` (exact counts and an unbiased Monte Carlo estimator over 10,000
random playouts per game kind). Output: `docs/research/data/sizes.md`.

| quantity | count |
| --- | --- |
| deals 10/10/10/2 | 2,753,294,408,504,640 ≈ 2.75·10¹⁵ |
| hands of one seat | 64,512,240 (with the skat, 12 cards: 225,792,840) |
| valid bid values | 63 |
| public auction histories (bids, holds and passes; ISkO auction as in `Skat.Engine.auction`) | 1,162,144,876,643,701,751,872 ≈ 1.2·10²¹ |
| auction information sets (own hand × public history, upper bound) | ≤ 7.5·10²⁸ |
| card play of one contract: histories (nodes) | clubs 2.5·10³⁰ ± 0.7·10³⁰, grand 1.1·10³¹ ± 0.8·10³¹, null 3.6·10³⁰ ± 0.9·10³⁰ |
| card play of one contract: information sets of the player to move | clubs 1.6·10³⁰ ± 0.5·10³⁰, grand 6·10³⁰ ± 5·10³⁰, null 2.1·10³⁰ ± 0.6·10³⁰ |
| …of them the declarer's | clubs 7·10²⁹, grand 3·10³⁰, null 1·10³⁰ |
| …after 0 / 3 / 6 / 9 cards (clubs) | 1.5·10¹⁰ / 6·10¹² / 3·10¹⁵ / 2·10¹⁸ |

Method for the card play: draw a deal uniformly and play uniformly random legal cards. A path
drawn with probability `q` (the product of `1/legal moves`) contributes `N_deals/q` nodes at
each depth. It also contributes `N_deals/(q·|I|)` information sets, where `|I|`, the number of
deals the player to move cannot tell apart, is counted exactly by dynamic programming over the
suits with the voids shown so far. Both estimators are unbiased. Their variance is heavy-tailed,
so the intervals are indicative. Null is counted as if all ten tricks were played (the real game
stops at the declarer's first trick). Most information sets are near the end of the game, where
many moves are forced. The first decisions are few: forehand's first card has 1.5·10¹⁰
information sets, its own hand times the skat it put away.

The auction count is so large because a duel's history is any increasing sequence of the 63
values. Almost all of it is irrelevant: a strategy that looks only at the current value and who
passed loses little. That abstraction is not lossless, because the bid sequence carries
information about the bidders' hands.

**Comparison.**

| game | information sets | status |
| --- | --- | --- |
| heads-up limit hold'em | 3.2·10¹⁴ | essentially solved (exploitability < 1 mbb/g; CFR+, ~900 core-years; Bowling et al. 2015) |
| heads-up no-limit hold'em (20k stacks) | ~10¹⁶⁰ | superhuman via abstraction + subgame solving (Moravčík et al. 2017; Brown & Sandholm 2018); exploitability unknown |
| six-player no-limit hold'em | — | superhuman (Pluribus; blueprint 8 days on 64 cores; Brown & Sandholm 2019), no equilibrium guarantee |
| Bridge card play | not counted (5.4·10²⁸ deals) | engines: double-dummy + Monte Carlo (Ginsberg 2001), no equilibrium computation |
| **Skat card play, one contract** | **~10³⁰** | engines: PIMC, inference, learned policies (Kupferschmid & Helmert 2006; Buro et al. 2009; Rebstock et al. 2019; Edelkamp 2019, 2020) |
| **Skat endgames, k tricks left** | **10³–10⁵ (k = 2, 3)** | **solved exactly here** |

Skat card play is 3·10¹⁵–2·10¹⁶ times larger (in information sets) than the largest game solved so far. That game's lossless
reduction relied on suit isomorphisms. In Skat, only the three non-trump suits of a suit game, or
the four of a grand, are interchangeable, which divides the size by at most 6 or 24. So:

- **Not computable**: an exact equilibrium (or one with a certified small exploitability) of the
  card play of a contract, let alone of the whole game.
- **Computable**: exact equilibria of endgames with two tricks left (thousands of terminal
  histories, seconds), and with three tricks left when the instance is moderate (10⁴–10⁵
  terminal histories, minutes; section 4.4). Four tricks left with the skat hidden has up to
  14!/(4!³·2!) ≈ 1.3·10⁶ deals of the unseen cards, each with up to 10⁴ continuations. That is
  out of reach for the exact LP and MILP formulation used here, and would need CFR-type iterative
  methods.
- **Approximable**: the whole card play, with abstraction, sampling and search (section 5),
  without a certificate.

## 4. Bounds on the value, and exact endgame equilibria

### 4.1 What the open-hand solver gives, and what it does not

`Skat.Solver` computes the double-dummy value of a deal, where every seat sees every card. For a
position with hidden cards, engines average it over sampled deals: perfect information Monte
Carlo, PIMC (Ginsberg 2001; Kupferschmid & Helmert 2006). Frank & Basin (1998) named the two
reasons PIMC is not the imperfect-information solution:

- **Strategy fusion**: in each sampled deal the solver plays as if it knew the deal, so it may
  pick different cards in deals the player cannot tell apart. The average over deals is the value
  of a player who can choose its card *after* seeing the deal. `test_strategy_fusion` in the tests
  is a two-world null endgame where every deal is a sure win open-handed (value 1) but the real
  value is ½. The declarer must guess which suit is safe.
- **Non-locality**: the value of a node depends on parts of the tree outside its subtree, through
  the opponents' beliefs (which deals are likely given how they played) and through what they
  would have done elsewhere. A subgame cannot be solved in isolation. Endgame solving in poker
  needs "safe" re-solving for this reason (Burch et al. 2014; Brown & Sandholm 2017).

Long et al. (2010) explain why PIMC works well in trick-taking games despite both problems:
little hidden information is revealed late ("leaf correlation"), information is revealed through
play at a steady rate ("disambiguation"), and the outcome is smooth in the cards ("bias").
Section 4.3 measures this.

Which bounds are rigorous? Averaging `V_DD` over the deals is the value against **omniscient
defenders** only if the declarer is omniscient too. The declarer's maxmin value against
omniscient defenders is a lower bound on its TMECor value, and it is at most `E[V_DD]` (one LP,
`omni` below). No upper bound of this kind is cheap. An upper bound needs a defence and the
declarer's best response to it.

### 4.2 The endgame tool

`scripts/research/endgame.py` (Python, numpy and scipy/HiGHS; no network; run with `python3 -I`)
takes a position at the start of a trick with `k` tricks left, cut from the records of
`skat-research games` (play-league deals and set-ups, three house agents). It builds the endgame
game D2 over all consistent deals of the unseen cards, with the information sets of each seat
(own cards plus public history; the declarer also knows the skat it put away). It computes, all in
declarer card points (or win probability):

| column | what | how |
| --- | --- | --- |
| E[DD] | average open-hand value | backward induction per deal |
| omni | declarer vs omniscient defenders | sequence-form LP (Koller et al. 1996) |
| comm | declarer vs communicating defenders (pooled hands) | sequence-form LP |
| relaxed | declarer vs the correlation-plan relaxation of the team | LP over products `w(a,b) = x_L(a)·x_R(b)` of sequence pairs with the von Stengel–Forges splitting constraints (von Stengel & Forges 2008; Farina et al. 2021): a lower bound on TMECor |
| TME ≤ | best uncorrelated defence found | alternating LPs, each defender's best mixed plan against the other's: an upper bound on TMECor and TME |
| TMECor | exact | if relaxed = TME ≤, done; else column generation (master LP over joint pure plans, pricing by alternating best responses and an exact MILP team best response over the same product variables with binary marginals), until the lower and upper bound meet |
| PIMC decl. / def. | idealized PIMC: every consistent deal, uniform weights, open-hand values, ties to the lowest card | its guarantee (MILP best response of the team) / the declarer's best response to it |
| house decl. / def. | the leaderboard's house agent (`skat-house`, PIMC with 8 sampled worlds and inference), asked over the engine protocol at every information set of the endgame, with the game's tricks before it and the auction it saw in the game (below); 4 seeds, giving a behaviour strategy | as for PIMC |

A TMECor value is *exact* when a lower bound (relaxation, MILP-checked declarer guarantees) and
an upper bound (an explicit defence and the declarer's best response) agree to a relative
10⁻⁶·max(1, |v|) (column generation stops at 10⁻⁷·max(1, |v|)). When column generation does not
close the gap within the time limit (120 s at two tricks, 60 s at three), the position is
reported as *bracketed*, and the midpoint enters the averages; sections 4.4 and 6 give the widths. A
strategy's guarantee (the "decl." columns) is a number only when the team's best-response MILP
(time limit 120 s) is solved to optimality. Otherwise the tool records a bracket (the MILP's dual
bound and the better of its best plan and the TMECor upper bound), the tables list such
positions and leave them out of the means. In the data reported here every MILP was solved,
so every guarantee is a certified number. Moves with one legal card get no sequence of their
own, which shrinks every program severalfold.

**The auction the house agent sees.** The play league holds no auction (`Skat/League/Setup.lean`):
the harness picks the declarer and contract, and the agents are told that the declarer bid 18
and the other two seats bid nothing. `skat-research games` records this auction with each game,
and the tool passes it to the house agent, so it sees exactly what it saw when it played the game.
That auction is not one a real deal would produce, though: in a real game a seat that bids
nothing has a weak hand, here it is just not the seat the harness chose. The house agent's
inference reads it: `worldWeight` (`Skat/Knowledge.lean`) halves the weight of a world in which
a defender who bid nothing holds a hand that could bid 30 or more. So its beliefs are skewed by
the set-up, in the games and in the endgames alike.

Tests (`scripts/research/test_endgame.py`, in CI): rules (trick winner, legal cards, matadors and
score), a forced last trick whose value is computed by hand (67 = 60 + 21/3), a single-deal game
where every value equals the open-hand value, the strategy-fusion example (open-hand 1,
TMECor ½), TMECor and the team best response against brute force over *all* joint pure plans of
20 small games, and the inequalities of 2.3 on random endgames.

### 4.3 Results: two tricks left, the skat hidden

246 positions: every game of the first 100 deals of each game pattern of the play league with
tournament seed 1 (`skat-research games --deals 100`), cut after 8 tricks, except null games the
declarer had already lost. Null games are scored with `win`. Data:
`docs/research/data/k2-hidden.jsonl`.

Values (mean over positions, with the 95% interval of the mean). "decl." is the declarer
strategy's guarantee, "def." the declarer's best-response payoff against the defence, and
"house self-play" is three house agents against each other:

| tricks left | skat | utility | game | positions | exact | E[DD] | omni | comm | TMECor | TME ≤ | PIMC decl. | PIMC def. | house decl. | house def. | house self-play |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | hidden | points | grand | 100 | 100 | 60.940 ± 3.677 | 60.900 ± 3.677 | 60.990 ± 3.676 | 61.117 ± 3.673 | 61.118 ± 3.673 | 61.077 ± 3.671 | 61.160 ± 3.676 | 60.188 ± 3.711 | 62.135 ± 3.708 | 61.170 ± 3.709 |
| 2 | hidden | points | suit | 100 | 98 | 72.558 ± 3.151 | 72.498 ± 3.156 | 72.574 ± 3.154 | 72.650 ± 3.141 | 72.651 ± 3.141 | 72.597 ± 3.142 | 72.705 ± 3.137 | 71.740 ± 3.215 | 73.483 ± 3.112 | 72.847 ± 3.163 |
| 2 | hidden | win | null | 46 | 46 | 0.792 ± 0.041 | 0.792 ± 0.041 | 0.793 ± 0.040 | 0.797 ± 0.039 | 0.797 ± 0.039 | 0.797 ± 0.039 | 0.797 ± 0.039 | 0.796 ± 0.039 | 0.808 ± 0.037 | 0.807 ± 0.037 |

| tricks left | skat | utility | game | positions | E[DD] − TMECor | TMECor − comm | TMECor − relaxed | TME≤ − TMECor | TMECor − PIMC decl. | PIMC def. − TMECor | TMECor − house decl. | house def. − TMECor |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | hidden | points | grand | 100 | -0.177 ± 0.053 (76%) | 0.127 ± 0.036 (72%) | 0.000 ± 0.000 (3%) | 0.000 ± 0.001 (7%) | 0.041 ± 0.015 (43%) | 0.043 ± 0.012 (62%) | 0.929 ± 0.238 (83%) | 1.018 ± 0.176 (96%) |
| 2 | hidden | points | suit | 100 | -0.093 ± 0.059 (44%) | 0.076 ± 0.032 (34%) | 0.000 ± 0.000 (2%) | 0.000 ± 0.000 (4%) | 0.053 ± 0.023 (30%) | 0.054 ± 0.030 (40%) | 0.910 ± 0.230 (68%) | 0.832 ± 0.157 (79%) |
| 2 | hidden | win | null | 46 | -0.005 ± 0.003 (35%) | 0.004 ± 0.002 (35%) | -0.000 ± 0.000 (0%) | 0.000 ± 0.000 (0%) | -0.000 ± 0.000 (0%) | 0.000 ± 0.000 (0%) | 0.001 ± 0.001 (22%) | 0.011 ± 0.004 (54%) |

| tricks left | skat | positions | worlds (median, max) | terminals (median, max) | declarer infosets (median) | defender infosets (median) | seconds (median, max) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | hidden | 246 | 270, 2520 | 1560, 12240 | 1608 | 2265 | 1.72, 129.96 |

The second table shows paired differences per position, signed so that the expected sign is
positive, with the share of positions where the difference is nonzero. No difference that should
be nonnegative is below −10⁻⁶·max(1, |v|) in any position; "−0.000" is rounding of such
numerical noise. The third shows the sizes
of the games and the time per position (one core, everything included: the house agent's
answers, all LPs and MILPs).

How to read it (paired differences, card points; win probability for null):

- **Coordination.** The correlation-plan relaxation equals TMECor in 98% (suit) and 97% (grand)
  of positions, and then TME = TMECor. Where they differ, TMECor exceeds the relaxation by
  < 0.01, and the TME bound exceeds TMECor in 4–7% of positions by < 0.01. With two tricks to
  go, the defenders hardly need to correlate. Communication would help them more: TMECor − comm
  is 0.08 (suit) and 0.13 (grand) card points, nonzero in 34% and 72% of positions.
- **Open hands.** E[DD] − TMECor is −0.09 ± 0.06 (suit) and −0.18 ± 0.05 (grand). The open-hand
  average *underestimates* the declarer in 35% (suit) and 63% (grand) of positions and
  overestimates it in 9% and 13%. Late in the game the declarer knows more than each defender:
  it put the skat away, and its uncertainty is the split of 4 unseen cards, against 6 for a
  defender. In grand games, where the defenders hold more relevant cards, their ignorance costs
  them more. (Positions where everything is forced, 19% of suit and 4% of grand, have zero
  differences.)
- **PIMC.** Idealized PIMC (all consistent deals) loses 0.05 ± 0.02 (suit) and 0.04 ± 0.02
  (grand) as declarer, and 0.05 ± 0.03 and 0.04 ± 0.01 as the defenders. It plays exactly
  optimally as declarer in 70% (suit) and 57% (grand) of positions, and as the defenders in 60%
  and 38%. Strategy fusion and non-locality cost little two tricks from
  the end, which agrees with Long et al. (2010).
- **House agent.** It loses 0.91 ± 0.23 (suit) and 0.93 ± 0.24 (grand) card points as declarer,
  and 0.83 ± 0.16 and 1.02 ± 0.18 as the defenders. Its worst single positions lose 5 and 7
  points. In null endgames it loses 0.001 (declarer) and 0.011 (defenders) in win probability.
  In self-play it scores 0.20 (suit) above TMECor: its defence is the weaker side. See 4.5 for
  why it is so much worse than idealized PIMC (including the set-up's fixed auction, 4.2).

**Variants.** The same positions with the skat public (a different, smaller game, in which the
defenders also know the skat), and with the win payoff instead of card points
(`docs/research/data/k2-public.jsonl`, `k2-hidden-win.jsonl`):

| tricks left | skat | utility | game | positions | exact | E[DD] | omni | comm | TMECor | TME ≤ | PIMC decl. | PIMC def. | house decl. | house def. | house self-play |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | hidden | win | grand | 100 | 100 | 0.501 ± 0.071 | 0.500 ± 0.071 | 0.501 ± 0.071 | 0.502 ± 0.071 | 0.502 ± 0.071 | 0.502 ± 0.071 | 0.502 ± 0.071 | 0.502 ± 0.071 | 0.508 ± 0.071 | 0.507 ± 0.071 |
| 2 | hidden | win | suit | 100 | 100 | 0.743 ± 0.066 | 0.741 ± 0.066 | 0.742 ± 0.066 | 0.743 ± 0.065 | 0.743 ± 0.065 | 0.742 ± 0.066 | 0.745 ± 0.065 | 0.742 ± 0.065 | 0.749 ± 0.065 | 0.747 ± 0.065 |
| 2 | public | points | grand | 100 | 100 | 62.673 ± 3.459 | 62.637 ± 3.463 | 62.637 ± 3.463 | 62.741 ± 3.457 | 62.741 ± 3.457 | 62.729 ± 3.458 | 62.785 ± 3.462 | 61.722 ± 3.476 | 63.982 ± 3.534 | 62.935 ± 3.504 |
| 2 | public | points | suit | 100 | 100 | 73.920 ± 3.378 | 73.861 ± 3.385 | 73.861 ± 3.385 | 73.879 ± 3.384 | 73.880 ± 3.383 | 73.866 ± 3.385 | 73.911 ± 3.381 | 73.036 ± 3.482 | 74.663 ± 3.298 | 74.144 ± 3.373 |
| 2 | public | win | null | 46 | 46 | 0.764 ± 0.057 | 0.764 ± 0.057 | 0.764 ± 0.057 | 0.769 ± 0.056 | 0.769 ± 0.056 | 0.769 ± 0.056 | 0.769 ± 0.056 | 0.769 ± 0.056 | 0.784 ± 0.052 | 0.784 ± 0.052 |

| tricks left | skat | utility | game | positions | E[DD] − TMECor | TMECor − comm | TMECor − relaxed | TME≤ − TMECor | TMECor − PIMC decl. | PIMC def. − TMECor | TMECor − house decl. | house def. − TMECor |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | hidden | win | grand | 100 | -0.001 ± 0.001 (26%) | 0.001 ± 0.001 (18%) | -0.000 ± 0.000 (0%) | 0.000 ± 0.000 (0%) | 0.000 ± 0.000 (8%) | 0.000 ± 0.000 (9%) | 0.000 ± 0.000 (12%) | 0.006 ± 0.002 (56%) |
| 2 | hidden | win | suit | 100 | 0.000 ± 0.001 (14%) | 0.001 ± 0.001 (8%) | -0.000 ± 0.000 (0%) | 0.000 ± 0.000 (0%) | 0.001 ± 0.001 (7%) | 0.002 ± 0.002 (10%) | 0.000 ± 0.000 (6%) | 0.006 ± 0.003 (28%) |
| 2 | public | points | grand | 100 | -0.067 ± 0.057 (31%) | 0.104 ± 0.050 (24%) | -0.000 ± 0.000 (0%) | 0.000 ± 0.001 (1%) | 0.011 ± 0.013 (8%) | 0.044 ± 0.022 (21%) | 1.019 ± 0.294 (60%) | 1.242 ± 0.343 (80%) |
| 2 | public | points | suit | 100 | 0.041 ± 0.040 (11%) | 0.018 ± 0.019 (8%) | -0.000 ± 0.000 (0%) | 0.001 ± 0.001 (2%) | 0.013 ± 0.011 (8%) | 0.031 ± 0.029 (9%) | 0.843 ± 0.299 (42%) | 0.783 ± 0.214 (53%) |
| 2 | public | win | null | 46 | -0.005 ± 0.004 (13%) | 0.005 ± 0.004 (13%) | -0.000 ± 0.000 (0%) | 0.000 ± 0.000 (0%) | 0.000 ± 0.000 (0%) | 0.000 ± 0.000 (0%) | 0.000 ± 0.001 (7%) | 0.015 ± 0.010 (24%) |

| tricks left | skat | positions | worlds (median, max) | terminals (median, max) | declarer infosets (median) | defender infosets (median) | seconds (median, max) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | hidden | 200 | 270, 2520 | 1536, 12240 | 1580 | 2370 | 1.69, 9.96 |
| 2 | public | 246 | 12, 90 | 72, 720 | 74 | 195 | 0.15, 4.02 |

- With the skat **public**, the open-hand average *overestimates* the declarer in suit games
  (+0.04 ± 0.04, 11% of positions) and still underestimates it in grand games (−0.07 ± 0.06).
  Without the skat as hidden information the defenders know almost as much as the declarer,
  and strategy fusion on the declarer's side takes over. This confirms the explanation in 4.3.
  Communicating defenders here know every card (comm = omni).
- With the **win** payoff, almost every two-trick endgame is decided: all differences are below
  0.01 in win probability. Only the house agent's defence stands out (0.006 ± 0.002, in 28–56% of
  positions).

### 4.4 Results: three tricks left, the skat public

A sample of positions cut after 7 tricks from the same games, with the skat public (the
defenders know it, as in the variant of 4.3) and the same payoffs. The games are much larger
than at two tricks, so only a sample was run, in batches of 7 minutes on two cores: for each
game kind, the first positions in the order of the records (suit games 0–35, grand games 0–53,
null games 0–57 of the play league's deals). Of the 105 positions tried, 39 have more than
30,000 terminal histories and were skipped (median 52,400, up to 362,880; 6 suit, 19 grand and
14 null games), and 3 were cut off by the batch limit and not retried. That leaves **63 solved
positions**: 26 suit, 24 grand and 13 null games. The sample is small and biased towards the
simpler positions, especially in grand and null games; the intervals below are wide
accordingly. 12 of the 50 suit and grand positions are bracketed (60 s of column generation
was not enough); their brackets are below 0.02 card points except one of 0.15. Data:
`docs/research/data/k3-public.jsonl`.

| tricks left | skat | utility | game | positions | exact | E[DD] | omni | comm | TMECor | TME ≤ | PIMC decl. | PIMC def. | house decl. | house def. | house self-play |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 3 | public | points | grand | 24 | 19 | 59.577 ± 6.606 | 59.479 ± 6.609 | 59.479 ± 6.609 | 59.788 ± 6.583 | 59.789 ± 6.583 | 59.715 ± 6.591 | 59.980 ± 6.542 | 56.595 ± 6.582 | 62.167 ± 6.479 | 59.786 ± 6.678 |
| 3 | public | points | suit | 26 | 19 | 75.720 ± 7.189 | 75.451 ± 7.289 | 75.451 ± 7.289 | 75.597 ± 7.228 | 75.601 ± 7.227 | 75.516 ± 7.255 | 75.765 ± 7.174 | 72.458 ± 7.882 | 77.181 ± 6.855 | 75.082 ± 7.360 |
| 3 | public | win | null | 13 | 13 | 0.675 ± 0.127 | 0.674 ± 0.128 | 0.674 ± 0.128 | 0.679 ± 0.124 | 0.679 ± 0.124 | 0.678 ± 0.125 | 0.683 ± 0.122 | 0.674 ± 0.125 | 0.711 ± 0.116 | 0.705 ± 0.116 |

| tricks left | skat | utility | game | positions | E[DD] − TMECor | TMECor − comm | TMECor − relaxed | TME≤ − TMECor | TMECor − PIMC decl. | PIMC def. − TMECor | TMECor − house decl. | house def. − TMECor |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 3 | public | points | grand | 24 | -0.211 ± 0.124 (79%) | 0.309 ± 0.122 (67%) | 0.001 ± 0.001 (21%) | 0.001 ± 0.001 (21%) | 0.073 ± 0.054 (50%) | 0.192 ± 0.106 (75%) | 3.193 ± 0.993 (92%) | 2.379 ± 0.418 (96%) |
| 3 | public | points | suit | 26 | 0.123 ± 0.200 (46%) | 0.146 ± 0.146 (35%) | 0.003 ± 0.006 (27%) | 0.004 ± 0.006 (27%) | 0.081 ± 0.057 (35%) | 0.168 ± 0.105 (42%) | 3.139 ± 1.278 (65%) | 1.584 ± 0.608 (73%) |
| 3 | public | win | null | 13 | -0.004 ± 0.007 (31%) | 0.005 ± 0.007 (23%) | -0.000 ± 0.000 (0%) | 0.000 ± 0.000 (0%) | 0.000 ± 0.001 (15%) | 0.005 ± 0.006 (23%) | 0.005 ± 0.004 (46%) | 0.032 ± 0.023 (54%) |

| tricks left | skat | positions | worlds (median, max) | terminals (median, max) | declarer infosets (median) | defender infosets (median) | seconds (median, max) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 3 | public | 63 | 80, 560 | 8028, 29070 | 9356 | 22586 | 18.86, 160.64 |

- **Coordination** still matters little. The relaxation equals TMECor in 73–79% of positions,
  and the mean gap is 0.001–0.003 card points. Communication is worth
  more than at two tricks: TMECor − comm is 0.15 ± 0.15 (suit) and 0.31 ± 0.12 (grand), against
  0.02 and 0.10 with the skat public at two tricks.
- **Open hands.** In grand games the double-dummy average again *underestimates* the declarer,
  by 0.21 ± 0.12 card points (below TMECor in 15 of 24 positions, above in 4). In suit games
  the sign is not resolved: +0.12 ± 0.20 (below in 4, above in 8 of 26). Both are about three
  times the two-trick values with the skat public (−0.07 and +0.04), so the error of the
  open-hand value grows with the number of tricks left, as expected.
- **PIMC** (all consistent deals) loses 0.08 ± 0.06 (suit) and 0.07 ± 0.05 (grand) as
  declarer, and 0.17 ± 0.11 and 0.19 ± 0.11 as the defenders. As declarer that is 6.2 (suit) and
  6.6 (grand) times its two-trick losses with the skat public, as the defenders 5.4 and 4.4 times,
  but still within a quarter of a card point of equilibrium.
- **House agent.** It loses 3.1 ± 1.3 (suit) and 3.2 ± 1.0 (grand) card points as declarer, and
  1.6 ± 0.6 and 2.4 ± 0.4 as the defenders, up to 11 points in a single position. That is two
  to four times its two-trick losses with the skat public, while the number of worlds it samples stays at 8 (up to
  560 consistent worlds here). In null games it loses 0.005 (declarer) and 0.03 (defenders) in
  win probability.

Cost: a solved position took 19 s at the median and up to 161 s on one core (42 core-minutes
for the 63, in the re-run described in section 8), with up to 29,070 terminals, 9,400 declarer and 22,600 defender information sets
at the median. The positions beyond the cap are 2–12 times larger and would need the
column generation to run much longer, or a different method (section 7, step 3).
The comparisons with two tricks are between different sets of positions (the same games, cut a
trick apart), and the three-trick sample favours the simpler positions.

### 4.5 Exploitability of the engines

Measured in the endgame games, the house agent is about 20 times as exploitable as the idealized
PIMC, though both are PIMC with the same open-hand solver. The differences:

1. **8 sampled worlds** instead of all (up to 2,520 at two tricks). With few samples the estimate
   of each card's average value is noisy, and the agent picks the wrong card when two cards are
   close.
2. **Its prior.** The house agent weighs worlds by its hand-written inference from the whole game
   (`worldWeight` in `Skat/Knowledge.lean`: the declarer's game choice, its discards, and the
   auction), not uniformly. In the endgame game D2, chance *is* uniform, so a prior that differs
   from it costs points there. In a real game the house's prior might be closer to the truth than
   the uniform one. This is the non-locality of 4.1: the true value of an endgame depends on the
   beliefs that earlier play justifies, and **D2 with a uniform prior is a model, not the subgame
   of an equilibrium of the whole game**. Part of the house's prior is wrong even for the games it
   played: the play league's fixed auction (4.2) tells it that both defenders bid nothing, and it
   reads that as evidence against strong defender hands, which the harness never selected
   against. How much of the loss each part of the prior causes, and how much the sampling, was
   not measured.
3. Ties between cards of equal open-hand value are broken by the solver's move order.

A fair reading: in endgames of the play league's set-up the house agent is ~1 card point per
side from equilibrium play (against worst-case opponents in the uniform model). Exhaustive PIMC
with uniform weights is ~0.05 points from equilibrium, so sampling all worlds without the
inference would remove most of it in this model; whether that helps in real games, where the
auction is real and the inference has something to go on, is a separate question. Neither number says how far the house is from equilibrium *earlier* in the
game, where PIMC's problems grow (Long et al. 2010; Furtak & Buro 2013).

## 5. What is achievable for the whole game

**Card play of a contract (D1).** The card play is a two-team zero-sum game of ~10³⁰ information
sets. The routes that scale:

- *Team-to-two-player reductions.* TMECor equals the value of a two-player game between the
  declarer and a *coordinator* who sees only public information and, at each public state, picks
  a *prescription* (a card for every possible private hand of the defender to move). This is the
  public-team conversion of Carminati et al. (2022), and the team belief DAG of Zhang, Farina &
  Sandholm (2023). In Skat all actions are public, so the coordinator's beliefs factor into a set
  of possible hands per defender. But prescriptions are exponential in the number of hands, and
  even at two tricks a defender has up to C(8, 2) = 28 possible hands. These representations are
  exact but only for small games. The correlation-plan relaxation used here is exact in
  97–98% of two-trick endgames, so a relaxation-based method is a cheap approximation that comes
  with a per-instance certificate.
- *CFR with abstraction.* Run CFR+ / discounted CFR (Zinkevich et al. 2007; Tammelin 2014; Brown
  & Sandholm 2019b) on an abstraction of the card play: bucket the hands by features such as
  trumps held, aces and tens, and suit lengths, and keep the trick history exactly for the last
  tricks. Then add depth-limited subgame solving at play time (Brown, Sandholm & Amos 2018), with
  the exact endgame solver of this report as the leaf. For the team, CFR is run on the
  coordinator game, or with the team-as-one-player relaxation, which yields comm-type strategies
  that must then be decentralized. With Monte Carlo CFR (Lanctot et al. 2009), an abstraction of
  10⁹–10¹⁰ information sets per contract kind is feasible on one machine, the same scale as the
  Pluribus blueprint (8 days on 64 cores, Brown & Sandholm 2019a). Exploitability cannot be
  measured exactly in the real game: a best response over 10³⁰ information sets is out of reach.
  Local best responses (Lisý & Bowling 2017) and the endgame exploitability of 4.5 give lower
  bounds.
- *Deep counterfactual methods.* Deep CFR (Brown et al. 2019), single deep CFR (Steinberger
  2019), ReBeL (Brown et al. 2020) or Student of Games (Schmid et al. 2023) learn value and policy
  networks instead of tables. ReBeL's public belief states are a natural fit, because all actions
  in Skat are public. The belief is over the 22 hidden cards, factorized by the voids, and it is
  large (C(22, 10)·C(12, 10)·… deals) but structured. Cost: in the range of the published poker
  and Hanabi runs, 10⁴–10⁵ GPU-hours. The result is a strong policy, not a certified value.

**Auction and whole game.** The auction is a three-player general-sum game with signalling, so
equilibrium computation offers no guarantee there (section 2.1). The practical route, and the one
the leaderboard measures, is to fix the card-play policy and optimize the bidding against the
field by self-play or best-response dynamics on the duplicate meta-game (2.5). Over-bidding and
declaration in such a game can be made "optimal" against a fixed population only.

**An honest "value of Skat" statement** therefore reads like this:

> For contract C, with the declarer holding H after the skat, the card play under TMECor (the
> defenders may agree on a randomized joint plan beforehand), with the deals of the other 22 cards
> uniform and the declarer's card points as payoff, has value V(C, H). The engine E guarantees
> ≥ L(C, H) as declarer (its payoff against a best-responding defence), and the defence D
> concedes ≤ U(C, H). So V(C, H) ∈ [L, U].

Today L and U can be computed exactly only for the last two or three tricks (section 4), where
they meet at V. For whole games they can be *estimated* by playing E against an approximate best
response, for example a strong engine trained to exploit E, which gives an estimated upper bound
on E's guarantee rather than a proof. Averaging V(C, H) over the hands the play league deals
gives "the value of contract C for the declarer". The difference between the averaged double-dummy
value and V, which section 4.3 measured at two tricks, is the kind of correction such a statement
needs.

## 6. Limitations

- **Uniform prior.** Every endgame game deals the unseen cards uniformly among the consistent
  deals. The subgame of a real equilibrium has a prior shaped by the auction and the earlier play
  (non-locality, 4.1). The values here are the values of these endgame games, not of the real
  subgames, and the house agent's prior is "wrong" in them by construction.
- **No auction.** The games come from the play league's set-up: the harness picks the declarer
  and the contract, and every agent is told that the declarer bid 18 and the defenders bid
  nothing (4.2). The house agent saw that auction when it played the games and sees it again in
  the endgames, and its inference reads it as if the defenders had passed with weak hands. Its
  measured losses therefore mix sampling error, a prior that differs from the uniform one, and
  inference from an auction that never took place; they are not a measurement of the house
  agent in games with a real auction.
- **Public skat at three tricks** makes a smaller game, in which the defenders know the skat. Only
  positions with ≤ 30,000 terminal histories were solved (a bias towards simpler positions; the
  skipped ones are counted in 4.4).
- **Card points as payoff.** The `win` and `score` payoffs are implemented, but this report's
  tables use card points (and win for null). Equilibria for `score` can differ (schneider
  thresholds).
- **One opponent model.** Exploitability is measured against a worst-case *team* (TMECor). Against
  realistic defenders the house agent loses less.
- **Sample.** 100 deals per game pattern and one seed. Intervals are over positions, not over
  deals of whole games. The house agent's behaviour is estimated from 4 seeds per information set.
- **Brackets.** 2 of the 692 two-trick results (2 of the 246 positions with the skat hidden and
  card points, 0.8%) are bracketed rather than exact (gaps 0.0005 and 0.003), and 12 of the 50
  three-trick suit and grand positions (gaps < 0.02, one of 0.15). Every declarer guarantee is
  certified (its MILP was solved to optimality).
- **Three-trick sample.** 63 positions, the first of each game kind in record order, with the
  larger ones skipped (4.4). More positions under the cap cost about a core-minute each; the
  cost of the skipped, larger ones was not measured.

## 7. Next steps, ranked

| # | step | value | cost |
| --- | --- | --- | --- |
| 1 | Give the house agent more sampled worlds late in the game (all consistent worlds when there are few, e.g. ≤ 200) | may remove much of its ~1-point endgame loss (exhaustive PIMC with uniform weights loses ~0.05; how much of the loss is the sampling and how much the prior was not measured, 4.5) and is a small change to `Skat/AI/Pimc.lean` | a day; measure with this tool and a duplicate match |
| 2 | Run the tool with the `score` payoff and with priors from the house's inference instead of uniform | tells whether the endgame findings survive the real scoring and realistic beliefs | hours of compute; small code change (weights per world are supported by `Game`) |
| 3 | The three-trick positions beyond 30,000 terminals, and four tricks left: replace the exact LPs by CFR+ on the coordinator / relaxed team game, with exploitability from the MILP best response | first measurements where PIMC's errors are larger | a week; 10⁶–10⁷ terminal histories per position |
| 4 | Subgame re-solving in an engine: solve the last 2–3 tricks exactly at play time, with the beliefs of the engine's inference | a provably better endgame player; a leaderboard entry | 1–2 weeks; ~1 s per decision at two tricks with this Python tool, faster in Lean |
| 5 | Abstraction + MCCFR blueprint for one contract kind (e.g. grand), with depth-limited search | the first equilibrium-approximating Skat card player; estimates of V(C, H) | months; 10³–10⁴ core-days |
| 6 | Deep CFR / ReBeL-style training on public belief states | the scalable route to near-equilibrium play | months; 10⁴–10⁵ GPU-hours |

## 8. Reproducing the results

```sh
lake build skat-research skat-house
python3 -m venv /tmp/v && /tmp/v/bin/pip install numpy==2.4.6 scipy==1.17.1
/tmp/v/bin/python -I scripts/research/test_endgame.py      # the tests
scripts/research/run.sh /tmp/v/bin/python                   # data and tables (about an hour on 12 cores)
```

- `skat-research games` (`Research.lean`) plays the play league's deals with three house agents
  and writes the game records (`docs/research/data/games-seed1.jsonl`).
- `endgame.py solve RECORDS --left K [--skat-public] [--house BIN]` analyses the endgames,
  appends one JSON line per position, and skips positions already in the output, so shards
  (`--shard i/n`) and interrupted runs resume. `endgame.py table RESULTS…` prints the tables of
  this report.
- The committed three-trick data is a sample: `docs/research/data/k3-public.jsonl` was made
  with the `k3-public` step of `run.sh` restricted to one game kind at a time (`--games suit`,
  `grand`, `null`), two shards, and stopped after 7 minutes per batch (positions cut off are
  recorded as failed). Its 63 solved positions were then re-run with the current tool
  (`--positions`, two shards, batches of at most 8 minutes); the skipped and failed rows are
  those of the first run. `run.sh` itself solves all positions under the cap.
- `endgame.py solve --milp-limit S` sets the time limit of each team best-response MILP
  (default 120 s); `--positions grand/4@8,…` restricts a run to the named positions.
- `sizes.py` prints section 3.

## 9. References

- Balduzzi, D., Tuyls, K., Perolat, J., & Graepel, T. (2018). Re-evaluating evaluation. *NeurIPS 2018*.
- Basilico, N., Celli, A., De Nittis, G., & Gatti, N. (2017). Team-maxmin equilibrium: efficiency bounds and algorithms. *AAAI 2017*.
- Bowling, M., Burch, N., Johanson, M., & Tammelin, O. (2015). Heads-up limit hold'em poker is solved. *Science* 347(6218), 145–149.
- Brown, N., & Sandholm, T. (2017). Safe and nested subgame solving for imperfect-information games. *NeurIPS 2017*.
- Brown, N., & Sandholm, T. (2018). Superhuman AI for heads-up no-limit poker: Libratus beats top professionals. *Science* 359(6374), 418–424.
- Brown, N., & Sandholm, T. (2019a). Superhuman AI for multiplayer poker. *Science* 365(6456), 885–890.
- Brown, N., & Sandholm, T. (2019b). Solving imperfect-information games via discounted regret minimization. *AAAI 2019*.
- Brown, N., Sandholm, T., & Amos, B. (2018). Depth-limited solving for imperfect-information games. *NeurIPS 2018*.
- Brown, N., Lerer, A., Gross, S., & Sandholm, T. (2019). Deep counterfactual regret minimization. *ICML 2019*.
- Brown, N., Bakhtin, A., Lerer, A., & Gong, Q. (2020). Combining deep reinforcement learning and search for imperfect-information games. *NeurIPS 2020*.
- Burch, N., Johanson, M., & Bowling, M. (2014). Solving imperfect information games using decomposition. *AAAI 2014*.
- Buro, M., Long, J. R., Furtak, T., & Sturtevant, N. R. (2009). Improving state evaluation, inference, and search in trick-based card games. *IJCAI 2009*, 1407–1413.
- Carminati, L., Cacciamani, F., Ciccone, M., & Gatti, N. (2022). A marriage between adversarial team games and 2-player games: enabling abstractions, no-regret learning, and subgame solving. *ICML 2022*.
- Celli, A., & Gatti, N. (2018). Computational results for extensive-form adversarial team games. *AAAI 2018*.
- Edelkamp, S. (2019). Challenging human supremacy in Skat. *Proc. SoCS 2019*, 52–60.
- Edelkamp, S. (2020). Dynamic play via suit factorization search in Skat. *KI 2020*, LNCS 12325.
- Edelkamp, S. (2021). Knowledge-based paranoia search in trick-taking. arXiv:2104.05423.
- Farina, G., Celli, A., Gatti, N., & Sandholm, T. (2018). Ex ante coordination and collusion in zero-sum multi-player extensive-form games. *NeurIPS 2018*.
- Farina, G., Celli, A., Gatti, N., & Sandholm, T. (2021). Connecting optimal ex-ante collusion in teams to extensive-form correlation: faster algorithms and positive complexity results. *ICML 2021*.
- Frank, I., & Basin, D. (1998). Search in games with incomplete information: a case study using Bridge card play. *Artificial Intelligence* 100(1–2), 87–123.
- Furtak, T., & Buro, M. (2013). Recursive Monte Carlo search for imperfect information games. *IEEE CIG 2013*.
- Ginsberg, M. L. (2001). GIB: Imperfect information in a computationally challenging game. *JAIR* 14, 303–358.
- Hansen, K. A., Hansen, T. D., Miltersen, P. B., & Sørensen, T. B. (2008). Approximability and parameterized complexity of minmax values. *WINE 2008*.
- Koller, D., Megiddo, N., & von Stengel, B. (1996). Efficient computation of equilibria for extensive two-person games. *Games and Economic Behavior* 14(2), 247–259.
- Kuhn, H. W. (1953). Extensive games and the problem of information. *Contributions to the Theory of Games II*, 193–216.
- Kupferschmid, S., & Helmert, M. (2006). A Skat player based on Monte-Carlo simulation. *Computers and Games 2006*, LNCS 4630 (2007), 135–147.
- Lanctot, M., Waugh, K., Zinkevich, M., & Bowling, M. (2009). Monte Carlo sampling for regret minimization in extensive games. *NeurIPS 2009*.
- Lisý, V., & Bowling, M. (2017). Equilibrium approximation quality of current no-limit poker bots. *AAAI Workshop on Computer Poker and Imperfect Information Games*.
- Long, J. R., Sturtevant, N. R., Buro, M., & Furtak, T. (2010). Understanding the success of perfect information Monte Carlo sampling in game tree search. *AAAI 2010*.
- Moravčík, M., Schmid, M., Burch, N., Lisý, V., Morrill, D., Bard, N., Davis, T., Waugh, K., Johanson, M., & Bowling, M. (2017). DeepStack: expert-level artificial intelligence in heads-up no-limit poker. *Science* 356(6337), 508–513.
- Nash, J. (1951). Non-cooperative games. *Annals of Mathematics* 54(2), 286–295.
- Rebstock, D., Solinas, C., Buro, M., & Sturtevant, N. R. (2019). Policy based inference in trick-taking card games. *IEEE CoG 2019*. arXiv:1905.10911.
- Schmid, M., Moravčík, M., Burch, N., et al. (2023). Student of Games: a unified learning algorithm for both perfect and imperfect information games. *Science Advances* 9(46).
- Solinas, C., Rebstock, D., & Buro, M. (2019). Improving search with supervised learning in trick-based card games. *AAAI 2019*.
- Steinberger, E. (2019). Single deep counterfactual regret minimization. arXiv:1901.07621.
- Sturtevant, N. R., & Korf, R. E. (2000). On pruning techniques for multi-player games. *AAAI 2000*.
- Tammelin, O. (2014). Solving large imperfect information games using CFR+. arXiv:1407.5042.
- von Stengel, B. (1996). Efficient computation of behavior strategies. *Games and Economic Behavior* 14(2), 220–246.
- von Stengel, B., & Forges, F. (2008). Extensive-form correlated equilibrium: definition and computational complexity. *Mathematics of Operations Research* 33(4), 1002–1022.
- von Stengel, B., & Koller, D. (1997). Team-maxmin equilibria. *Games and Economic Behavior* 21(1–2), 309–321.
- Zhang, B. H., Farina, G., & Sandholm, T. (2023). Team belief DAG: generalizing the sequence form to team games for fast computation of correlated team max-min equilibria via regret minimization. *ICML 2023*.
- Zinkevich, M., Johanson, M., Bowling, M., & Piccione, C. (2007). Regret minimization in games with incomplete information. *NeurIPS 2007*.
- Deutscher Skatverband / International Skat Players Association. *Internationale Skatordnung* (ISkO), with the Seeger-Fabian scoring.
