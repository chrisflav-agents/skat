# Rule-based engines

A **rule-based engine** decides every move by a fixed function of what its seat can see: no
search or simulation at decision time and no learned weights beyond a few hand-set constants.
Here it is written as ordered lists of rules `condition → action` in a small language (files
`*.skr`, "Skat rules"), which the referee of the leaderboard parses and interprets itself
(`Skat/RuleSet/`): no process, no container, the same answer for the same situation every time.
The first rule whose condition holds and whose action is legal decides; a default ends every list.

The point of the language is to measure how **complex** a rule of thumb is: every rule set has
an exact description length in bits (below), and the site plots it against the rule set's
strength, with the Pareto frontier of "simplest rules for a given strength".

The examples in [`rules/`](../rules) are classic rules of thumb of different sizes:

| Rule set | Rules | Bits | Play | Bidding | What it does |
| --- | --- | --- | --- | --- | --- |
| [`minimal`](../rules/minimal.skr) | 3 | 56 | 7 | 47 | the long suit game with six trumps; the lowest legal card |
| [`trump-out`](../rules/trump-out.skr) | 6 | 204 | 130 | 72 | the declarer draws trumps; take the trick if possible, else throw the poorest card |
| [`classic`](../rules/classic.skr) | 18 | 790 | 315 | 473 | grand, long suit and null by counting; draw trumps, cash sure winners, lead the long suit, Schmieren, win cheaply last |
| [`club-player`](../rules/club-player.skr) | 31 | 1767 | 838 | 927 | the classic rules with more care for null, hand games, void suits and the middle seat |

Bits is the whole rule set (what the full league charges), Play and Bidding the bits the play
and the bidding league charge (see [Complexity per league](#complexity-per-league)).
`skat-league rules rules/*.skr` checks rule files and prints these numbers.

## The language

```lisp
; author: Jane Doe
(game
  (when (and (>= (count (and hand jacks)) 3) (>= (count (and hand aces)) 2)) grand)
  (when (>= (count (and hand trumps)) 5) long-suit)
  (default pass))
(discard
  (default (poorest (minus hand trumps))))
(play
  (when (and declarer leading (any (and out trumps))) (highest (and hand trumps)))
  (when (and partner-winning (not declarer-to-play)) (richest (minus legal jacks)))
  (when last (lowest (and legal beats)))
  (default (poorest legal)))
```

A file is a sequence of S-expressions: `(`, `)`, words of letters, digits and `-+<>=`, and
comments from `;` to the end of the line. Comment lines at the very top of the form
`; key: value` are metadata (`author` is shown on the site). The top level holds up to four
**sections**, each at most once and in this order:

| Section | Decides | Actions |
| --- | --- | --- |
| `game` | the game to bid for, and to declare | `clubs`, `spades`, `hearts`, `diamonds`, `grand`, `null`, `long-suit`, `pass` |
| `hand` | play a hand game, or pick up the skat | `hand`, `pickup` |
| `discard` | a card to put away (asked twice) | a card set |
| `play` | the card to play | a card set |

Each section is a list `(when CONDITION ACTION) ... (default ACTION)`. A rule set needs `game`
or `play` rules; `hand` and `discard` need `game`. Its capabilities follow: `bidding` with
`game` rules, `play` with `play` rules. It supports every game type.

### Card sets

| Set | Cards |
| --- | --- |
| `hand` | the seat's cards (in `discard`: the twelve, then eleven cards left) |
| `legal` | the cards it may play (in the other sections: `hand`) |
| `trumps` | the trumps of the game: jacks and the trump suit, jacks in grand, none in null |
| `played` | every card played so far, the current trick included |
| `out` | the cards the seat has not seen: in the other hands or the unknown skat |
| `trick` | the cards of the current trick |
| `skat` | the skat, if the seat knows it (the declarer after picking it up) |
| `jacks`, `aces`, `tens`, `kings`, `queens`, `nines`, `eights`, `sevens` | all four cards of a rank |
| `clubs`, `spades`, `hearts`, `diamonds` | the plain cards of a suit: without its trumps (empty for the trump suit) |
| `lead` | the cards that follow the first card of the trick (its suit, or the trumps); empty when leading |
| `beats` | the cards that beat the card winning the trick so far; all cards when leading |
| `masters` | the cards that no card in `out` beats within their own suit or the trumps (a trump may still ruff a plain master) |
| `long-suit` | the plain cards of the suit the seat holds most plain cards of (ties: clubs, spades, hearts, diamonds) |
| `declarer-void` | the cards of the suits (or trumps) the declarer has shown out of; empty for the declarer |
| `partner-void` | the same for the partner; empty for the declarer |

Operations on sets: `(or S T ...)` (union), `(and S T ...)` (intersection), `(minus S T)`,
and the picks, which return one card (or none of an empty set): `(highest S)`, `(lowest S)` by
the order of the game (trumps above plain cards, then strength, then clubs above spades above
hearts above diamonds), `(richest S)` and `(poorest S)` by card points (ties: the lowest),
and `(longest S)`, `(shortest S)`: the cards of `S` in the suit (or the trumps) where `S` has
the most, or the fewest but at least one (ties: trumps, clubs, spades, hearts, diamonds).

### Numbers and conditions

Numbers: literals `0`, `1`, ..., `(count S)`, `(points S)` (card points), `(+ A B)`, `(- A B)`
(not below 0), and `trick-pos` (0 to lead, 1, 2 in the last seat), `tricks` (tricks completed),
`bid` (the value of the auction asked about, or the bid of the game), `my-points`, `their-points`
(card points of the tricks of the seat's side and of the other side; the declarer counts the skat
it put away).

Conditions: `(< A B)`, `(<= A B)`, `(= A B)`, `(>= A B)`, `(> A B)`, `(any S)` (S has a card),
`(and C D ...)`, `(or C D ...)`, `(not C)`, and `declarer`, `leading`, `last`,
`partner-winning` (a defender whose partner has the trick so far), `declarer-to-play` (a
defender before the declarer in this trick), `suit-game`, `grand-game`, `null-game`,
`hand-game` and `forehand`.

### What each section sees

* **`game`**, during the auction (ten cards, `bid` the value asked about) and when declaring
  (twelve cards after picking up the skat, ten for a hand game; `bid` the final bid). No game
  is set yet: the suits are their seven non-jack cards, `long-suit` the suit with the most of
  them, and `trumps` and the order are those of the long suit game. The seat bids (or holds)
  a value exactly when a rule names a game; `pass` passes.
* **`hand`**, after winning the auction: the game the `game` rules choose for a hand game, and
  the ten cards. Without `hand` rules the rule set always picks up the skat.
* **`discard`**, after picking up: the game the `game` rules chose for the twelve cards, which
  is also the game declared. The rules are asked twice, for one card each time.
* **`play`**: the game declared, and everything the seat has seen of the card play.

### Legality: falling through

A rule whose action is not legal falls through to the next rule, the default included:

* a card set action stands for its lowest card (the order above); it falls through if the set
  is empty or that card may not be played (`play`) or is not in the hand (`discard`);
* a game falls through if its value with the seat's cards does not reach `bid` (matadors from
  the cards the seat holds, no schneider; for a hand game with the hand level), so that the
  `game` rules choose among games worth the bid;
* `pass` falls through when declaring (the declarer cannot pass any more).

If even the default falls through, a fixed last resort decides: the lowest legal card, the
lowest card of the hand to put away, the suit game with the most trumps (ties: clubs, spades,
hearts, diamonds) to declare, and passing in the auction. The last resort also decides a
decision that runs out of its step budget (see [Bounds](#bounds)).

### What the language cannot express

The vocabulary is small on purpose, and some of what a player knows is not in it:

* **the auction**: a rule sees only `bid` (the value asked about, or the final bid) and
  `forehand`, not who bid or passed at which value, nor the seat's position in the auction
  beyond forehand. A defender cannot infer the declarer's hand from the bidding;
* **ouvert** games and **announcements**: rule sets never declare an ouvert game (grand,
  suit or null ouvert) nor announce schneider or schwarz; as a defender against an ouvert
  game (such as one the play league sets up) they do not see the declarer's open cards
  either: those stay in `out`, and `null-game` and the other conditions do not tell an
  ouvert game from a plain one;
* **history** beyond the sets above: which card a particular seat played in which trick is
  not available, only `played`, the current `trick` and the void suits of the declarer and
  the partner.

Rule sets that need these play without them; an extension of the vocabulary changes the bits
of every rule set (below).

## Complexity

### Exact: the bits of a rule set

`Skat.RuleSet.bits` is the length of a prefix code of the syntax tree; it does not depend on
names, spaces or comments:

* one bit per section (`game`, `hand`, `discard`, `play`) for whether it is there;
* in a rule list, per `when` a bit `0` followed by its condition and action, then a bit `1`
  followed by the action of the default;
* every symbol as its index in its class in `⌈log₂ n⌉` bits, for a class of `n` symbols:

  | Class | Symbols | n | Bits |
  | --- | --- | --- | --- |
  | card set | the 25 sets, the 6 picks, `or`, `and`, `minus` | 34 | 6 |
  | number | the 5 numbers, `count`, `points`, `+`, `-`, a literal | 10 | 4 |
  | condition | the 10 conditions, the 5 comparisons, `and`, `or`, `not`, `any` | 19 | 5 |
  | game action | | 8 | 3 |
  | hand action | | 2 | 1 |

* `and` and `or` take two arguments, then a bit `1` before every further one and a bit `0` at
  the end: `k` arguments cost `k − 1` bits;
* a literal `n` is the Elias gamma code of `n + 1`: `2 ⌊log₂ (n + 1)⌋ + 1` bits.

The code is a fair yardstick in the sense that every rule set has exactly one code word, every
choice the grammar leaves open costs the same within its class, and what is free is free for
everyone: the vocabulary itself, the default of each list, the last resorts, falling through
on an illegal action, and the check of a game action that its value reaches the bid (the
referee computes the value of the game with the seat's cards, matadors included, so a rule
need not). That check is a part of the fixed yardstick like the rest: it makes `game` rules
short, the same for every rule set. `Skat.RuleSet.encode` writes the code word and
`Skat.RuleSet.decode` reads it back; the tests check both on every example.
`(play (default legal))` is 11 bits: 4 for the sections, 1 for the default, 6 for `legal`. The
bits of the examples are pinned by the tests; a change of the vocabulary changes them all, so
results of different versions of the language are not comparable.

### Complexity per league

A league asks a rule set only for some of its decisions, and charges only the bits of the
sections it uses there (`Skat.RuleSet.leagueBits`, `complexity.league_bits` in the results):

| League | Rule set decides | Bits charged |
| --- | --- | --- |
| `play` | the card play | the `play` section |
| `bidding` | auction, hand game, skat and declaration | the `game`, `hand` and `discard` sections, and 2 bits for whether `hand` and `discard` are there |
| `full` | everything | the whole rule set, the four bits of which sections there are included |

The bits of each league are those of a code word of their own that can be read back: a rule
set of the play league always has `play` rules and one of the bidding league `game` rules, so
those need no bit for whether they are there, while `hand` and `discard` rules are optional.
(The play and the bidding bits of a rule set with all its sections add up to 2 less than the
full bits: the bits of whether `game` and `play` are there.)

The house agent plays the rest, the same for everyone, so a rule set is not charged for rules
it does not play.

### Side figure: compressed source

Every submission, rule set or program, also gets the size of its code: the bytes of its
declared source files (`code` in `skat-submission.toml`, the rule file for a rule set),
concatenated in path order and compressed by `gzip -9 -n`. For engines that are not rule sets
the site plots 8 × these bytes as their complexity, marked as such and the same in every
league: it measures the program text, an upper bound of a description of another kind, and is
not comparable with the exact bits of a rule set. An engine that declares no code files has no
such figure (the gzip header of nothing is not a size of a program). The behavioural
complexity (below) is a measure for any engine in the code of the rule language.

### Behavioural complexity: distilling an engine

An engine is a black box speaking the protocol, so its complexity cannot be read off its code.
`skat-league distill` measures it by imitation instead (`Skat/League/Distill.lean`,
`Skat/RuleSet/Distill.lean`): how many bits does a rule set need to make the same decisions?

1. **Decisions.** Per league, the engine plays a duplicate match against the house agent on
   fixed deals (those of `skat-league run` for the seed: by default 8 deals per game type in
   the play league, 48 in the bidding and the full league), and every decision the league asks
   of it is recorded with what its seat could see, in the terms of the rule language: bids and
   holds (`bid` the value asked about) and the declaration, which the `game` rules make; the
   hand game (`hand`); the two cards put away (`discard`); every card played (`play`). Every
   fourth deal (by its seed) is **held out**: every other of those is a **test** deal, the
   rest **validate**. At most 4000 decisions per section are kept (the
   first, in the order of the deals, seats and decisions), so the order is the same however
   many deals are played at a time.
2. **Trees.** For every section, decision trees are grown best first on the decisions of the
   other deals, up to 32 leaves: a leaf takes the action that agrees with the engine on most
   of its decisions, and the split (a condition) that gains most agreement is made next; each
   side of a split keeps at least 2 decisions. A leaf is scored as the rules decide: where its
   action falls through, the decision is taken to go on to the default (and to the last
   resort where that falls through too). Conditions and actions come from a fixed list of
   expressions of the rule language (below), ties going to the first, cheapest in bits.
3. **Rule lists.** A tree is a rule list of the language: for a node `t ? yes : no` the rules
   of `yes`, each with `t` added to its condition, come before those of `no`, so every leaf is
   one rule whose condition is the `and` of the tests answered yes on its path, and the last
   leaf (every test answered no) is the default. Rules, and parts of conditions, that lower
   neither the agreement on the training deals nor that of its weaker kind (for the `game`
   rules: bids and holds, or declarations) are dropped. Its bits are those of the code
   above (`Skat.RuleSet.bits`).
4. **Agreement.** The share of the held-out decisions where the rule list, run by the
   interpreter (falling through and last resort included), decides as the engine did: the same
   bid or pass, the same game (its kind: suit, grand or null; announcements and ouvert do not
   count, the language has none), hand game or not, the same two cards, the same card. For the
   `game` rules it is the lower of the agreement on bids and holds and on declarations, so
   that "always pass" does not reach a level by the many decisions of the auction alone. The
   `hand` and `discard` rules may also be left out (0 bits, the last resort decides), which is
   the first point of their curves. The `hand` and `discard` rules see the game as the
   interpreter gives it to them: the one the distilled `game` rules (of the same level) declare
   as a hand game on the ten cards, without the skat, and the one they declare on the twelve
   cards with the skat; so these two sections are fitted once per level, and nothing of the
   skat reaches the hand game decision.
5. **Complexity at a level.** For agreement level `q`, the section's rule list is the one with
   the fewest bits of the curve whose agreement on the validation deals is at least `q`; if
   none reaches it, the one with the highest agreement, and the level counts as not reached
   (shown as "> bits"). Choosing the cheapest of many points that reach `q` favours points that
   are lucky on these deals, so the agreement reported (tables, `test` in the results) is that
   on the test deals, which play no part in the choice, with a 95% Wilson interval (for the
   `game` rules the lower bounds of both kinds; `test_ci`, `null` for a section without
   decisions). A kind without decisions on the test
   deals is measured on the validation deals instead, one without those on the training deals.
   The agreement of an engine in a league (`agreement` of `behavioural` in the complexity block)
   is the lowest of its sections, and its band `agreement_ci` is `[min loᵢ, min hiᵢ]` of the
   sections' intervals `[loᵢ, hiᵢ]`: if every interval holds its section's agreement, the band
   holds the lowest one. A section's interval is itself the lowest bound of its kinds' 95%
   intervals, so the events of the union bound are all the kinds of decision with samples over
   all sections (`agreement_ci_kinds`, `m`), and the band holds with probability at least
   `1 − 0.05 m` (not an exact 95% interval). The bidding and full leagues have
   few decisions of the hand game and discard (one each per game won in the auction), so their
   intervals are wide; `--deals-bidding` and `--deals-full` narrow them. The
   engine's **behavioural complexity** in the league is the bits of the rule set made of these
   sections, as `RuleSet.leagueBits` charges it (the play league the `play` rules; the bidding
   league `game`, `hand` and `discard` with their 2 bits; the full league everything with its 4).
   The levels are **90%** (the primary one: charts and tables) and 95%. Higher levels mostly
   measure the tail of an engine's search, which a few dozen rules cannot follow; lower levels
   are reached by "always the lowest card" and the like.
6. **Strength kept.** The rule set of the primary level is played in the same league on the
   same deals as the engine was: its difference to the house agent, next to the engine's, says
   how much of the engine's strength the imitation keeps. Three quarters of these deals are the
   training deals, so the figure is optimistic for deals the imitation has not seen; the
   engine's own Δ on other deals is not measured, which a comparison on fresh deals would need.

Every distilled rule set is a rule file: `--skr DIR` writes them as
`DIR/ENGINE-LEAGUE-qLEVEL.skr` (with the engine and the agreement in its header), and the results
hold their text; `skat-league play --engine rules:FILE` plays one. Everything is
deterministic given the seed (the engines are deterministic for their seeds, the fit has no
randomness), and the runtime is bounded: the deals, at most 4000 decisions and 32 leaves per
section. The results are written after every engine, so a run cut short keeps the engines done. On the site the behavioural bits appear in the complexity charts as diamonds (hollow
if the level is not reached), next to the exact bits of rule sets and the gzip figure, with the
agreement of every section against the size of its rule list in a table.

```sh
.lake/build/bin/skat-league distill --path examples/random-python --rules rules/classic.skr \
  --skr distilled --json distill.json --parallel 8
.lake/build/bin/skat-league merge --shards shards --distill distill.json --json results.json
```

`distill` takes the registry (in the sandbox, as `tournament`), or `--path` and `--rules`, and
the house agent (`--no-house` leaves it out); `--deals`, `--deals-play`, `--deals-bidding`,
`--deals-full`, `--max-leaves`, `--max-positions` bound it, `--no-replay` does not play the
distilled rule sets. `merge` and `tournament` take `--distill FILE` and put the behavioural
bits into the `complexity` of every league (`behavioural` of a point) and the results of
`distill` into `distill` of the results.

The vocabulary of the imitation (`playConds`, `playActions`, `gameConds`, `handConds`,
`discardConds`, `discardActions` in `Skat/RuleSet/Distill.lean`):

| Section | Conditions | Actions |
| --- | --- | --- |
| `play` | every condition atom; `(any (and legal S))` for `S` among `trumps`, `beats`, `masters`, `lead`, `aces`, `tens`, `jacks`, `long-suit`, `declarer-void`, `partner-void`; trumps, aces and tens in the trick, masters in hand, trumps out, plain cards to play; counts of trumps in hand (1–5) and out (1–4), of cards that beat (2) and of masters (2, 3); `tricks` (2–8), points of the trick (4–20), `my-points` and `their-points` (31, 46, 61/60); `(= trick-pos 1)` | the cards of `legal` and of `legal` with `trumps`, `beats`, `masters`, `long-suit`, `aces`, `tens`, `declarer-void`, and without `trumps`, `beats`, `jacks`: each as itself (its lowest card), `highest`, `richest` and `poorest`; the shortest and the longest suit, the poorest card of the shortest plain suit, the highest of the longest |
| `game` | `forehand`, the skat known (declaring after picking it up); counts in hand of jacks (1–4), trumps of the long suit (3–8), aces (1–4), tens (1–3), the long suit (3–6), masters (1–6), jacks and aces (2–5), sevens to nines (3–6); points in hand (20–60); `bid` (20–72) | every game action |
| `hand` | `forehand`, the kind of game; counts of jacks, trumps, aces and masters; points in hand; `bid` | `hand`, `pickup` |
| `discard` | the kind of game; tens and aces in hand, tens that are not masters; counts of trumps (4–7), aces (1–3) and plain cards (4) | the cards of `hand`, without `trumps`, without `trumps` and `aces`, without `masters`: each as itself, `highest`, `richest`, `poorest`; of the shortest plain suit (also its poorest), the richest of the shortest suit without trumps and aces, the highest of the shortest and of the longest suit |

What the measure is, and is not:

* It is **behavioural**: the description length of an imitation of what the engine does on
  the positions it meets against the house agent, within this vocabulary, not a property of
  its program. An engine whose decisions the vocabulary cannot express gets large bits or
  does not reach the level within 32 rules per section; that is a statement about the engine
  *and* the vocabulary. The figure is in the same code as the exact bits of rule sets, but it
  is not exact: the trees are grown greedily and may miss a shorter rule list.
* For a rule set whose rules the vocabulary can express, distilling gives about its own bits
  (the tests distil engines with known rule sets and get their `play` and `game` rules back
  with their bits); a rule set with rules the vocabulary lacks, or with rules that rarely
  fire, can come out smaller: the rules that do not matter on these positions are not
  charged.
* The `hand` and `discard` rules are fitted to the engine's choices in the contexts the
  distilled rule set would see: the game its own `game` rules choose. Where those differ from
  the engine's game, the engine's hand game or discard may be hard to imitate; a distilled rule
  set that plays worse than the engine shows what the imitation misses.

## The searched frontier

The complexity charts plot the rule sets someone submitted; `skat-league frontier` searches the
rule language for the frontier itself (`Skat/League/Frontier.lean`, `Skat/RuleSet/Search.lean`):
for a ladder of **budgets** of bits per league (by default 8, 16, ..., 1024 bits in the play and
the bidding league and 16, ..., 2048 in the full league), the strongest rule set the league
charges at most that many bits for (`RuleSet.leagueBits`). The rule set of every budget is a
rule file, [`rules/frontier/LEAGUE-BUDGET.skr`](../rules/frontier), with its strength in its
header; [`rules/frontier/frontier.json`](../rules/frontier/frontier.json) has the results,
which the site draws as a line in the complexity chart of each league.

1. **Teachers.** Decisions labelled with a good action, on teacher deals of seeds of their
   own. The card play: games of the play league's set-ups (16 deals per game type by default)
   that the house agent plays against itself; at every decision with a choice the open-hand
   solver, which knows every hand, labels the cards of the best value for the seat's side (the
   declarer's card points with perfect play, or whether the null game is won). The bidding,
   hand game, discard and declaration: the house agent's decisions in the bidding league
   (48 deals), as `distill` records an engine's: there is no solver for the auction.
2. **Induction.** Decision trees grown on the labelled decisions, as `distill` grows them, but
   against the teacher's good actions instead of an engine's own (a card play rule agrees if it
   plays one of the best cards): every tree is a rule list with exact bits, and so is every
   default alone. For a budget, the **seeds** of the search are the induced rule lists that
   agree best with the teacher on the validation deals within the budget (in the bidding and
   full leagues with the bits shared between the sections in a few ways: the `game` rules
   within all or half of them, the `play` rules within a quarter, half or three quarters), the
   classic rule sets of [`rules/`](../rules) restricted to the league's sections where they fit,
   and the best rule set of the budget below.
3. **Search.** From the seed that scores best, a local search: every generation (24 by
   default) a few mutants (4) within the budget, each scored by its duplicate match against
   the house agent on the training deals (24 per game type in the play league, 128 in the
   others: with 48 the training and fresh scores differed by up to 14 points per seat-game,
   many times the standard error of the fresh ones, and the search overfitted them); the best replaces the current rule set if it is better by more than one standard
   error of their paired difference (deal by deal: only the deals where the two decide
   differently count; `--significance`), so that the search does not chase the luck of a few
   deals, or if it decides the same on every deal with no more bits. A mutation adds a rule of the vocabulary of the induction (or a whole rule of the
   induced trees), removes or swaps rules, replaces, extends, shortens or negates a condition,
   replaces an action or the default, changes a constant by 1 or 2, or adds or drops the
   `hand` and `discard` sections; up to four at a time. At the end, rules, parts of conditions
   and optional sections that do not lower the score are dropped.
4. **Selection.** The searches of the budgets are independent local searches, so a larger
   budget can end below a smaller one. The rule set of a budget is therefore the best (by the
   training score, then fewer bits) of all those found with at most that many bits, by whichever
   budget's search; `found_at` in the results says which. The line is thus never beaten by a
   rule set that fits its budget, and the same rule set can serve several budgets.
5. **Evaluation.** The rule set of every budget, and the classic rule sets as landmarks, play
   the league on **fresh deals** (32 per game type, 96), which play no part in the search: their
   difference to the house agent per seat-game there, with its standard error, is the strength
   the site shows. The training score is optimistic: the search chose the rule set for it.

Everything is deterministic given `--seed`: the deals, the house agent, the solver, the trees
and the mutations (drawn from a generator seeded by the seed, the league and the budget); the
matches played at the same time do not change their results. The runtime is bounded by the
deals, the budgets, the generations and the mutants per generation, not by a clock; the results
are written after every budget. A match against the house agent plays the same views of it
many times over (a mutant changes only some decisions), so its card play is remembered
(`AI.memoHouseAgent`, keyed by its view and the state of its generator, which is all it
depends on): the same games at a fraction of the time.

```sh
.lake/build/bin/skat-league frontier --parallel 4          # all leagues, into rules/frontier
.lake/build/bin/skat-league frontier --leagues play --budgets-play 16,64,256 --generations 8 \
  --out /tmp/frontier
```

`frontier` runs no submission: only rule sets, which the referee interprets, and the house
agent. `--rules FILE` replaces the landmarks; `--deals-LEAGUE`, `--fresh-deals-LEAGUE`,
`--teacher-deals-play`, `--teacher-deals-bidding`, `--budgets-LEAGUE`, `--generations`,
`--children` and `--significance` set the effort. `merge --frontier FILE` puts the results into those of a
tournament, after checking every rule set: it must parse within the bounds below, enter its
league and have the bits the results say, within its budget; what fails is left out.

What the searched frontier is, and is not:

* A **lower bound** of the true frontier, within the language: a local search ends in a local
  optimum, and a budget's rule set is only as good as the search found. A submitted rule set
  above the line is a better rule of thumb than the search found for its bits.
* Within the **vocabulary of the search**: the conditions and actions it draws are those of the
  induction (see the table above) and their constants, not every expression of the language.
  The yardstick is the code of the language; the vocabulary decides what the search can find.
* Measured on **samples**: the training deals decide the search, so the rule set of a budget
  is chosen among many for a small advantage there that partly does not carry over (the
  training score is above the fresh one). The fresh deals measure it without that bias, with
  a standard error of a few points per seat-game; neighbouring budgets within two standard
  errors are not told apart. The selection is by the training score, so on the fresh deals a
  rule set can still be beaten by one with fewer bits: the site draws only the points that no
  other point beats (at most its bits and at least its strength) as the line, and greys the
  rest. The teachers are samples
  too: a few hundred decisions per section.
* Against the **house agent**: the score is the difference of a duplicate match against it,
  like the ratings, but on other deals, so the line compares with the classic landmarks on the
  same fresh deals exactly and with the ratings of the tournament only roughly.

## Bounds

Rule sets come from anyone's repository, and the referee parses and interprets them itself,
without a sandbox. So it bounds both (`Skat.RuleSet.Limits`, `Skat.RuleSet.defaultSteps`):

| Bound | Limit | Then |
| --- | --- | --- |
| size of the file | 64 KiB | refused, before the file is read |
| nodes (words and lists) | 5000 | refused |
| lists nested in lists | 24 deep | refused |
| rules, defaults included | 256 | refused |
| steps of one decision (one per node of an expression evaluated) | 5000 | the last resort decides; counted as an invalid answer of the league |

A refused file gets a message naming the bound (and the place, for nodes and depth); a
registry entry that is refused has an error in the results like a submission that does not
build. The reader does not recurse: it is a loop with a stack of the open lists, and refuses
the file as soon as that stack is deeper than the bound. The parser and every function on the
syntax tree recurse once per nested list, so at most that deep. The examples are far inside
every bound: the largest has 325 nodes.

A decision evaluates every node of its list at most once (the condition of a rule, then its
action), and every node it evaluates is a word or a list of the file, so a rule set within the
bound of nodes never runs out of steps. The step budget, as large as that bound, guards the
interpreter against rule sets made in another way than by reading a file (the tests build
larger ones). The hand game decision (the game, then hand or not) and the discard (the game,
then two cards) take several budgets, one per step; a decision that runs out in any of them
counts once.

## Rule sets in the leagues

A rule set is submitted like an engine, as an entry of [`submissions.toml`](../submissions.toml)
with `kind = "rules"`: either a file of this repository

```toml
[[submission]]
name = "rules-classic"
kind = "rules"
path = "rules/classic.skr"
```

or a file in a GitHub repository at a pinned commit:

```toml
[[submission]]
name = "my-rules"
kind = "rules"
repo = "https://github.com/jane/my-rules"
rev = "0123456789abcdef0123456789abcdef01234567"
file = "rules/mine.skr"
```

`--rules FILE` adds a rule file to `run`, `tournament` and `crossplay` instead of the registry
(together with `--path`), named `rules-` and the file's name without `.skr` as in the registry
(`--rules rules/classic.skr` is `rules-classic`); `conformance --rules FILE` checks that it
parses, and `play` takes `--engine rules:FILE`. Two participants of the same name are refused. Rule sets play the match leagues (`play`, `bidding`, `full`; not the open
league) exactly like submissions: duplicate matches on the same deals, the house agent playing
every phase the league does not ask of them. Their decisions are timed like answers; they
cannot fail, but a decision out of steps counts as invalid. In a tournament every league reports, next to the ratings, a `complexity` block:
for every participant its bits (exact for rule sets: the bits of the league; 8 × gzip bytes
otherwise), its rating (points per seat-game better than the house agent), its mean
difference to the **best engine** of the league (the highest rating among the participants
that are not rule sets, the house agent included) on the same duplicate deals, and for a rule
set whether it is on the **Pareto frontier** of the rule sets (`pareto_rules`): no other rule
set has at most its bits and at least its rating. There is no frontier across rule sets and
programs: their figures measure different things. The site draws two charts per league, bits
against the rating and bits against the difference to the best engine.

Rule sets are participants of the tournament like any other: every pair with them is played,
so they take their part of the time budget of the leaderboard (`skat-league plan` counts them
among the entries, whose pairs grow with the square of their number), although they are not
built and play no open league (the plan charges them no setup).
