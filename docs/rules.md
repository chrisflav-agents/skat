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
such figure (the gzip header of nothing is not a size of a program). A behavioural measure for
any engine is future work.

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
