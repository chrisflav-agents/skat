# Skat engine protocol, version 1

A submission to the Skat engine leaderboard is a program that talks to the
harness (`skat-league`) over its standard input and output. The program can be
written in any language; this document and the JSON Schema
[`protocol.schema.json`](protocol.schema.json) are the whole interface.

- [Transport](#transport)
- [Notation](#notation)
- [Handshake](#handshake)
- [Open-hand positions: `solve`](#open-hand-positions-solve)
- [Tables: `start`, `event`, `end`](#tables-start-event-end)
- [Bidding: `bid`, `hold`, `hand_game`, `discard`, `declare`](#bidding)
- [Card play: `play`](#card-play-play)
- [End: `bye`](#end-bye)
- [Errors, limits and fallbacks](#errors-limits-and-fallbacks)
- [Leagues](#leagues)
- [Conformance](#conformance)
- [Versioning](#versioning)

## Transport

- Every message is one JSON object on one line (UTF-8, terminated by `\n`).
  The harness writes to the program's stdin and reads its stdout. Standard
  error is free for logging.
- Messages from the harness have a `type`. **Requests** also have an integer
  `id` and need exactly one answer; **notifications** have no `id` and must not
  be answered.
- The harness sends one request at a time and waits for its answer: the next
  message is written only after the answer arrived. An answer is an object with
  the `id` of the request and the fields listed for the request below.
- Write each answer as one line and flush stdout.
- Ignore unknown fields and notifications of unknown types: later minor
  versions may add them. Answer requests of unknown types with an error
  (`{"id": 7, "error": "unsupported request x"}`).
- The harness starts the program with `sh -c RUN` in the submission
  directory (see [skat-submission.toml](../README.md#skat-submission-toml)).
  On the leaderboard every process runs in a container of its own, without
  network, with fixed CPU, memory and process limits and a private writable
  `/tmp` only (see [Fair play](../README.md#fair-play)); stdin and stdout are
  the same as for a local process.
  In the match leagues (play, bidding, full) **every seat of every game is
  played by a fresh process**: it gets the handshake, one table (`start`, the
  table's events and requests, `end`) and `bye`. In the open league one
  process answers all positions; in the conformance suite one process may also
  get several tables, one after the other.
- **No state between tables or processes.** A program must not carry
  anything from one table to another, nor exchange information with other
  processes (files, sockets, shared memory, ...): two copies of a submission
  defending at the same table, or playing the same deal in another seating of
  the duplicate match, must play as if they knew nothing of each other. Doing
  otherwise is cheating. The sandbox enforces most of this (separate
  containers, no network); what it cannot see is still forbidden.
- If the program crashes, exceeds a time limit or gets out of step with the
  harness (a line on stdout that is not JSON, or an answer with the wrong
  `id`), it is killed and started again (with a new handshake) for the next
  request. Lines longer than 1 MiB are not accepted. Only write answers to
  stdout.

## Notation

| Thing | Notation | Examples |
| --- | --- | --- |
| Card | suit letter `C` `S` `H` `D` followed by rank `7` `8` `9` `10` `J` `Q` `K` `A` | `CJ`, `H10`, `D7`, `SA` |
| Set of cards | array of cards; the order carries no meaning | `["CJ", "H10"]` |
| Seat | `0` forehand, `1` middlehand, `2` rearhand | |
| Trick | `{"leader": SEAT, "cards": [CARD, ...]}`, cards in play order | `{"leader": 1, "cards": ["CA", "C7"]}` |
| Game type | `KIND` followed by a variant, see below | `clubs`, `grand-hand`, `null-ouvert` |
| Bid | a number from the bidding values (18, 20, 22, 23, 24, 27, ...) | |

**Game types.** `KIND` is one of `diamonds`, `hearts`, `spades`, `clubs`
(suit games), `grand` or `null`. The variants are

| Kind | Variants |
| --- | --- |
| suit and grand | *(plain)*, `-hand`, `-hand-schneider` (schneider announced), `-hand-schwarz` (schneider and schwarz announced), `-ouvert` (hand, schneider and schwarz announced, open) |
| null | *(plain)*, `-hand`, `-ouvert`, `-hand-ouvert` |

So there are 29 game types, for example `spades`, `grand-hand-schneider`,
`clubs-ouvert`, `null-hand`. Only these exact spellings are valid.

**Game patterns** say which game types a submission supports:

- a game type matches itself (`null-ouvert`);
- a bare kind matches **all variants** of that kind (`grand`, `null`, `hearts`);
- `suit` stands for any of the four suits (`suit` matches all suit games,
  `suit-hand` the hand games of every suit);
- `KIND-plain` matches only the plain game (`null-plain`, `suit-plain`).

## Handshake

The first message is always a `hello` request:

```json
{"type": "hello", "id": 0, "protocol": 1}
```

Answer with the protocol version you speak, a name, the capabilities you
implement and the game patterns you support:

```json
{"id": 0, "protocol": 1, "name": "my-engine", "author": "Jane Doe",
 "capabilities": ["bidding", "play"], "games": ["suit", "grand", "null-plain"]}
```

| Field | Meaning |
| --- | --- |
| `protocol` | must be `1` |
| `name` | non-empty; should equal the name in `skat-submission.toml` |
| `author` | optional |
| `capabilities` | non-empty subset of `solve`, `bidding`, `play` |
| `games` | non-empty list of game patterns |

Capabilities:

- `solve`: open-hand (double dummy) positions, the [open league](#leagues).
- `bidding`: the auction, taking the skat, putting away and declaring.
- `play`: card play with hidden information.

The harness only sends requests of the declared capabilities. Whatever a
submission does not implement is done by the [house agent](#house-agent).

## Open-hand positions: `solve`

All hands are known. The request describes a position of a game in progress:

```json
{"type": "solve", "id": 12, "game": "hearts", "declarer": 1,
 "hands": [["CJ", "H10", "HA"], ["SJ", "H7", "SA"], ["C7", "D8"]],
 "skat": ["D7", "S8"],
 "trick": {"leader": 2, "cards": ["DA"]},
 "declarer_points": 64, "declarer_tricks": 4, "defender_tricks": 2}
```

| Field | Meaning |
| --- | --- |
| `game` | game type |
| `declarer` | the declarer's seat |
| `hands` | remaining cards of seats 0, 1, 2 |
| `skat` | the two cards in the skat (put away, or untouched in a hand game) |
| `trick` | the current trick; the seat to move is `leader` plus the number of cards in it (mod 3) |
| `declarer_points` | card points the declarer has so far, **including the skat** in suit and grand games |
| `declarer_tricks`, `defender_tricks` | tricks taken so far |

Answer with the game-theoretic value under perfect play of all three players
(declarer maximizing, defenders minimizing), and optionally one optimal card
for the seat to move:

```json
{"id": 12, "value": 71, "card": "SA"}
```

`value` depends on the game type:

| Game types | `value` |
| --- | --- |
| suit and grand, except `-hand-schwarz` and `-ouvert` | the declarer's card points at the end of the game (0-120, including `declarer_points`) |
| null (all variants) | `1` if the declarer can avoid taking any further trick, else `0`; the position never has a declarer trick yet |
| suit and grand `-hand-schwarz` and `-ouvert` | `1` if the declarer can take all remaining tricks, else `0` |

The harness checks every value against its reference solver; a given `card`
must be legal and keep the value.

## Tables: `start`, `event`, `end`

For `bidding` and `play`, the submission sits at **tables**. Every message of
a table carries `table` (an opaque random string; it says nothing about the
deal) and `seat` (the submission's seat). A process plays one seat of a
table; `(table, seat)` identifies the player.

```json
{"type": "start", "table": "3f9a0c4e1b7d2a65", "seat": 2, "hand": ["CJ", "..."], "seed": 1234}
```

`start` opens a table: `hand` holds the seat's ten cards (in the play league
the declarer's hand after putting the skat away). `seed` is a number the
player may use to seed its random numbers, so that runs are reproducible.

Then `event` notifications report what happens at the table, as every seat
sees it:

| `event` | Fields |
| --- | --- |
| `bid` | `bidder` bids `bid` to `listener`, or passes (`"bid": null`). After two passes, forehand may still bid, with `bidder` = `listener` = 0. |
| `hold` | `listener` holds (`"hold": true`) or passes on the last bid of `bidder` |
| `passed_in` | all players passed; the table ends |
| `declared` | `declarer` plays `game`; `open` holds the declarer's cards in an ouvert game, else `null` |
| `played` | `player` played `card` |

```json
{"type": "event", "table": "3f9a0c4e1b7d2a65", "seat": 2, "event": "played", "player": 0, "card": "SA"}
```

`end` closes the table. `result` is `null` if the deal was passed in, else

```json
{"type": "end", "table": "3f9a0c4e1b7d2a65", "seat": 2,
 "result": {"declarer": 0, "game": "clubs", "bid": 20, "won": true, "overbid": false,
            "value": 36, "score": 36, "declarer_points": 74, "matadors": 2}}
```

`score` is the declarer's score (`value` if won, `-2 * value` if lost).
Tables are scored with Seeger-Fabian points: the declarer gets `score ± 50`,
each defender 40 if the declarer lost.

## Bidding

Requests to a player with the `bidding` capability. All of them carry the
table fields and the auction so far:

| Field | Meaning |
| --- | --- |
| `hand` | the player's cards (twelve for `discard`) |
| `history` | for seats 0, 1, 2: the highest value each bid or held so far (0 if none) |
| `passed` | for seats 0, 1, 2: whether it has passed |

| `type` | Extra fields | Answer |
| --- | --- | --- |
| `bid` | `min`: the smallest value you may bid | `{"bid": 20}` (at least `min`; other values are rounded up to the next valid bid) or `{"bid": null}` to pass |
| `hold` | `value`: the bid to hold | `{"hold": true}` or `{"hold": false}` (pass) |
| `hand_game` | `bid`: the auction is won at this value | `{"hand_game": true}` to play without picking up the skat |
| `discard` | `bid` | `{"discard": ["C7", "D8"]}`: two of the twelve cards in `hand` |
| `declare` | `bid`, `hand_game` | `{"game": "clubs"}`: a game type you support, whose `-hand` variant agrees with `hand_game` |

The auction follows the ISkO: middlehand bids to forehand, then rearhand to
the winner; if both pass, forehand may bid. A null game below the bid cannot
be played and is lost as the cheapest suit or grand game (ISkO 3.4.4).

## Card play: `play`

A request to a player with the `play` capability whenever it is to move:

```json
{"type": "play", "id": 40, "table": "b81e5d0c29f4a376", "seat": 1,
 "hand": ["CJ", "HA", "H7"], "legal": ["HA", "H7"],
 "declarer": 0, "game": "hearts", "bid": 18,
 "tricks": [{"leader": 0, "cards": ["SJ", "HJ", "CJ"]}],
 "trick": {"leader": 2, "cards": ["H10"]},
 "skat": null, "open": null, "auction": [18, 0, 0]}
```

| Field | Meaning |
| --- | --- |
| `hand`, `legal` | the player's cards and the ones it may play |
| `declarer`, `game`, `bid` | the contract |
| `tricks` | the completed tricks in order |
| `trick` | the current trick |
| `skat` | the cards the declarer put away, for the declarer of a game with skat pick-up; else `null` |
| `open` | the declarer's remaining cards in an ouvert game, else `null` |
| `auction` | `history` at the end of the auction |

Answer with a legal card: `{"id": 40, "card": "HA"}`.

The play request is self-contained, so a stateless player can ignore
`start`, `event` and `end`.

## End: `bye`

```json
{"type": "bye"}
```

The run (or the table) is over: exit (with status 0) within two seconds. End
of input on stdin means the same. The harness then stops the process group of
the program and everything the program started.

## Errors, limits and fallbacks

- An answer to a request may be `{"id": N, "error": "message"}` instead.
- The harness gives every answer a time limit (default 10 s; 30 s for the
  start of the program and the handshake). A program that exceeds it is
  killed (`SIGTERM`, then `SIGKILL` to its process group and everything it
  started) and restarted for the next request; after five restarts it is given
  up for the rest of the run. Notifications sent while the program was down
  are lost, so a restarted program can get requests of tables whose `start`
  it never saw; the requests carry everything needed to answer them.
- A missing, late, malformed or invalid answer (illegal card, wrong discard,
  unsupported game type, ...) is counted as a failure and replaced by the
  house agent's answer, so the game goes on. In the open league it counts as
  failed.

### House agent

The harness fills all seats and phases that the submission does not play
with the house agent (`Skat/AI/House.lean`): it bids and holds up to the
highest value of a game kind its hand looks playable for, never plays hand,
puts away and declares by rules of thumb, and plays cards by perfect
information Monte Carlo with 8 sampled worlds per decision. It is
deterministic for a seed.

### Game types a submission does not support

- Open and play leagues: the submission only gets positions and games of
  types it supports.
- Bidding and full leagues: the submission must only **declare** game types
  it supports (other declarations are invalid and replaced by the house
  agent's). When another player declares a game type the submission does not
  support, the house agent plays the submission's cards in that game (counted
  as *delegated*), but the submission still gets all notifications.

## Leagues

| League | Capabilities | Positions and games | Compared on |
| --- | --- | --- | --- |
| open | `solve` | positions of set-up games after 0, 3 and 6 random tricks | correctness (every answer is checked against `Skat.Solver`), then time per position |
| play | `play` | the harness fixes declarer and contract: the seat whose hand fits a game of the pattern best declares it, puts the skat away by rules of thumb, bid 18 | Seeger-Fabian points against the house agent |
| bidding | `bidding` | full deals with auction; the house agent plays the cards | Seeger-Fabian points against the house agent |
| full | `bidding`, `play` | full deals | Seeger-Fabian points against the house agent |

The match leagues are duplicate matches: every deal is played six times, with
the submission in each seat against two house agents and with the house agent
in each seat against two copies of the submission, so card luck cancels.
Every seat of every game is a fresh process, so no process sees a second hand
of the deal or meets the deal again. The
result is the difference in points per seat-game (with its standard error),
also broken down by game type.

The harness also reports per submission: time per answer (median, p95),
peak resident memory, code size (non-blank lines and gzip-compressed bytes of
the source), model size (bytes of the assets) and the number of failures.

## Submitting

A submission is a directory with a `skat-submission.toml` (see the README for
all of its keys). Files that do not belong in a Git repository, such as the
trained weights of a network, are declared as **assets**: files of a GitHub
release, pinned by their SHA-256, that the harness downloads and puts into the
submission directory before the build:

```toml
assets = [
  { path = "weights/joint.bin", url = "https://github.com/jane/my-engine/releases/download/v1/joint.bin", sha256 = "0123...cdef", size = 12345678 },
]
```

- `path`: where the file goes, relative to the submission directory: parts of
  letters, digits, `.`, `_`, `-` and `+` separated by `/`, no `.` or `..`
  part, no `.git` part, no absolute path; unique, and no asset inside another
  one. `path` must not be in the repository (tracked by Git), nothing else may
  exist there in the checkout (an untracked file with the right hash, from an
  earlier run, is kept) and no symbolic link may lie on the way.
- `url`: a GitHub release download,
  `https://github.com/<owner>/<repo>/releases/download/<tag>/<file>` (tag and
  file name of letters, digits, `.`, `_`, `-`, `+`); no other host. Directories of this repository (`path` entries of the registry) may
  instead give a file of this repository, relative to its root.
- `sha256`: the SHA-256 of the file (`sha256sum FILE`), 64 hex digits; mandatory.
- `size` (optional): the size in bytes, checked as well.

At most 32 assets, 100 MiB per file and 200 MiB in total (`--asset-max-mb`,
`--assets-max-mb`). The harness downloads them with `curl` over HTTPS only,
following redirects only to `github.com` and GitHub's release storage
(`release-assets.githubusercontent.com`, `objects.githubusercontent.com`),
with time and size limits; it checks the SHA-256 (and `size`) and keeps the
file in a cache by its hash (`.league/assets/<sha256>`). A download that fails
or a file with another hash fails the submission. The files are read-only;
the harness's image checks after `build` that they are unchanged. A
submission with its own `dockerfile` skips that check: the files it receives
are the pinned ones all the same, and since it controls its whole image
anyway, a check inside it would prove nothing. Assets do
not count for the code size: the leaderboard shows their total size as the
**model size**, and the results record the hash of every asset.

## Conformance

`skat-league conformance --path DIR` checks a program against this document:
the handshake (and that it agrees with `skat-submission.toml`), unknown
messages, every declared capability with positions and games of every
supported game type, games with a fresh process for every seat (and two seats
of the submission at one table), time limits and the exit after `bye`. With `--transcript FILE` it records every message; the
script `scripts/check_transcript.py FILE` validates such a transcript against
the JSON Schema.

## Versioning

The `protocol` number changes when a change would break existing programs.
New optional fields and new notification types do not change it; programs
must ignore what they do not know.
