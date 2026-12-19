# Skat

An implementation of the German card game Skat in [Lean 4](https://lean-lang.org/), following the
international Skat order (ISkO), with a fast open-hand solver, a playing engine and the harness of
the **Skat engine leaderboard**.

## Building

The toolchain is pinned in `lean-toolchain`; with [elan](https://github.com/leanprover/elan)
installed:

```sh
lake build        # all executables
lake test         # skat-test
```

| Executable | Purpose |
| --- | --- |
| `skat` | play against the engine in the terminal (`play`), watch it (`watch`), duplicate matches between agents (`arena`), a table for the haskweb web client (`table`) |
| `skat-test` | the test suite: rules, scoring, the solver against brute force, sampling, games, the protocol |
| `skat-bench` | solver benchmark; the checksum must not change when the solver is optimized |
| `skat-eval` | replay and evaluation against ISS game records, export of training data (`scripts/train.py`) |
| `skat-league` | the harness of the engine leaderboard |
| `reference-solver`, `skat-house` | the leaderboard entries of this repository (`examples/`) |

The library lives in `Skat/`: cards and rules (`Card`, `Rules`, `Contract`, `State`), the engine
(`Engine`, `Agent`, `Knowledge`), the open-hand solver (`Solver`), duplicate matches (`Arena`), the
AIs (`AI/`: heuristics, PIMC, inference, bidding, value networks), ISS records (`Iss`), the web
table (`Web`), and the leaderboard protocol (`Protocol`), SDK (`Sdk`) and harness (`League/`).

The Haskell implementation this project started from was removed in favour of the Lean one; it
can be found in the history up to commit `cf8c2bb`.

## Skat engine leaderboard

The leaderboard compares Skat engines written in any language. A submission is a program that
speaks a small JSON-lines protocol on stdin and stdout, specified in
[docs/protocol.md](docs/protocol.md) and [docs/protocol.schema.json](docs/protocol.schema.json).
It declares in its handshake

- its **capabilities**: `solve` (open-hand positions), `bidding` (auction, skat and declaration)
  and/or `play` (card play with hidden information): bidding and play can be implemented
  separately, and the harness fills in the other phase with the house agent;
- the **game types** it supports, coarse (`suit`, `grand`, `null`) or fine (`clubs`, `null-plain`,
  `grand-hand`, `suit-ouvert`, ...): it only gets positions and games of those types.

### Leagues and metrics

| League | Needs | What is measured |
| --- | --- | --- |
| open | `solve` | double-dummy positions: correctness against the reference solver `Skat.Solver`, time per position |
| play | `play` | card play in games whose declarer and contract the harness sets, against house agents |
| bidding | `bidding` | auction, skat and declaration; the house agent plays the cards |
| full | `bidding`, `play` | whole deals against house agents |

The match leagues are duplicate matches on the same deals (`Skat.Arena`): the submission in each
seat against two house agents and the house agent in each seat against two copies of the
submission. Every seat of every game is played by a fresh process of the submission, so copies of
it never see each other's hands and no process meets a deal twice. The score is the difference of
Seeger-Fabian points per seat-game, with its standard error. Every result is broken down by game type. For every submission the harness also reports the
time per decision (median and 95th percentile), the peak resident memory, the number of invalid
or missing answers, and the code size (non-blank lines and gzip-compressed bytes of the source).

The **house agent** (`Skat/AI/House.lean`) bids by rules of thumb and plays by perfect
information Monte Carlo with 8 worlds per card; it is deterministic for a seed.

### Submitting

> **Warning.** `skat-league run` and `conformance` execute arbitrary code: the `build` and `run`
> commands of every submission they are given, including registry entries from other people's
> repositories; `fetch` (and `run`) check those repositories out. Nothing is sandboxed yet, and
> network and memory limits are not enforced. Use the harness only in a disposable VM or container
> without credentials, never on a machine you care about.

Submissions live in their authors' own repositories; this repository only keeps the registry
[`submissions.toml`](submissions.toml).

1. Write a program that speaks the protocol. Lean programs can use the SDK `Skat.Sdk`, which turns
   an `Agent` or an open-hand solver into a protocol program
   (see [`examples/house`](examples/house) and [`examples/reference-solver`](examples/reference-solver));
   [`examples/random-python`](examples/random-python) is a complete submission in about 50 lines of Python.
2. Put a `skat-submission.toml` at the root of your repository:

   ```toml
   name = "my-engine"
   author = "Jane Doe"
   language = "Rust"
   protocol = 1
   capabilities = ["bidding", "play"]
   games = ["suit", "grand", "null"]
   # run in the repository root; may use the network to fetch dependencies
   build = "cargo build --release"
   # started with `sh -c` in the repository root
   run = "target/release/my-engine"
   # optional: what counts for the code size (default: the whole repository)
   code = ["src"]
   ```

   `capabilities` and `games` must agree with the handshake.
3. Test it locally with a checkout of this repository:

   ```sh
   lake build skat-league
   .lake/build/bin/skat-league conformance --path ../my-engine
   .lake/build/bin/skat-league run --path ../my-engine
   ```

   `conformance` runs the conformance suite (handshake, unknown messages, every declared
   capability on every supported game type, time limits, exit after `bye`); `run` runs the leagues
   your program can enter and prints the results table (`--json`, `--markdown` write them to
   files, `skat-league help` lists the options).
4. Open a pull request here that adds one entry to `submissions.toml`, pinned to a full commit:

   ```toml
   [[submission]]
   name = "my-engine"
   repo = "https://github.com/jane/my-engine"
   rev = "0123456789abcdef0123456789abcdef01234567"
   ```

   An update is a pull request that bumps `rev`. The harness checks the commit out (`git fetch` of
   that commit, no submodules, no hooks), runs `build` and then `run`.

### Fair play

- No network access while the program runs; the build may fetch dependencies. **Not enforced
  yet.**
- Time limit: 10 s per answer, 30 s for the start of the program and the handshake. A program
  that exceeds it is killed (with everything it started) and restarted; its answer is replaced by
  the house agent's and counted as a failure. Enforced.
- Memory: at most 2 GiB resident. The peak is measured and reported. **Not enforced yet.**
- Every seat of every game is a fresh process. A program must not keep state between tables or
  share anything with other processes (files, sockets, ...): copies of a submission at one table,
  or at the same deal in another seating, must not learn about each other. Today only the fresh
  processes are enforced; the containerised runs must also keep the processes of different seats
  apart (no shared writable files, no IPC). The open league uses one process for all its
  positions, which is harmless there: they are fully open.
- Deterministic for the `seed` the harness passes in `start`, no reading of files outside the
  submission directory, no interference with the harness or other submissions.
- Submissions are run as untrusted code: today on the maintainer's machine (in a disposable VM)
  or in CI for the examples of this repository only; containerised runs with fixed CPU and memory,
  no network and separated seat processes are planned, together with a static leaderboard page and
  scheduled tournaments.

### Running the leaderboard

> **Warning.** This builds and runs the code of every registry entry. Run it only in a disposable
> VM or container (see [Submitting](#submitting)); network and memory limits are not enforced
> yet.

```sh
.lake/build/bin/skat-league run --json results.json --markdown results.md
```

runs every registry entry in every league it can enter (`--only NAME,...`, `--leagues`,
`--games`, `--positions`, `--deals`, `--seed` narrow it down). Remote entries are checked out
under `.league/`.

## License

BSD-3-Clause, see [LICENSE](LICENSE).
