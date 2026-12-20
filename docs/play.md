# Playing against engines: the browser transport

`skat-league play` seats you at a table with two engines on your own machine.
The engines are the same programs as on the leaderboard: submissions speaking
[protocol v1](protocol.md), started as local processes (or in containers with
`--sandbox docker`), or the built-in house agent. The Lean engine of this
repository is the referee: it deals, runs the auction, the skat and the card
play and scores every game exactly as the leagues do.

Your seat is just another player speaking protocol v1. `skat-league play`
runs a small HTTP server on `127.0.0.1` that forwards the messages of your seat
to the page in the browser and the page's answers back. This document
describes that transport, so that other front ends can be written against it.

- [Starting](#starting)
- [Security](#security)
- [Endpoints](#endpoints)
- [Messages](#messages)
- [Errors and disconnects](#errors-and-disconnects)
- [Engines that fail](#engines-that-fail)
- [Stopping](#stopping)

## Starting

```sh
lake build skat-league
# you against two house agents
.lake/build/bin/skat-league play
# against the house agent and a registry entry, in containers
.lake/build/bin/skat-league play --engine builtin:house --engine faustregel --sandbox docker
# against two submissions in local directories
.lake/build/bin/skat-league play --path examples/house --path examples/random-python
```

The command prints a URL like

```
http://127.0.0.1:41637/?token=4c1f0e...
```

and opens it in the browser (unless `--no-open`). Options:

| Option | Meaning |
| --- | --- |
| `--engine SPEC` | an engine (repeatable, at most two): a registry name from `submissions.toml`, `path:DIR` for a submission directory, or `builtin:house` for the house agent. Missing engines are house agents. |
| `--path DIR` | the same as `--engine path:DIR` |
| `--mode full` | full deals: auction, skat, declaration, card play (the default) |
| `--mode play` | as in the play league: the harness fixes declarer and game (of the patterns of `--games` in turn, default `suit,grand,null`), you only play cards |
| `--deals N` | end the session after `N` deals (default: play until you quit) |
| `--seed N` | the deals of the session (default: random) |
| `--port N` | the port (default: any free port) |
| `--no-open` | do not open the browser |
| `--web DIR` | serve the page from `DIR` (`index.html`, `play.js`, `play.css`; default `web/play`) |
| `--human-timeout S` | let the house agent answer for you after `S` seconds without an answer (default: wait forever) |
| `--timeout MS`, `--hello-timeout MS`, `--sandbox`, `--docker`, `--memory-mb`, ... | as for `skat-league run` |

Run it in the root of the repository (the registry and the page are found
from there). Registry entries are fetched at their pinned commits and their
assets downloaded exactly as for `skat-league run`, and, as there, they run in
containers unless `--sandbox none`; `--path` directories run as local
processes unless `--sandbox docker`. An engine without the `play` and
`bidding` capabilities is refused; one without `bidding` leaves its auction to
the house agent, one without `play` its cards, and one that does not support
a game type its cards in that game, as in the leagues. Your seat moves on by
one every deal.

## Security

The server is meant for one browser tab on the same machine:

- It listens on `127.0.0.1` only.
- Every run makes a random token (256 bits). **Every request** must carry it,
  as the query parameter `token` or in the header `X-Skat-Token`. It is never
  put in a cookie. Requests without the right token get `403`.
- The `Host` header must be `127.0.0.1:PORT` or `localhost:PORT`, else `421`:
  this defeats DNS rebinding.
- A request with an `Origin` header must come from `http://127.0.0.1:PORT` or
  `http://localhost:PORT`, else `403`; so must a request whose
  `Sec-Fetch-Site` is `cross-site` or `same-site`. `POST` requests must have
  `Content-Type: application/json`, which a cross-site page cannot send
  without a CORS preflight that the server never grants.
- There is no endpoint that starts a program or chooses an engine: the engines
  are fixed on the command line.
- Responses carry `Cache-Control: no-store`, `Referrer-Policy: no-referrer`,
  `X-Content-Type-Options: nosniff`, `X-Frame-Options: DENY` and a
  `Content-Security-Policy` that only allows the page's own script and style.
- Request heads are limited to 16 KiB, bodies to 64 KiB, connections to 32 at
  a time (more get `503` at once; their requests are read and dropped for up to a
  second, so that the answer is not lost to a connection reset). A head with a line without a colon, or with
  more than one `Host`, `Content-Length` or `Origin` header, gets `400`.
- The token is compared in constant time.
- The token is in the URL, so it appears in the history of the browser and,
  briefly, in the command line of the program that opens the browser; anyone
  who can read those on your machine could join your seat. It is new every
  run and dies with the server.

## Endpoints

All paths take `?token=TOKEN` (or the header).

| Method and path | Response |
| --- | --- |
| `GET /` | the page (HTML) |
| `GET /play.js`, `GET /play.css` | its script and style sheet |
| `GET /events` | the messages of your seat as [Server-Sent Events](https://html.spec.whatwg.org/multipage/server-sent-events.html) |
| `POST /answer` | the answer to the pending request (body: one JSON object) |
| `POST /quit` | end the session after the current deal |

### `GET /events`

A `text/event-stream`. Every message the referee sends to your seat is one
event: `id` is its sequence number (from 1, increasing), `data` the message
as one line of JSON, exactly as a submission reads it on stdin:

```
id: 7
data: {"type":"bid","id":3,"table":"7c0e...","seat":1,"min":18,"hand":["CJ",...],"history":[0,0,0],"passed":[false,false,false],"values":[18,20,22,...]}

```

The server sends a comment line (`: ping`) every 15 seconds.

Where the stream starts:

- With a `Last-Event-ID` header (which `EventSource` sends when it
  reconnects) or a `last=N` query parameter: every message after `N`.
- Without: from the beginning of the current part of the session, which is
  the handshake while it is not answered yet, else the `start` of the current
  (or last) table. A page that is reloaded so gets the whole current deal
  again, including the pending request.

Several streams may be open at the same time; each gets every message.
Requests that are no longer pending when a stream gets to them (answered, in
this or another tab, or by the house agent after `--human-timeout`) are left
out, so a page never sees a request it need not answer, and the sequence
numbers may skip them.

### `POST /answer`

The body is the answer to the pending request, as a submission would write it
on stdout, e.g. `{"id": 3, "bid": null}` or `{"id": 9, "card": "HA"}`.

| Status | Meaning |
| --- | --- |
| `204` | accepted |
| `400` | not JSON, or an invalid answer (an illegal card, a discard of the wrong cards, a game you cannot declare, ...); the body is `{"error": "..."}` and the request **stays pending**: answer again |
| `409` | no request with this `id` is pending (it was answered already, or the session ended) |
| `413` | the body is longer than 64 KiB |
| `415` | the `Content-Type` is not `application/json` |

An answer with an `"error"` field, e.g. `{"id": 9, "error": "I give up"}`,
is accepted (`204`) whatever else it holds: as for an engine, it hands the
decision to the house agent.

### `POST /quit`

Ends the session after the current deal: a pending request of your seat and
all later ones of this deal are answered by the house agent, then the server
sends `bye`, prints the scores and exits. Like `/answer`, it needs
`Content-Type: application/json` (else `415`); the body is ignored, e.g. `{}`.
The response is `204`.

## Messages

The page gets exactly the messages of protocol v1 for a player with the
capabilities it declared in the handshake: `hello` (a request; answer like a
submission, e.g. `{"id": 0, "protocol": 1, "name": "browser", "capabilities":
["bidding", "play"], "games": ["suit", "grand", "null"]}`), then for every
deal `start`, `event`s, the requests `bid`, `hold`, `hand_game`, `discard`,
`declare` and `play`, and `end`, and at the end of the session `bye`. A page
that declares only `play` leaves the auction of its seat to the house agent.

The protocol lets the referee add fields and notification types that a
program ignores if it does not know them. For the browser seat it adds:

| Message | Extra field | Meaning |
| --- | --- | --- |
| `start` | `players` | display names of seats 0, 1, 2 (`"you"` for your seat) |
| `start` | `deal` | the number of the deal in the session, from 1 |
| `bid` | `values` | the valid bids from `min` upwards |
| `discard` | `skat` | the two cards picked up from the skat |
| `declare` | `games` | the game types you may announce (those you declared in the handshake whose `-hand` variant agrees with `hand_game`) |
| `end` | `points` | Seeger-Fabian points of seats 0, 1, 2 for this table |
| `notice` (notification) | `text` | something to show, e.g. an engine that failed and was replaced by the house agent |

`play` already carries `legal`, the cards you may play, and `tricks`, the
tricks so far; the page needs no rules of its own.

## Errors and disconnects

- The referee waits for your answer as long as it takes (or `--human-timeout`
  seconds): closing the tab, losing the connection or reloading the page does
  not end the session. Open the URL again and the stream starts with the
  current deal.
- An invalid answer is refused with `400` and the request stays pending, so the
  page can show the error and ask again. (An engine's invalid answer is
  replaced by the house agent's, as in the leagues.)
- When the session ends, the server sends `bye`, keeps serving for two seconds
  so that the page gets it, and exits. Requests after that fail to connect.
- If the server cannot accept connections, it logs why and, for a passing
  shortage (too many open files, an aborted connection, an interrupted call),
  tries again after 100 ms. Any other error ends the session: the house agent
  finishes the current deal for you and `skat-league play` exits with the
  error, instead of waiting for a page that can no longer reach it.

## Engines that fail

Engines are run exactly as in the leagues: every seat of every deal is a fresh
process with a handshake, every answer has a time limit (`--timeout`), and a
missing, late or invalid answer, a crash or a hang is replaced by the house
agent's answer for that decision, so the deal goes on. The page gets a
`notice` about it. An engine that never completes the handshake is refused at
the start.

## Stopping

Press Ctrl-C (or send `SIGTERM`) to stop at once. The engines run in process
groups and sessions of their own, so the terminal's interrupt reaches only
`skat-league play`; on `SIGINT` or `SIGTERM` it kills every engine process
(with everything it started, even a hung one) and removes its container, then
exits. This holds from the start of the first engine on: an engine that is
still in its handshake, or that does not exit after `bye` while it is being
closed, is killed too. It then exits with status 130 (`SIGINT`) or 143 (`SIGTERM`). `POST /quit` instead ends
the session after the current deal and prints the scores.

If `skat-league play` itself is killed with `SIGKILL` (or crashes), it cannot
clean up. Engine processes that do not exit when their standard input closes
are then left running, and containers stay behind. Remove the containers of
`skat-league` with

```sh
docker rm -f -v $(docker ps -aq --filter label=skat-league)
```
