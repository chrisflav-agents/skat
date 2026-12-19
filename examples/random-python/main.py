"""A minimal Skat leaderboard submission: random legal cards, suit games only.

Speaks the protocol of docs/protocol.md on stdin/stdout. It only implements
the `play` capability, so the harness bids for it, and it only supports suit
games, so it is only given suit games. Every table gets its own random
generator, seeded with the `seed` of its `start`, so runs are reproducible.
"""
import json
import random
import sys


def main():
    rngs = {}
    for line in sys.stdin:
        try:
            msg = json.loads(line)
        except ValueError:
            continue
        kind = msg.get("type")
        if kind == "bye":
            return
        if "id" not in msg:
            # notifications (start, event, end, ...) need no answer
            if kind == "start":
                rngs[(msg.get("table"), msg.get("seat"))] = random.Random(msg.get("seed", 0))
            elif kind == "end":
                rngs.pop((msg.get("table"), msg.get("seat")), None)
            continue
        answer = {"id": msg["id"]}
        if kind == "hello":
            answer.update(protocol=1, name="random-python", author="Christian Merten",
                          capabilities=["play"], games=["suit"])
        elif kind == "play":
            key = (msg["table"], msg["seat"])
            # a table whose start was missed (after a restart) gets seed 0
            rng = rngs.setdefault(key, random.Random(0))
            answer["card"] = rng.choice(msg["legal"])
        else:
            answer["error"] = f"unsupported request {kind}"
        sys.stdout.write(json.dumps(answer) + "\n")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
