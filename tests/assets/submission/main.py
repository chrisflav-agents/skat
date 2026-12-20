"""examples/random-python with an asset: random legal cards, suit games only.

It refuses to start unless the harness put the asset weights/model.bin into
place with the SHA-256 pinned in skat-submission.toml, and it seeds its
random generators with the asset's hash as well as the table's seed.
"""
import hashlib
import json
import random
import sys

MODEL = "weights/model.bin"
SHA256 = "573ec83c6cdf91f4a8a21d50ab5b8a24e2528f69648c86ab65c780cdb47c06ba"


def main():
    with open(MODEL, "rb") as f:
        digest = hashlib.sha256(f.read()).hexdigest()
    if digest != SHA256:
        sys.exit(f"{MODEL}: SHA-256 {digest}, expected {SHA256}")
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
                rngs[(msg.get("table"), msg.get("seat"))] = random.Random(f"{digest}:{msg.get('seed', 0)}")
            elif kind == "end":
                rngs.pop((msg.get("table"), msg.get("seat")), None)
            continue
        answer = {"id": msg["id"]}
        if kind == "hello":
            answer.update(protocol=1, name="asset-submission", author="Christian Merten",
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
