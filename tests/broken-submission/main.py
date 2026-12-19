"""A submission that breaks the protocol, to test the conformance suite.

It plays the first card of its hand even when that card is illegal, answers
unknown requests with nothing useful and ignores `bye`. `skat-league
conformance` must fail on it.
"""
import json
import sys

for line in sys.stdin:
    msg = json.loads(line)
    if "id" not in msg:
        continue
    kind = msg.get("type")
    if kind == "hello":
        answer = {"protocol": 1, "name": "broken", "capabilities": ["play"], "games": ["suit"]}
    elif kind == "play":
        answer = {"card": msg["hand"][0]}
    else:
        answer = {"ok": True}
    sys.stdout.write(json.dumps(dict(answer, id=msg["id"])) + "\n")
    sys.stdout.flush()
