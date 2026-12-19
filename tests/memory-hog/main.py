"""Answers the handshake, then allocates memory without bound at the first `play`."""
import json
import sys

hog = []
for line in sys.stdin:
    msg = json.loads(line)
    if msg.get("type") == "bye":
        break
    if msg.get("type") == "hello":
        print(json.dumps({"id": msg["id"], "protocol": 1, "name": "memory-hog",
                          "capabilities": ["play"], "games": ["suit"]}), flush=True)
    elif msg.get("type") == "play":
        while True:
            hog.append(b"x" * (64 * 1024 * 1024))
    elif "id" in msg:
        print(json.dumps({"id": msg["id"], "error": "unsupported"}), flush=True)
