"""Plays random legal cards, but only after checking that it runs in the sandbox.

Every process (every seat of every game) checks at its start that it has no
network, cannot write outside /tmp, sees no file of another process in /tmp,
runs as a non-root user without capabilities and with no-new-privileges, and
has the harness's memory and process limits. If anything is missing it names
it on stderr and exits without answering the handshake.
"""
import json
import os
import random
import socket
import sys


def problems():
    found = []
    for host, port in [("1.1.1.1", 53), ("140.82.112.3", 443)]:
        try:
            socket.create_connection((host, port), timeout=2).close()
            found.append(f"network: connected to {host}:{port}")
        except OSError:
            pass
    try:
        socket.getaddrinfo("github.com", 443)
        found.append("network: DNS works")
    except OSError:
        pass
    try:
        with open("sandbox-probe-write-test", "w") as f:
            f.write("x")
        os.remove("sandbox-probe-write-test")
        found.append("filesystem: the submission directory is writable")
    except OSError:
        pass
    try:
        others = [n for n in os.listdir("/tmp") if n.startswith("sandbox-probe-")]
        if others:
            found.append(f"filesystem: /tmp is shared with other processes ({len(others)} files)")
        with open(f"/tmp/sandbox-probe-{os.getpid()}", "w") as f:
            f.write("x")
    except OSError as e:
        found.append(f"filesystem: /tmp is not writable ({e})")
    if os.getuid() == 0:
        found.append("user: runs as root")
    status = open("/proc/self/status").read().splitlines()
    fields = dict(line.split(":", 1) for line in status if ":" in line)
    if fields.get("CapEff", "").strip() != "0000000000000000":
        found.append(f"capabilities: {fields.get('CapEff', '?').strip()}")
    if fields.get("NoNewPrivs", "").strip() != "1":
        found.append("no-new-privileges is not set")
    for name, bad in [("memory.max", "max"), ("pids.max", "max")]:
        try:
            value = open(f"/sys/fs/cgroup/{name}").read().strip()
            if value == bad:
                found.append(f"limits: no {name}")
        except OSError:
            found.append(f"limits: cannot read {name}")
    return found


def main():
    found = problems()
    if found:
        for p in found:
            print(f"sandbox-probe: {p}", file=sys.stderr)
        sys.exit(1)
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
            if kind == "start":
                rngs[(msg.get("table"), msg.get("seat"))] = random.Random(msg.get("seed", 0))
            continue
        answer = {"id": msg["id"]}
        if kind == "hello":
            answer.update(protocol=1, name="sandbox-probe", author="Christian Merten",
                          capabilities=["play"], games=["suit"])
        elif kind == "play":
            rng = rngs.setdefault((msg["table"], msg["seat"]), random.Random(0))
            answer["card"] = rng.choice(msg["legal"])
        else:
            answer["error"] = f"unsupported request {kind}"
        sys.stdout.write(json.dumps(answer) + "\n")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
