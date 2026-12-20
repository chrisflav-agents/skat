"""Check that two result files of `skat-league run` agree on everything but time, memory and when.

Usage:
  compare_results.py A.json B.json

Runs with the same seed must give the same games and scores, whatever
`--parallel` is; only the measured times, the peak memory, the build time and
the date of the run may differ.
"""
import json
import sys

MEASURED = {
    "time", "time_bidding", "time_play", "peak_memory_kb", "build_seconds", "date",
    # tournaments: wall-clock seconds of the jobs
    "seconds", "deal_seconds",
}


def strip(value):
    if isinstance(value, dict):
        return {k: strip(v) for k, v in value.items() if k not in MEASURED}
    if isinstance(value, list):
        return [strip(v) for v in value]
    return value


def diff(a, b, path="$"):
    if isinstance(a, dict) and isinstance(b, dict):
        for k in sorted(set(a) | set(b)):
            yield from diff(a.get(k), b.get(k), f"{path}.{k}")
    elif isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        for i, (x, y) in enumerate(zip(a, b)):
            yield from diff(x, y, f"{path}[{i}]")
    elif a != b:
        yield f"{path}: {json.dumps(a)} != {json.dumps(b)}"


def main(a, b):
    with open(a) as f:
        ra = strip(json.load(f))
    with open(b) as f:
        rb = strip(json.load(f))
    ra.pop("config", None)
    rb.pop("config", None)
    problems = list(diff(ra, rb))
    for p in problems[:20]:
        print(p)
    print("the results agree" if not problems else f"{len(problems)} differences")
    return 1 if problems else 0


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print(__doc__)
        sys.exit(2)
    sys.exit(main(sys.argv[1], sys.argv[2]))
