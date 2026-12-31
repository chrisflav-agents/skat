#!/bin/sh
# Reproduces the data and tables of docs/research/nash-equilibrium.md.
#
#   scripts/research/run.sh [PYTHON]
#
# PYTHON must have numpy and scipy (e.g. `python3 -m venv v && v/bin/pip install numpy scipy`).
# Every step appends to its JSON-lines file and skips positions already in it, so an
# interrupted run continues where it stopped; the shards of a step run in parallel
# (SHARDS, default 12). The 2-trick step takes a few minutes, the 3-trick one about an hour
# on 12 cores.
set -eu
PY=${1:-python3}
SHARDS=${SHARDS:-12}
OUT=docs/research/data
mkdir -p "$OUT/shards"
lake build skat-research skat-house
.lake/build/bin/skat-research games --deals 100 --seed 1 > "$OUT/games-seed1.jsonl"
HOUSE=.lake/build/bin/skat-house

step() {  # name, then the options of `endgame.py solve`
  name=$1; shift
  i=0
  while [ "$i" -lt "$SHARDS" ]; do
    "$PY" -I scripts/research/endgame.py solve "$OUT/games-seed1.jsonl" --shard "$i/$SHARDS" \
      --house "$HOUSE" --house-seeds 4 --out "$OUT/shards/$name-$i.jsonl" "$@" 2>/dev/null &
    i=$((i + 1))
  done
  wait
  cat "$OUT"/shards/"$name"-*.jsonl | sort > "$OUT/$name.jsonl"
}

step k2-hidden --left 2
step k2-public --left 2 --skat-public
step k2-hidden-win --left 2 --utility win --games suit,grand
step k3-public --left 3 --skat-public --max-terminals 30000 --time-limit 60
rm -r "$OUT/shards"

"$PY" -I scripts/research/endgame.py table "$OUT"/k2-hidden.jsonl "$OUT"/k2-public.jsonl \
  "$OUT"/k2-hidden-win.jsonl "$OUT"/k3-public.jsonl > "$OUT/tables.md"
python3 -I scripts/research/sizes.py --samples 10000 > "$OUT/sizes.md"
