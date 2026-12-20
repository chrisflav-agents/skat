#!/bin/sh
# skat-league play end to end: the command starts two engines (submission
# directories), prints the URL, and a scripted browser (client.py) plays the
# session through the HTTP transport. Run from the root of the repository.
set -eu
bin=${SKAT_LEAGUE:-.lake/build/bin/skat-league}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

session() {
  deals=$1
  shift
  "$bin" play --no-open --no-build --quiet --deals "$deals" --seed 3 "$@" > "$tmp/out" 2> "$tmp/err" &
  pid=$!
  i=0
  until grep -q '^  http://127.0.0.1:' "$tmp/out"; do
    i=$((i + 1))
    if [ "$i" -gt 300 ] || ! kill -0 "$pid" 2> /dev/null; then
      cat "$tmp/out" "$tmp/err"
      echo "skat-league play did not print its URL"
      exit 1
    fi
    sleep 0.1
  done
  url=$(sed -n 's/^  \(http:\/\/127\.0\.0\.1:[0-9]*\/?token=[0-9a-f]*\)$/\1/p' "$tmp/out")
  python3 -I tests/play/client.py "$url" "$deals"
  wait "$pid"
  cat "$tmp/out"
  grep -q "^$deals deal(s)" "$tmp/out"
}

echo "== full deals against two submissions"
session 3 --path tests/play/engine --path examples/random-python
echo "== the play league's games against the house agent and a submission"
session 2 --mode play --games suit,null --engine builtin:house --path examples/random-python
