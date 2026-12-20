#!/bin/sh
# skat-league play end to end: the command starts two engines (submission
# directories), prints the URL, and a scripted browser (client.py) plays the
# session through the HTTP transport. Run from the root of the repository.
set -eu
bin=${SKAT_LEAGUE:-.lake/build/bin/skat-league}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# start skat-league play in the background ($pid) and wait for its URL ($url)
start_session() {
  "$bin" play --no-open --no-build --quiet "$@" > "$tmp/out" 2> "$tmp/err" &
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
}

session() {
  deals=$1
  shift
  start_session --deals "$deals" --seed 3 "$@"
  python3 -I tests/play/client.py "$url" "$deals"
  wait "$pid"
  cat "$tmp/out"
  grep -q "^$deals deal(s)" "$tmp/out"
}

echo "== full deals against two submissions"
session 3 --path tests/play/engine --path examples/random-python
echo "== the play league's games against the house agent and a submission"
session 2 --mode play --games suit,null --engine builtin:house --path examples/random-python

echo "== an interrupted referee stops its hung engines"
mkdir "$tmp/hang"
cp tests/play/engine/engine.sh "$tmp/hang/"
sed 's/first-legal/hang/' tests/play/engine/skat-submission.toml > "$tmp/hang/skat-submission.toml"
for sig in INT:130 TERM:143; do
  expected=${sig#*:}
  sig=${sig%:*}
  # a long time limit: the engine of the first bid is still hanging when the signal comes
  start_session --deals 1 --seed 3 --timeout 60000 --path "$tmp/hang" --path "$tmp/hang"
  python3 -I tests/play/client.py "$url" hello
  # the engines run in sessions of their own, led by the children of the referee
  engines=$(ps -o pid= --ppid "$pid" | tr -d ' ')
  procs() { ps -eo pid=,sid=,args= | awk -v s=" $(echo $engines) " 'index(s, " " $2 " ") { print }'; }
  i=0
  until procs | grep -q 'sleep 1000'; do
    i=$((i + 1))
    if [ "$i" -gt 100 ]; then
      procs
      echo "no engine hangs"
      exit 1
    fi
    sleep 0.1
  done
  kill -"$sig" "$pid"
  status=0
  wait "$pid" || status=$?
  [ "$status" -eq "$expected" ] || { echo "SIG$sig: exit status $status"; exit 1; }
  grep -q '^interrupted: stopping the engines' "$tmp/err"
  i=0
  while [ -n "$(procs)" ]; do
    i=$((i + 1))
    if [ "$i" -gt 50 ]; then
      procs
      echo "FAIL: engine processes survived SIG$sig"
      exit 1
    fi
    sleep 0.1
  done
  echo "SIG$sig: exit $status, no engine process left"
done
