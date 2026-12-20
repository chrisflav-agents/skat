#!/bin/sh
# skat-league play end to end: the command starts two engines (submission
# directories), prints the URL, and a scripted browser (client.py) plays the
# session through the HTTP transport. Run from the root of the repository.
set -eu
bin=${SKAT_LEAGUE:-.lake/build/bin/skat-league}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# start skat-league play in the background ($pid)
start_referee() {
  "$bin" play --no-open --no-build --quiet "$@" > "$tmp/out" 2> "$tmp/err" &
  pid=$!
}

# start skat-league play in the background ($pid) and wait for its URL ($url)
start_session() {
  start_referee "$@"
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

# the processes of the engines: they run in sessions of their own, led by the
# children of the referee $pid (those of the moment `engines` is called)
engines() { engines=$(ps -o pid= --ppid "$pid" | tr -d ' '); }
procs() { ps -eo pid=,sid=,args= | awk -v s=" $(echo $engines) " 'index(s, " " $2 " ") { print }'; }

# wait until an engine of the referee $pid runs `sleep 1000`, send it signal $1,
# and check that it exits with status $2 and leaves no engine process ($3 says
# when the signal came)
interrupt_hanging() {
  i=0
  until engines && procs | grep -q 'sleep 1000'; do
    i=$((i + 1))
    if [ "$i" -gt 100 ] || ! kill -0 "$pid" 2> /dev/null; then
      procs
      cat "$tmp/err"
      echo "no engine hangs ($3)"
      exit 1
    fi
    sleep 0.1
  done
  kill -"$1" "$pid"
  status=0
  wait "$pid" || status=$?
  [ "$status" -eq "$2" ] || { cat "$tmp/err"; echo "SIG$1 $3: exit status $status"; exit 1; }
  grep -q '^interrupted: stopping the engines' "$tmp/err"
  i=0
  while [ -n "$(procs)" ]; do
    i=$((i + 1))
    if [ "$i" -gt 20 ]; then
      procs
      echo "FAIL: engine processes survived SIG$1 $3"
      exit 1
    fi
    sleep 0.1
  done
  echo "SIG$1 $3: exit $status, no engine process left"
}

# a copy of the test engine in mode $2, in directory $1
engine_copy() {
  mkdir "$1"
  cp tests/play/engine/engine.sh "$1/"
  sed "s/first-legal/$2/" tests/play/engine/skat-submission.toml > "$1/skat-submission.toml"
}

echo "== an interrupted referee stops its hung engines"
engine_copy "$tmp/hang" hang
for sig in INT:130 TERM:143; do
  # a long time limit: the engine of the first bid is still hanging when the signal comes
  start_session --deals 1 --seed 3 --timeout 60000 --path "$tmp/hang" --path "$tmp/hang"
  python3 -I tests/play/client.py "$url" hello
  interrupt_hanging "${sig%:*}" "${sig#*:}" "during a request"
done

echo "== an interrupted referee stops engines that are closing or starting"
# ignores bye and the end of its input: the referee waits for it after the handshake
engine_copy "$tmp/linger" linger
start_referee --deals 1 --seed 3 --path "$tmp/linger"
interrupt_hanging INT 130 "while an engine is closing"
# the handshake at the start of the referee never ends
engine_copy "$tmp/slow" slow-start
touch "$tmp/slow/started"
start_referee --deals 1 --seed 3 --path "$tmp/slow"
interrupt_hanging INT 130 "while an engine is starting"
# the handshake of the first seat never ends
rm "$tmp/slow/started"
start_session --deals 1 --seed 3 --path "$tmp/slow"
python3 -I tests/play/client.py "$url" hello
interrupt_hanging TERM 143 "while a seat is starting"
