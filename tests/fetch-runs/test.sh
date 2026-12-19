#!/bin/sh
# Tests of scripts/fetch_published_runs.sh against a local web server with the
# fixtures of tests/site/runs as the published site.
set -u
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
fetch="$repo/scripts/fetch_published_runs.sh"
tmp=$(mktemp -d)
site="$tmp/site"
log="$tmp/requests.log"
python3 -I "$here/server.py" "$site" "$tmp/port" "$log" &
server=$!
trap 'kill $server 2> /dev/null; rm -rf "$tmp"' EXIT
i=0
while [ ! -f "$tmp/port" ]; do
  i=$((i + 1)); [ $i -lt 100 ] || { echo "the test server did not start"; exit 1; }
  sleep 0.1
done
url="http://127.0.0.1:$(cat "$tmp/port")"
failed=0

publish() { # FILE... : the published history
  rm -rf "$site"; mkdir -p "$site/data/runs"
  for f in "$@"; do cp "$repo/tests/site/runs/$f" "$site/data/runs/"; done
  printf '%s\n' "$@" | jq -R . | jq -s . > "$site/data/runs.json"
}

# NAME EXPECTED(ok|fail) [VAR=VALUE...]: runs the script with the variables
run() {
  name=$1 expected=$2; shift 2
  rm -rf "$tmp/runs" "$tmp/count"; : > "$log"
  if env FRESH= LAST_SHA= BUST=42 "$@" "$fetch" "$url" "$tmp/runs" "$tmp/count" > "$tmp/out" 2>&1; then
    got=ok; else got=fail; fi
  if [ "$got" = "$expected" ]; then echo "ok: $name"
  else echo "FAILED: $name (expected $expected, got $got)"; cat "$tmp/out"; failed=1; fi
}

check() { # NAME CONDITION...
  name=$1; shift
  if "$@"; then echo "ok: $name"; else echo "FAILED: $name"; failed=1; fi
}

publish 2026-12-01-3b4553b.json 2026-12-19-ea95d0b.json
run "fetches the published history" ok LAST_SHA=ea95d0b0123456789
check "every run is fetched" test -s "$tmp/runs/2026-12-01-3b4553b.json" -a -s "$tmp/runs/2026-12-19-ea95d0b.json"
check "the count is that of runs.json" [ "$(cat "$tmp/count")" = 2 ]
check "every request busts the cache" [ "$(grep -vc '?run=42 no-cache$' "$log")" = 0 ]
check "runs.json and every run are requested" [ "$(wc -l < "$log")" = 3 ]
run "without an earlier deployment, any history is taken" ok
run "a history without the last successful run is stale" fail LAST_SHA=1234567abcdef
run "fresh-history fetches nothing" ok FRESH=true LAST_SHA=ea95d0b
check "fresh-history: count 0" [ "$(cat "$tmp/count")" = 0 ]
check "fresh-history: no request" [ ! -s "$log" ]

rm "$site/data/runs/2026-12-01-3b4553b.json"
run "a missing run file fails" fail

publish 2026-12-19-ea95d0b.json
echo '["../x.json"]' > "$site/data/runs.json"
run "an invalid run file name fails" fail
echo '{"a": 1}' > "$site/data/runs.json"
run "runs.json that is not a list fails" fail

rm -rf "$site"; mkdir -p "$site"
run "404 on the first deployment starts a new history" ok
check "first deployment: count 0" [ "$(cat "$tmp/count")" = 0 ]
run "404 after an earlier deployment fails" fail LAST_SHA=ea95d0b

echo 500 > "$site/status"
run "another HTTP error fails" fail

exit $failed
