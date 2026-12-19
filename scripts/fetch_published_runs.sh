#!/bin/sh
# Fetches the history of results published on the leaderboard site:
#   fetch_published_runs.sh SITE RUNS_DIR COUNT_FILE
# downloads SITE/data/runs.json and every run file it lists into RUNS_DIR and
# writes the number of published runs to COUNT_FILE.
#
# Environment:
#   FRESH=true   start a new history (nothing is fetched)
#   LAST_SHA     commit of the last successful Leaderboard run (empty if
#                there was none); its run file must be in the history
#   BUST         a value unique to this run (e.g. the run id), sent as a query
#                so that no cache of the site answers with an old runs.json
#
# The history is never dropped by accident: a new history starts only on
# request, or if runs.json is missing (HTTP 404) and no Leaderboard run has
# ever succeeded (the first deployment). Any other error, a run file that
# cannot be fetched, and a history without the last successful run (a stale
# copy) fail.
set -eu

site=$1 runs=$2 count=$3
query="run=${BUST:-$(date +%s)}"
mkdir -p "$runs"
echo 0 > "$count"

if [ "${FRESH:-false}" = true ]; then
  echo "fresh-history requested: starting a new history"
  exit 0
fi

fetch() { # URL FILE -> HTTP status
  curl -sSL --retry 3 -H 'Cache-Control: no-cache' -H 'Pragma: no-cache' \
    -o "$2" -w '%{http_code}' "$1?$query"
}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
code=$(fetch "$site/data/runs.json" "$tmp/runs.json") || { echo "cannot reach $site/data/runs.json"; exit 1; }
case "$code" in
  200) ;;
  404)
    if [ -n "${LAST_SHA:-}" ]; then
      echo "$site/data/runs.json is missing (404), but the Leaderboard run of $LAST_SHA was deployed: not starting a new history"
      exit 1
    fi
    echo "no published results at $site (404) and no earlier deployment: starting a new history"
    exit 0
    ;;
  *) echo "fetching $site/data/runs.json failed with HTTP $code"; exit 1;;
esac

jq -e 'type == "array" and all(.[]; type == "string")' "$tmp/runs.json" > /dev/null || {
  echo "$site/data/runs.json is not a list of file names"; exit 1; }
jq -r '.[]' "$tmp/runs.json" > "$tmp/runs.txt"
while read -r f; do
  if ! printf '%s\n' "$f" | grep -qE '^[A-Za-z0-9][A-Za-z0-9._-]*\.json$'; then
    echo "invalid run file name in runs.json: $f"; exit 1
  fi
  code=$(fetch "$site/data/runs/$f" "$runs/$f") || { echo "cannot fetch run $f"; exit 1; }
  [ "$code" = 200 ] || { echo "cannot fetch run $f (HTTP $code)"; exit 1; }
done < "$tmp/runs.txt"

# run files are named DATE-SHA7.json
if [ -n "${LAST_SHA:-}" ]; then
  short=$(printf '%s' "$LAST_SHA" | cut -c1-7)
  if ! grep -q -- "-$short\.json\$" "$tmp/runs.txt"; then
    echo "the published history has no run of $short, the last successful Leaderboard run: a stale copy?"
    exit 1
  fi
fi

jq length "$tmp/runs.json" > "$count"
echo "fetched $(cat "$count") published runs"
