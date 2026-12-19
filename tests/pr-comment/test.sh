#!/bin/sh
# Tests of the jq program that writes the pull request comment in
# .github/workflows/submission-pr-comment.yml, on the fixtures of this
# directory. The program is taken from the workflow (the heredoc JQ).
set -u
here=$(cd "$(dirname "$0")" && pwd)
workflow="$here/../../.github/workflows/submission-pr-comment.yml"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
awk '/<<'"'"'JQ'"'"'$/ { on = 1; next } /^ *JQ$/ { on = 0 } on { sub(/^          /, ""); print }' \
  "$workflow" > "$tmp/comment.jq"
[ -s "$tmp/comment.jq" ] || { echo "no jq program in $workflow"; exit 1; }
failed=0

# FIXTURE NAME: the comment of FIXTURE goes to $tmp/out
render() {
  if ! jq -r -f "$tmp/comment.jq" "$here/$1" > "$tmp/out" 2> "$tmp/err"; then
    echo "FAILED: $2 (jq failed)"; cat "$tmp/err"; failed=1; return 1
  fi
}
has() { grep -qF -- "$1" "$tmp/out"; }
expect() { # NAME CONDITION...
  name=$1; shift
  if "$@"; then echo "ok: $name"; else echo "FAILED: $name"; cat "$tmp/out"; failed=1; fi
}

render ok.json "results" &&
  expect "results: conformance and league tables" \
    sh -c 'grep -qF "| \`my-engine\` | passed |" "$1" && grep -qF "| (invalid name) | **failed** |" "$1" &&
      grep -qF "| \`my-engine\` | yes | 0 | 0 | 200 | 3/4 | 1.23 ± 0.5 | – | – |" "$1" &&
      ! grep -qF "bad|name" "$1" && ! grep -q "could not run" "$1"' - "$tmp/out"
render error.json "error" &&
  expect "error: a fixed message and no tables" \
    sh -c 'grep -q "The checks could not run" "$1" && ! grep -q "^|" "$1"' - "$tmp/out"
render empty.json "nothing changed" &&
  expect "nothing changed: no entries" has "No new or changed registry entries."
render league-only.json "league only" &&
  expect "league only: not \"no entries\"" sh -c '! grep -q "No new or changed" "$1" &&
    grep -q "No conformance results." "$1" && grep -q "Short leagues" "$1"' - "$tmp/out"
render no-error-flag.json "no error flag" &&
  expect "no error flag: counts as an error" has "The checks could not run"
render malformed.json "malformed" &&
  expect "malformed: counts as an error" has "The checks could not run"

exit $failed
