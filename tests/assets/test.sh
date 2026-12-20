#!/bin/sh
# Downloads of assets with the real curl against tests/assets/server.py, a
# local HTTPS server that stands in for github.com and GitHub's release
# storage (tests/assets/curl sends every connection there): redirects to the
# release storage only, HTTPS only, size caps, hash and size mismatches, the
# cache by hash, and a league run whose program checks its asset.
# Needs openssl, python3 and a built skat-league.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
league="$root/.lake/build/bin/skat-league"
tmp=$(mktemp -d)
pid=
cleanup() {
  [ -n "$pid" ] && kill "$pid" 2>/dev/null || :
  chmod -R u+w "$tmp" 2>/dev/null || :
  rm -rf "$tmp"
}
trap cleanup EXIT

openssl req -x509 -newkey rsa:2048 -nodes -keyout "$tmp/key.pem" -out "$tmp/cert.pem" -days 1 \
  -subj /CN=github.com \
  -addext "subjectAltName=DNS:github.com,DNS:release-assets.githubusercontent.com,DNS:objects.githubusercontent.com,DNS:evil.example" \
  2> /dev/null
python3 -I "$here/server.py" "$tmp/port" "$tmp/cert.pem" "$tmp/key.pem" "$here/model.bin" "$tmp/log" &
pid=$!
i=0
while [ ! -s "$tmp/port" ]; do
  i=$((i + 1))
  [ "$i" -lt 100 ] || { echo "the test server did not start"; exit 1; }
  sleep 0.1
done
ASSET_TEST_PORT=$(cat "$tmp/port")
ASSET_TEST_CERT="$tmp/cert.pem"
export ASSET_TEST_PORT ASSET_TEST_CERT

sha=$(sha256sum "$here/model.bin" | cut -d' ' -f1)
size=$(wc -c < "$here/model.bin" | tr -d ' ')
failed=0

# A copy of tests/assets/submission whose asset is the release download NAME,
# with hash SHA and the extra keys EXTRA.
submission() { # NAME [SHA] [EXTRA]
  d=$(mktemp -d "$tmp/sub.XXXXXX")
  cp -r "$here/submission/." "$d"
  rm -rf "$d/weights"
  url="https://github.com/o/r/releases/download/v1/$1"
  sed -i "s|url = \"[^\"]*\", sha256 = \"[^\"]*\", size = [0-9]*|url = \"$url\", sha256 = \"${2:-$sha}\"${3:-}|" \
    "$d/skat-submission.toml"
  grep -q "$url" "$d/skat-submission.toml"
  echo "$d"
}

assets() { # DIR [OPTIONS]
  d=$1; shift
  (cd "$root" && "$league" assets --path "$d" --cache "$tmp/cache" --curl "$here/curl" "$@")
}

ok() { # NAME DIR [OPTIONS]
  name=$1; shift
  if out=$(assets "$@" 2>&1) && cmp -s "$1/weights/model.bin" "$here/model.bin"; then
    echo "ok   $name"
  else
    echo "FAIL $name: $out"; failed=1
  fi
}

fails() { # NAME MESSAGE DIR [OPTIONS]
  name=$1; msg=$2; shift 2
  if out=$(assets "$@" 2>&1); then
    echo "FAIL $name: accepted"; failed=1
  elif ! printf '%s' "$out" | grep -qF -- "$msg"; then
    echo "FAIL $name: expected \"$msg\" in: $out"; failed=1
  elif [ -e "$1/weights/model.bin" ]; then
    echo "FAIL $name: the file was put into place"; failed=1
  else
    echo "ok   $name"
  fi
}

ok "a release download through release-assets.githubusercontent.com" "$(submission model.bin "$sha" ", size = $size")"
[ -f "$tmp/cache/assets/$sha" ] && echo "ok   cached by hash" || { echo "FAIL cached by hash"; failed=1; }
before=$(wc -l < "$tmp/log")
ok "from the cache" "$(submission model.bin)"
[ "$(wc -l < "$tmp/log")" = "$before" ] && echo "ok   no download for a cached hash" \
  || { echo "FAIL a cached hash was downloaded again"; failed=1; }
rm -rf "$tmp/cache"
ok "a redirect to objects.githubusercontent.com" "$(submission legacy.bin)"
rm -rf "$tmp/cache"

fails "a redirect to another host" "evil.example/blob/model: downloads may only go to" "$(submission evil.bin)"
fails "a redirect to HTTP" "http://release-assets.githubusercontent.com/blob/model: downloads may only go to" \
  "$(submission http.bin)"
fails "a redirect with a port" "downloads may only go to" "$(submission port.bin)"
fails "a redirect loop" "more than 5 redirects" "$(submission loop.bin)"
fails "a missing release asset" "HTTP status 404" "$(submission missing.bin)"
fails "another file than the pinned one" "SHA-256 " "$(submission other.bin)"
fails "a larger file than the declared size" "more than 1 bytes" "$(submission model.bin "$sha" ", size = 1")"
fails "a smaller file than the declared size" "expected size $((size + 1))" \
  "$(submission model.bin "$sha" ", size = $((size + 1))")"
fails "a file over the cap per asset" "more than 1048576 bytes" "$(submission big.bin)" --asset-max-mb 1
fails "a file of unknown length over the cap" "more than 1048576 bytes" "$(submission unsized.bin)" --asset-max-mb 1
fails "a declared size over the cap" "over the limit" "$(submission model.bin "$sha" ", size = 2000000")" --asset-max-mb 1
before=$(wc -l < "$tmp/log")
fails "assets over the total cap" "in total" "$(submission model.bin)" --assets-max-mb 0
# curl reads --max-filesize 0 as no limit: nothing left of the total cap means no request at all
[ "$(wc -l < "$tmp/log")" = "$before" ] && echo "ok   no download with nothing left of the total cap" \
  || { echo "FAIL a download with nothing left of the total cap"; failed=1; }
fails "a declared size of 0" "size must be positive" "$(submission model.bin "$sha" ", size = 0")"
# an asset committed to the repository is refused even with the right hash
d=$(submission model.bin)
mkdir -p "$d/weights" && cp "$here/model.bin" "$d/weights/model.bin"
git -C "$d" init -q && git -C "$d" add -f weights/model.bin
if out=$(assets "$d" 2>&1); then echo "FAIL a committed asset: accepted"; failed=1
elif printf '%s' "$out" | grep -qF "is in the repository"; then echo "ok   a committed asset"
else echo "FAIL a committed asset: $out"; failed=1; fi
if grep -q '^evil.example' "$tmp/log"; then echo "FAIL evil.example was contacted"; failed=1
else echo "ok   evil.example was never contacted"; fi
if ls "$tmp/cache/assets" | grep -qv "^$sha\$"; then
  echo "FAIL other files in the cache: $(ls "$tmp/cache/assets")"; failed=1
else echo "ok   only checked files in the cache"; fi

# a league run: the program starts only with its asset in place; the results record it
d=$(submission model.bin "$sha" ", size = $size")
(cd "$root" && "$league" run --quiet --path "$d" --cache "$tmp/cache" --curl "$here/curl" \
  --leagues play --games suit --deals 1 --json "$tmp/run.json" > /dev/null 2> "$tmp/run.log") ||
  cat "$tmp/run.log"
if python3 -I - "$tmp/run.json" "$sha" "$size" <<'PY'
import json, sys
s = json.load(open(sys.argv[1]))["submissions"][0]
assert "error" not in s, s.get("error")
a = s["assets"]
assert a["bytes"] == int(sys.argv[3]), a
assert [f["sha256"] for f in a["files"]] == [sys.argv[2]], a
assert a["files"][0]["path"] == "weights/model.bin", a
assert s["code"]["files"] == 1, s["code"]
PY
then echo "ok   a league run records the asset"; else echo "FAIL a league run records the asset"; failed=1; fi

exit $failed
