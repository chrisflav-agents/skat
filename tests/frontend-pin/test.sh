#!/bin/sh
# The frontend that the sandbox passes as BUILDKIT_SYNTAX wins over a `syntax`
# directive of the Dockerfile (with real Docker and BuildKit). The directives
# name a frontend that does not exist, so following one fails the build.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
frontend=$(grep -o 'docker/dockerfile:1@sha256:[0-9a-f]\{64\}' "$here/../../Skat/League/Sandbox.lean")
log=$(mktemp)
trap 'rm -f "$log"' EXIT
# did the build reach for the directive's frontend? (a parse error of the pinned
# frontend quotes the Dockerfile, so its excerpt and message do not count)
directive_used() {
  grep -i "example.invalid" "$log" | grep -v '^ *[0-9]* | ' | grep -qiv "unknown instruction"
}

# the check is meaningful: without the pinned frontend Docker follows the directive
for f in comment json; do
  if docker build -q -f "$here/Dockerfile.$f" "$here" > "$log" 2>&1; then
    echo "Dockerfile.$f built without BUILDKIT_SYNTAX"; cat "$log"; exit 1
  fi
  directive_used || { echo "Dockerfile.$f: not the directive's frontend"; cat "$log"; exit 1; }
done

# with it, the comment form builds
docker build -q --build-arg "BUILDKIT_SYNTAX=$frontend" -f "$here/Dockerfile.comment" "$here"

# and the JSON form is read as a Dockerfile by the pinned frontend (and fails
# to parse), never handed to the frontend it names
if docker build -q --build-arg "BUILDKIT_SYNTAX=$frontend" -f "$here/Dockerfile.json" "$here" > "$log" 2>&1; then
  echo "Dockerfile.json built"; cat "$log"; exit 1
fi
cat "$log"
if directive_used; then echo "Dockerfile.json: the directive's frontend was used"; exit 1; fi
grep -qi "unknown instruction" "$log" || { echo "Dockerfile.json: not a parse error of the pinned frontend"; exit 1; }
echo "the pinned frontend wins over the directives"
