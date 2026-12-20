#!/bin/sh
# A test engine of protocol v1 for skat-league play (see Test.lean). It answers
# the handshake, then, by the mode given as argument:
#   first-legal  passes in the auction and plays the first legal card
#   hang         never answers a request
#   crash        exits at the first request
#   linger       as first-legal, but ignores bye and the end of its input
#   slow-start   as first-legal, but every handshake after the first (in the
#                directory: the file `started`) never answers
mode=${1:-first-legal}
while IFS= read -r line; do
  id=$(printf '%s\n' "$line" | sed -n 's/.*"id":\([0-9]*\).*/\1/p')
  type=$(printf '%s\n' "$line" | sed -n 's/.*"type":"\([a-z_]*\)".*/\1/p')
  case "$type" in
    hello)
      if [ "$mode" = slow-start ]; then
        [ -e started ] && sleep 1000
        touch started
      fi
      printf '{"id":%s,"protocol":1,"name":"test-%s","capabilities":["bidding","play"],"games":["suit","grand","null"]}\n' "$id" "$mode"
      continue ;;
    bye)
      if [ "$mode" = linger ]; then sleep 1000; fi
      exit 0 ;;
  esac
  # notifications have no id
  [ -z "$id" ] && continue
  case "$mode" in
    hang) sleep 1000 ;;
    crash) exit 3 ;;
  esac
  case "$type" in
    bid) printf '{"id":%s,"bid":null}\n' "$id" ;;
    hold) printf '{"id":%s,"hold":false}\n' "$id" ;;
    hand_game) printf '{"id":%s,"hand_game":false}\n' "$id" ;;
    discard)
      two=$(printf '%s\n' "$line" | sed -n 's/.*"hand":\["\([^"]*\)","\([^"]*\)".*/"\1","\2"/p')
      printf '{"id":%s,"discard":[%s]}\n' "$id" "$two" ;;
    declare)
      if printf '%s\n' "$line" | grep -q '"hand_game":true'; then game=grand-hand; else game=grand; fi
      printf '{"id":%s,"game":"%s"}\n' "$id" "$game" ;;
    play)
      card=$(printf '%s\n' "$line" | sed -n 's/.*"legal":\["\([^"]*\)".*/\1/p')
      printf '{"id":%s,"card":"%s"}\n' "$id" "$card" ;;
    *) printf '{"id":%s,"error":"unsupported request %s"}\n' "$id" "$type" ;;
  esac
done
if [ "$mode" = linger ]; then sleep 1000; fi
