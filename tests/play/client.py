"""A scripted browser for `skat-league play` (see docs/play.md), standard library only.

    python3 -I tests/play/client.py URL DEALS
    python3 -I tests/play/client.py URL hello

Checks that requests without the token or with a foreign Host or Origin are
refused, then plays the session through the event stream, answering every
request with its first option, and checks that DEALS tables ended before `bye`.
With `hello` instead of DEALS it only answers the handshake and leaves.
"""

import http.client
import json
import sys
import urllib.parse


def main() -> int:
    url = urllib.parse.urlsplit(sys.argv[1])
    only_hello = sys.argv[2] == "hello"
    deals = 0 if only_hello else int(sys.argv[2])
    token = urllib.parse.parse_qs(url.query)["token"][0]
    host, port = url.hostname, url.port
    me = f"{host}:{port}"

    def request(method, path, headers=None, body=None):
        c = http.client.HTTPConnection(host, port, timeout=30)
        c.putrequest(method, path, skip_host=True, skip_accept_encoding=True)
        hs = {"Host": me, **(headers or {})}
        if body is not None:
            hs["Content-Length"] = str(len(body))
        for k, v in hs.items():
            c.putheader(k, v)
        c.endheaders(body)
        r = c.getresponse()
        data = r.read()
        c.close()
        return r.status, data

    def expect(what, status, got):
        if got != status:
            print(f"FAIL {what}: {got}, expected {status}")
            sys.exit(1)

    expect("the page", 200, request("GET", f"/?token={token}")[0])
    expect("no token", 403, request("GET", "/")[0])
    expect("a wrong token", 403, request("GET", "/?token=" + "0" * 64)[0])
    expect("a foreign Host", 421, request("GET", f"/?token={token}", {"Host": f"evil.example:{port}"})[0])
    expect("a foreign Origin", 403,
           request("POST", f"/answer?token={token}",
                   {"Origin": "http://evil.example", "Content-Type": "application/json"}, b"{}")[0])
    expect("a form post", 415,
           request("POST", f"/answer?token={token}", {"Content-Type": "text/plain"}, b"{}")[0])

    def answer(msg):
        ty = msg["type"]
        first = lambda k: (msg.get(k) or [None])[0]
        fields = {
            "hello": {"protocol": 1, "name": "scripted browser", "capabilities": ["bidding", "play"],
                      "games": ["suit", "grand", "null"]},
            "bid": {"bid": first("values")},
            "hold": {"hold": True},
            "hand_game": {"hand_game": False},
            "discard": {"discard": (msg.get("hand") or [])[:2]},
            "declare": {"game": first("games")},
            "play": {"card": first("legal")},
        }.get(ty, {"error": f"unknown request {ty}"})
        body = json.dumps({"id": msg["id"], **fields}).encode()
        status, data = request("POST", f"/answer?token={token}", {"Content-Type": "application/json"}, body)
        expect(f"the answer to {ty}", 204, status)

    c = http.client.HTTPConnection(host, port, timeout=120)
    c.putrequest("GET", f"/events?token={token}", skip_host=True, skip_accept_encoding=True)
    c.putheader("Host", me)
    c.endheaders()
    r = c.getresponse()
    expect("the event stream", 200, r.status)
    ends = 0
    while True:
        line = r.readline()
        if not line:
            print("FAIL the stream ended before bye")
            return 1
        line = line.decode().rstrip("\n")
        if not line.startswith("data: "):
            continue
        msg = json.loads(line[6:])
        if msg["type"] == "end":
            ends += 1
            print(f"table {ends}: points {msg.get('points')}")
        elif msg["type"] == "bye":
            break
        elif "id" in msg:
            answer(msg)
            if only_hello and msg["type"] == "hello":
                print("ok: handshake answered")
                return 0
    if ends != deals:
        print(f"FAIL {ends} tables, expected {deals}")
        return 1
    print(f"ok: {ends} tables")
    return 0


if __name__ == "__main__":
    sys.exit(main())
