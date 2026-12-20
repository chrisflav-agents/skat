"""A stand-in for github.com and GitHub's release storage, over HTTPS.

Usage: server.py PORTFILE CERT KEY MODEL LOG. Listens on 127.0.0.1 (curl
reaches it with --connect-to), answers by the Host header and appends every
request as "HOST PATH" to LOG. Release downloads of the repository o/r
(github.com/o/r/releases/download/v1/NAME) redirect like GitHub does, or
somewhere they must not.
"""
import http.server
import os
import ssl
import sys

portfile, cert, key, model_file, log = sys.argv[1:6]
with open(model_file, "rb") as f:
    MODEL = f.read()
BLOBS = {
    "/blob/model": MODEL,
    "/blob/other": MODEL + b"tampered",
    "/blob/big": b"\0" * (3 * 1024 * 1024),
}
STORE = "https://release-assets.githubusercontent.com"
REDIRECTS = {
    "model.bin": STORE + "/blob/model?sp=r&sig=x",
    "legacy.bin": "https://objects.githubusercontent.com/blob/model",
    "evil.bin": "https://evil.example/blob/model",
    "http.bin": "http://release-assets.githubusercontent.com/blob/model",
    "port.bin": "https://release-assets.githubusercontent.com:8443/blob/model",
    "loop.bin": "https://github.com/o/r/releases/download/v1/loop.bin",
    "big.bin": STORE + "/blob/big",
    "other.bin": STORE + "/blob/other",
    "unsized.bin": STORE + "/blob/big?unsized=1",
}


class Handler(http.server.BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_GET(self):
        host = (self.headers.get("Host") or "").split(":")[0]
        with open(log, "a") as f:
            f.write(f"{host} {self.path}\n")
        path = self.path.split("?")[0]
        prefix = "/o/r/releases/download/v1/"
        if host == "github.com" and path.startswith(prefix) and path[len(prefix):] in REDIRECTS:
            self.send_response(302)
            self.send_header("Location", REDIRECTS[path[len(prefix):]])
            self.send_header("Content-Length", "0")
            self.end_headers()
        elif host != "github.com" and path in BLOBS:
            body = BLOBS[path]
            self.send_response(200)
            if "unsized=1" in self.path:
                # no length: the end of the body is the end of the connection
                self.close_connection = True
            else:
                self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        else:
            self.send_response(404)
            self.send_header("Content-Length", "0")
            self.end_headers()


class Server(http.server.ThreadingHTTPServer):
    def handle_error(self, request, client_address):
        # curl hangs up on purpose when a file is over the cap
        pass


server = Server(("127.0.0.1", 0), Handler)
ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
ctx.load_cert_chain(cert, key)
server.socket = ctx.wrap_socket(server.socket, server_side=True)
with open(portfile + ".tmp", "w") as f:
    f.write(str(server.server_address[1]))
os.rename(portfile + ".tmp", portfile)
server.serve_forever()
