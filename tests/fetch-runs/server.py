"""A file server for tests/fetch-runs/test.sh: serves ROOT on PORT (0: any;
the port is written to PORTFILE), logs "PATH CACHE-CONTROL" of every request
to LOG, and answers every request with the status in ROOT/status if present."""
import http.server
import os
import sys

root, portfile, log = sys.argv[1:4]


class Handler(http.server.SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=root, **kwargs)

    def do_GET(self):
        with open(log, "a") as f:
            f.write(f"{self.path} {self.headers.get('Cache-Control', '-')}\n")
        status = os.path.join(root, "status")
        if os.path.exists(status):
            with open(status) as f:
                self.send_error(int(f.read().strip()))
            return
        super().do_GET()

    def log_message(self, *args):
        pass


server = http.server.HTTPServer(("127.0.0.1", 0), Handler)
with open(portfile + ".tmp", "w") as f:
    f.write(str(server.server_address[1]))
os.rename(portfile + ".tmp", portfile)
server.serve_forever()
