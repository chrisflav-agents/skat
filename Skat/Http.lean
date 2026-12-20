import Std.Internal.UV.TCP
import Std.Internal.UV.Timer

/-!
# A small HTTP/1.1 server and client on loopback

Just enough HTTP for `skat-league play` (`Skat.League.Play`) and its tests,
on the TCP sockets of the Lean runtime (libuv), without other dependencies.

The server listens on `127.0.0.1` only. Every connection is handled in a task
of its own and carries one request (`Connection: close`); a handler may keep
the connection open to stream a response (Server-Sent Events). Request heads
are limited to `maxHead` bytes and must arrive within `headMs`; bodies need a
`Content-Length` of at most `maxBody` bytes (no chunked uploads). At most
`maxConns` connections are open at a time; more get a 503 at once (from at
most `maxConns` short tasks more; beyond that they are closed).
A transient error of `accept` is retried; any other ends `Server.serve`.

The client is for the tests: one request per connection, and a reader for an
event stream.
-/

namespace Skat.Http

open Std.Internal.UV
open Std.Net

abbrev Socket := TCP.Socket

/-- Wait for a promise of the runtime; `none` if it was dropped. -/
def await {α : Type} (p : IO (IO.Promise (Except IO.Error α))) : IO α := do
  let pr ← p
  match ← IO.wait pr.result? with
  | some (.ok a) => return a
  | some (.error e) => throw e
  | none => throw (IO.userError "the operation was cancelled")

/-- Wait for a promise at most `ms` milliseconds; `none` on timeout. -/
def awaitFor {α : Type} (ms : Nat) (p : IO (IO.Promise (Except IO.Error α))) : IO (Option α) := do
  let pr ← p
  let timer ← Timer.mk ms.toUInt64 false
  let fired ← timer.next
  let res ← IO.waitAny [pr.result?.map (sync := true) some, fired.result?.map (sync := true) fun _ => none]
  timer.stop
  match res with
  | some (some (.ok a)) => return some a
  | some (some (.error e)) => throw e
  | some none => throw (IO.userError "the operation was cancelled")
  | none => return none

def loopback (port : UInt16) : SocketAddress :=
  .v4 { addr := IPv4Addr.ofParts 127 0 0 1, port }

/-- Write all bytes; `false` if the connection is gone. -/
def sendBytes (s : Socket) (b : ByteArray) : IO Bool := do
  try
    await (s.send #[b])
    return true
  catch _ => return false

def sendString (s : Socket) (str : String) : IO Bool := sendBytes s str.toUTF8

/-- Index of the first `\r\n\r\n` in `b`, if any. -/
def headEnd? (b : ByteArray) : Option Nat := Id.run do
  if b.size < 4 then return none
  for i in [0:b.size - 3] do
    if b[i]! == 13 && b[i+1]! == 10 && b[i+2]! == 13 && b[i+3]! == 10 then return some i
  return none

def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Decode `%XX` escapes and `+` of a query component (invalid escapes stay as they are). -/
def percentDecode (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : ByteArray := .empty
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '+' then
      out := out.push 32
      i := i + 1
    else if c == '%' && i + 2 < cs.size && (hexVal? cs[i+1]!).isSome && (hexVal? cs[i+2]!).isSome then
      out := out.push (16 * (hexVal? cs[i+1]!).get! + (hexVal? cs[i+2]!).get!).toUInt8
      i := i + 3
    else
      out := out ++ c.toString.toUTF8
      i := i + 1
  return (String.fromUTF8? out).getD s

structure Request where
  method : String
  /-- The path without the query. -/
  path : String
  query : Array (String × String) := #[]
  /-- Header names in lower case. -/
  headers : Array (String × String) := #[]
  body : ByteArray := .empty

def Request.header? (r : Request) (name : String) : Option String :=
  (r.headers.find? (·.1 == name.toLower)).map (·.2)

def Request.param? (r : Request) (name : String) : Option String :=
  (r.query.find? (·.1 == name)).map (·.2)

def parseQuery (q : String) : Array (String × String) :=
  ((q.splitOn "&").filter (· ≠ "")).toArray.map fun kv =>
    match kv.splitOn "=" with
    | k :: rest => (percentDecode k, percentDecode ("=".intercalate rest))
    | [] => ("", "")

/--
Headers a request may carry only once: a second `Host`, `Content-Length` or
`Origin` would leave open which one counts.
-/
def uniqueHeaders : Array String := #["host", "content-length", "origin"]

/--
Parse a request head (without the empty line). A header line without a colon and
a repeated header of `uniqueHeaders` are errors.
-/
def parseHead (head : String) : Except String Request := do
  let lines := head.splitOn "\r\n"
  let some first := lines.head? | throw "empty request"
  let (method, target, version) ← match first.splitOn " " with
    | [m, t, v] => pure (m, t, v)
    | _ => throw "malformed request line"
  unless version == "HTTP/1.1" || version == "HTTP/1.0" do throw "unsupported HTTP version"
  let (path, query) := match target.splitOn "?" with
    | p :: rest => (p, parseQuery ("?".intercalate rest))
    | [] => (target, #[])
  let mut headers := #[]
  for line in lines.drop 1 do
    match line.splitOn ":" with
    | name :: rest@(_ :: _) =>
      if name.isEmpty || name.any (fun c => c == ' ' || c == '\t') then throw "malformed header"
      let name := name.toLower
      if uniqueHeaders.contains name && headers.any (·.1 == name) then throw s!"duplicate header {name}"
      headers := headers.push (name, (":".intercalate rest).trimAscii.toString)
    | _ => throw "malformed header"
  return { method, path, query, headers }

/-- Read from `s` until the head is complete, then the body of `Content-Length`. -/
def readRequest (s : Socket) (maxHead maxBody headMs : Nat) : IO (Except (Nat × String) Request) := do
  let start ← IO.monoMsNow
  let mut buf : ByteArray := .empty
  let mut endAt : Option Nat := none
  while endAt.isNone do
    if buf.size > maxHead then return .error (431, "request head too large")
    let left := headMs - min headMs ((← IO.monoMsNow) - start)
    if left == 0 then return .error (408, "request timeout")
    match ← awaitFor left (s.recv? 65536) with
    | none => return .error (408, "request timeout")
    | some none => return .error (400, "connection closed")
    | some (some chunk) => buf := buf ++ chunk
    endAt := headEnd? buf
  let i := endAt.get!
  if i > maxHead then return .error (431, "request head too large")
  let some head := String.fromUTF8? (buf.extract 0 i) | return .error (400, "request head is not UTF-8")
  let r ← match parseHead head with
    | .ok r => pure r
    | .error e => return .error (400, e)
  if r.header? "transfer-encoding" |>.isSome then return .error (501, "no chunked requests")
  let len ← match r.header? "content-length" with
    | none => pure 0
    | some v => match v.toNat? with
      | some n => pure n
      | none => return .error (400, "bad Content-Length")
  if len > maxBody then return .error (413, "request body too large")
  let mut body := buf.extract (i + 4) buf.size
  while body.size < len do
    let left := headMs - min headMs ((← IO.monoMsNow) - start)
    if left == 0 then return .error (408, "request timeout")
    match ← awaitFor left (s.recv? 65536) with
    | none => return .error (408, "request timeout")
    | some none => return .error (400, "connection closed")
    | some (some chunk) => body := body ++ chunk
  return .ok { r with body := body.extract 0 len }

def reason : Nat → String
  | 200 => "OK" | 204 => "No Content" | 400 => "Bad Request" | 403 => "Forbidden"
  | 404 => "Not Found" | 405 => "Method Not Allowed" | 408 => "Request Timeout"
  | 409 => "Conflict" | 413 => "Content Too Large" | 415 => "Unsupported Media Type"
  | 421 => "Misdirected Request" | 431 => "Request Header Fields Too Large"
  | 500 => "Internal Server Error" | 501 => "Not Implemented" | 503 => "Service Unavailable"
  | _ => "Status"

/-- The head of a response; `length` is the `Content-Length` (none for a stream). -/
def responseHead (status : Nat) (headers : Array (String × String)) (length : Option Nat) : String :=
  let hs := headers ++ (match length with | some n => #[("Content-Length", toString n)] | none => #[])
    ++ #[("Connection", "close")]
  s!"HTTP/1.1 {status} {reason status}\r\n" ++ String.join (hs.toList.map fun (k, v) => s!"{k}: {v}\r\n") ++ "\r\n"

def respond (s : Socket) (status : Nat) (headers : Array (String × String)) (body : ByteArray) :
    IO Bool := do
  sendBytes s ((responseHead status headers (some body.size)).toUTF8 ++ body)

structure ServerConfig where
  maxHead : Nat := 16 * 1024
  maxBody : Nat := 64 * 1024
  headMs : Nat := 10000
  maxConns : Nat := 32

/-- A server listening on `127.0.0.1`. -/
structure Server where
  sock : Socket
  port : UInt16
  stopped : IO.Ref Bool
  conns : IO.Ref Nat
  /-- Connections over the limit that are being answered with 503. -/
  refusing : IO.Ref Nat

/-- Listen on `127.0.0.1:port` (0: any free port). -/
def Server.listen (port : UInt16 := 0) : IO Server := do
  let sock ← TCP.Socket.new
  sock.bind (loopback port)
  sock.listen 64
  let port := (← sock.getSockName).port
  return { sock, port, stopped := ← IO.mkRef false, conns := ← IO.mkRef 0, refusing := ← IO.mkRef 0 }

/-- `ECONNABORTED` of the platform (libuv reports `UV_ECONNABORTED`, its negation). -/
def econnaborted : UInt32 := if System.Platform.isOSX then 53 else 103

/--
Is an error of `accept` one that may go away by itself (an interrupted call, no
file descriptors or memory left for the moment, a connection aborted before it
was accepted)?
-/
def transientAcceptError (e : IO.Error) : Bool :=
  let aborted (code : UInt32) := code == econnaborted || code == 0 - econnaborted
  match e with
  | .interrupted .. | .resourceExhausted .. => true
  | .otherError code _ | .permissionDenied _ code _ => aborted code
  | _ => false

/--
Close a connection after the response without losing it: shut down the sending
side (the peer reads the response up to its end), then read and drop what the
peer still sends until it closes, `ms` pass or `maxBytes` came. Closing a socket
with unread data makes the kernel send a reset, which may discard the response
at the peer before it is read.
-/
def lingerClose (s : Socket) (ms : Nat := 1000) (maxBytes : Nat := 256 * 1024) : IO Unit := do
  let start ← IO.monoMsNow
  try
    let _ ← awaitFor ms s.shutdown
    let mut n := 0
    while n ≤ maxBytes do
      let left := ms - min ms ((← IO.monoMsNow) - start)
      if left == 0 then break
      match ← awaitFor left (s.recv? 65536) with
      | some (some chunk) => n := n + chunk.size
      | _ => break
  catch _ => pure ()
  try s.close catch _ => pure ()

/--
Accept connections until `stop`; each in a task of its own. `handler` gets the
request and the socket (closed after it returns); malformed requests are answered
with their status here. A connection over `maxConns` is refused with 503 without
reading its request, in a task of its own that ends after `lingerClose`; while
`maxConns` such tasks run, further connections are closed at once.

A transient error of `accept` (see `transientAcceptError`) is logged with `log`
and `accept` is tried again after `retryMs`; any other error ends the loop and
is returned, so that the caller can end what depends on the server. The result
is `none` after `stop`.
-/
partial def Server.serve (srv : Server) (cfg : ServerConfig)
    (handler : Request → Socket → IO Unit) (log : String → IO Unit := IO.eprintln)
    (retryMs : Nat := 100) : IO (Option IO.Error) := do
  repeat
    if ← srv.stopped.get then return none
    let c ← match ← (await srv.sock.accept).toBaseIO with
      | .ok c => pure c
      | .error e =>
        if ← srv.stopped.get then return none
        if transientAcceptError e then
          log s!"cannot accept a connection ({e}); trying again"
          IO.sleep retryMs.toUInt32
          continue
        log s!"cannot accept connections any more: {e}"
        return some e
    let n ← srv.conns.modifyGet fun n => (n + 1, n + 1)
    if n > cfg.maxConns then
      srv.conns.modify (· - 1)
      let r ← srv.refusing.modifyGet fun r => (r + 1, r + 1)
      if r > cfg.maxConns then
        srv.refusing.modify (· - 1)
        try c.close catch _ => pure ()
        continue
      let _ ← IO.asTask (prio := .dedicated) do
        let _ ← (awaitFor 1000 (c.send #[(responseHead 503 #[] (some 20)).toUTF8 ++
          "too many connections".toUTF8])).toBaseIO
        lingerClose c
        srv.refusing.modify (· - 1)
      continue
    let _ ← IO.asTask (prio := .dedicated) do
      try
        match ← readRequest c cfg.maxHead cfg.maxBody cfg.headMs with
        | .error (status, msg) => let _ ← respond c status #[("Content-Type", "text/plain")] msg.toUTF8
        | .ok r => handler r c
      catch _ => pure ()
      try c.close catch _ => pure ()
      srv.conns.modify (· - 1)
  return none

def Server.stop (srv : Server) : IO Unit := do
  srv.stopped.set true
  try srv.sock.close catch _ => pure ()

/-! ## Client (for the tests) -/

structure Response where
  status : Nat
  headers : Array (String × String)
  body : ByteArray

def Response.header? (r : Response) (name : String) : Option String :=
  (r.headers.find? (·.1 == name.toLower)).map (·.2)

def Response.text (r : Response) : String := (String.fromUTF8? r.body).getD ""

def connect (port : UInt16) : IO Socket := do
  let s ← TCP.Socket.new
  await (s.connect (loopback port))
  return s

def requestText (method target : String) (headers : Array (String × String)) (body : ByteArray) : ByteArray :=
  let hs := headers ++ (if method == "POST" then #[("Content-Length", toString body.size)] else #[])
  (s!"{method} {target} HTTP/1.1\r\n" ++ String.join (hs.toList.map fun (k, v) => s!"{k}: {v}\r\n") ++
    "\r\n").toUTF8 ++ body

/-- Parse a response head (without the empty line). -/
def parseResponseHead (head : String) : Option (Nat × Array (String × String)) := do
  let lines := head.splitOn "\r\n"
  let first ← lines.head?
  let status ← (first.splitOn " ")[1]? >>= String.toNat?
  let headers := (lines.drop 1).toArray.filterMap fun line =>
    match line.splitOn ":" with
    | name :: rest => some (name.toLower, (":".intercalate rest).trimAscii.toString)
    | [] => none
  return (status, headers)

/-- An open response whose body is read as it comes (an event stream). -/
structure Stream where
  sock : Socket
  status : Nat
  headers : Array (String × String)
  buf : IO.Ref ByteArray

/-- Send a request and read the head of the response. -/
def openRequest (port : UInt16) (method target : String) (headers : Array (String × String))
    (body : ByteArray := .empty) (ms : Nat := 10000) : IO Stream := do
  let s ← connect port
  unless ← sendBytes s (requestText method target headers body) do throw (IO.userError "cannot send")
  let mut buf : ByteArray := .empty
  repeat
    if let some i := headEnd? buf then
      let some head := String.fromUTF8? (buf.extract 0 i) | throw (IO.userError "bad response")
      let some (status, hs) := parseResponseHead head | throw (IO.userError "bad response")
      return { sock := s, status, headers := hs, buf := ← IO.mkRef (buf.extract (i + 4) buf.size) }
    match ← awaitFor ms (s.recv? 65536) with
    | some (some chunk) => buf := buf ++ chunk
    | some none => throw (IO.userError "connection closed before the response")
    | none => throw (IO.userError "no response")
  throw (IO.userError "no response")

/-- The next line of a stream (without `\n`), `none` at its end or after `ms` without data. -/
partial def Stream.line (st : Stream) (ms : Nat := 10000) : IO (Option String) := do
  let buf ← st.buf.get
  match (List.range buf.size).find? (buf[·]! == 10) with
  | some i =>
    st.buf.set (buf.extract (i + 1) buf.size)
    return String.fromUTF8? (buf.extract 0 i)
  | none =>
    match ← (try awaitFor ms (st.sock.recv? 65536) catch _ => pure (some none)) with
    | some (some chunk) =>
      st.buf.set (buf ++ chunk)
      st.line ms
    | _ => return none

def Stream.close (st : Stream) : IO Unit := try st.sock.close catch _ => pure ()

/-- One request; the whole response (`Connection: close`: read to the end). -/
partial def request (port : UInt16) (method target : String) (headers : Array (String × String))
    (body : ByteArray := .empty) (ms : Nat := 10000) : IO Response := do
  let st ← openRequest port method target headers body ms
  let rec rest (acc : ByteArray) : IO ByteArray := do
    match ← (try awaitFor ms (st.sock.recv? 65536) catch _ => pure (some none)) with
    | some (some chunk) => rest (acc ++ chunk)
    | _ => return acc
  let body ← rest (← st.buf.get)
  st.close
  let len := (st.headers.find? (·.1 == "content-length")).bind (·.2.toNat?)
  return { status := st.status, headers := st.headers, body := match len with
    | some n => body.extract 0 n
    | none => body }

end Skat.Http
