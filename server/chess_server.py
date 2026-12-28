#!/usr/bin/env python3
"""Pygame Chess server: lets chess.py and chess.html players reach each other without PeerJS or firewall changes.

Every player connects OUT to this server (one WebSocket), so nothing has to be opened on their computers or routers.
The server:
  * gives each player a code (like k3m-9q2) and passes game messages between players who connect by code,
  * pairs players who press "Find a match" (same mode, rated or unrated, similar rating),
  * lists who is online,
  * serves the daily puzzle, and an admin page (password protected) where the owner makes puzzles.

Only the Python standard library is used.  Run:   python3 chess_server.py            (port 8765)
                                                   PORT=80 python3 chess_server.py    (as on the Lightsail setup)
Settings (environment variables): PORT, HOST, CHESS_ADMIN_PASSWORD, CHESS_DATA_DIR.
"""
import asyncio
import base64
import datetime
import hashlib
import hmac
import json
import os
import random
import re
import secrets
import string
import struct
import sys
import time
import urllib.parse

VERSION = 1
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.environ.get("CHESS_DATA_DIR") or os.path.join(HERE, "data")
PUZZLE_FILE = os.path.join(DATA, "puzzles.json")
CODES_FILE = os.path.join(DATA, "codes.json")
PASSWORD_FILE = os.path.join(DATA, "admin_password.txt")
CHESS_HTML = os.path.join(os.path.dirname(HERE), "chess.html")     # the repository's browser game (for its engine)
WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
MAX_FRAME = 1 << 16             # 64 KB per message is plenty for chess
MAX_CHANNELS = 48               # open connections per player (games, spectators, tournament links)
IDLE_TIMEOUT = 60               # seconds without any message before a player is dropped
MAX_PLAYERS = 2000
CODE_RE = re.compile(r"^[a-z0-9]{3}-[a-z0-9]{3}$")
MATCH_VARIANTS = {"normal", "blitz", "military", "army", "fullarmy"}


def log(*a):
    print(time.strftime("%Y-%m-%d %H:%M:%S"), *a, flush=True)


def load_json(path, default):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


def save_json(path, data):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=1)
    os.replace(tmp, path)


def clean_name(n):
    n = "".join(ch for ch in str(n or "") if ch.isprintable()).strip()
    return n[:16] or "Player"


# ---------------------------------------------------------------------------------------------------------------
# Admin password
# ---------------------------------------------------------------------------------------------------------------
def admin_password():
    pw = os.environ.get("CHESS_ADMIN_PASSWORD", "").strip()
    if pw:
        return pw
    try:
        with open(PASSWORD_FILE, encoding="utf-8") as f:
            pw = f.read().strip()
    except OSError:
        pw = ""
    if not pw:
        pw = "-".join("".join(secrets.choice(string.ascii_lowercase) for _ in range(5)) for _ in range(4))
        os.makedirs(DATA, exist_ok=True)
        fd = os.open(PASSWORD_FILE, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w") as f:
            f.write(pw + "\n")
        log("created an admin password in", PASSWORD_FILE)
    return pw


# ---------------------------------------------------------------------------------------------------------------
# Puzzles
# ---------------------------------------------------------------------------------------------------------------
DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")


def valid_puzzle(p):
    """Return a cleaned puzzle, or raise ValueError with the reason."""
    if not isinstance(p, dict):
        raise ValueError("not a puzzle")
    date = str(p.get("date", ""))
    if not DATE_RE.match(date):
        raise ValueError("the date must look like 2027-01-31")
    datetime.date.fromisoformat(date)
    sq = p.get("sq")
    if not (isinstance(sq, list) and len(sq) == 64 and all(isinstance(x, int) and -6 <= x <= 6 for x in sq)):
        raise ValueError("the board must have 64 squares")
    if sq.count(6) != 1 or sq.count(-6) != 1:
        raise ValueError("each side needs exactly one king")
    if any(abs(sq[i]) == 1 for i in list(range(8)) + list(range(56, 64))):
        raise ValueError("pawns can't stand on the first or last rank")
    turn = p.get("turn")
    if turn not in (1, -1):
        raise ValueError("say whose move it is")
    sol = p.get("solution")
    if not (isinstance(sol, list) and 1 <= len(sol) <= 40 and all(
            isinstance(m, list) and len(m) == 3 and all(isinstance(x, int) for x in m) and 0 <= m[0] < 64 and
            0 <= m[1] < 64 for m in sol)):
        raise ValueError("record at least one solution move")
    if len(sol) % 2 == 0:
        raise ValueError("the solution must end with the solver's move")
    castle = "".join(ch for ch in str(p.get("castle", "")) if ch in "KQkq")
    ep = p.get("ep", -1)
    if not (isinstance(ep, int) and -1 <= ep < 64):
        ep = -1
    texts = p.get("texts") if isinstance(p.get("texts"), list) else []
    return {"date": date, "title": "".join(ch for ch in str(p.get("title", "")) if ch.isprintable())[:60].strip(),
            "sq": sq, "turn": turn, "castle": castle, "ep": ep, "solution": sol,
            "texts": [str(t)[:12] for t in texts][:len(sol)],
            "rating": max(100, min(3000, int(p.get("rating", 1200) or 1200)))}


class Puzzles:
    def __init__(self):
        self.items = load_json(PUZZLE_FILE, [])
        if not isinstance(self.items, list):
            self.items = []

    def save(self):
        self.items.sort(key=lambda p: p["date"])
        save_json(PUZZLE_FILE, self.items)

    def for_date(self, date):
        """The puzzle for that day, or the latest one before it (so there is always something to solve)."""
        past = [p for p in self.items if p["date"] <= date]
        return max(past, key=lambda p: p["date"]) if past else None

    def put(self, p):
        self.items = [x for x in self.items if x["date"] != p["date"]] + [p]
        self.save()

    def delete(self, date):
        n = len(self.items)
        self.items = [x for x in self.items if x["date"] != date]
        self.save()
        return len(self.items) != n


# ---------------------------------------------------------------------------------------------------------------
# WebSocket framing (server side: frames from clients are masked, ours are not)
# ---------------------------------------------------------------------------------------------------------------
class WSClosed(Exception):
    pass


async def ws_read(reader):
    """One whole text message (str), handling pings / continuation frames."""
    parts = []
    while True:
        b1, b2 = await reader.readexactly(2)
        op, n = b1 & 0x0F, b2 & 0x7F
        if n == 126:
            n = struct.unpack("!H", await reader.readexactly(2))[0]
        elif n == 127:
            n = struct.unpack("!Q", await reader.readexactly(8))[0]
        if n > MAX_FRAME:
            raise WSClosed("message too big")
        mask = await reader.readexactly(4) if b2 & 0x80 else None
        data = await reader.readexactly(n)
        if mask:
            data = bytes(c ^ mask[i % 4] for i, c in enumerate(data))
        if op == 0x8:
            raise WSClosed("closed")
        if op == 0x9:
            return ("ping", data)
        if op == 0xA:
            continue
        if op in (0x0, 0x1, 0x2):
            parts.append(data)
            if sum(len(p) for p in parts) > MAX_FRAME:
                raise WSClosed("message too big")
            if b1 & 0x80:
                return ("text", b"".join(parts).decode("utf-8", "replace"))


def ws_frame(payload, op=0x1):
    n = len(payload)
    if n < 126:
        head = struct.pack("!BB", 0x80 | op, n)
    elif n < 65536:
        head = struct.pack("!BBH", 0x80 | op, 126, n)
    else:
        head = struct.pack("!BBQ", 0x80 | op, 127, n)
    return head + payload


# ---------------------------------------------------------------------------------------------------------------
# Players and the relay
# ---------------------------------------------------------------------------------------------------------------
class Client:
    def __init__(self, server, writer, ip):
        self.server, self.writer, self.ip = server, writer, ip
        self.code, self.name, self.kind, self.status = None, "Player", "?", "idle"
        self.channels = {}            # my channel id -> (other Client, their channel id)
        self.queued = None            # matchmaking request
        self.last_rx = time.time()
        self.alive = True
        self.next_ch = -1             # server-made channel ids are negative; clients pick positive ones

    def send(self, msg):
        if not self.alive:
            return
        try:
            self.writer.write(ws_frame(json.dumps(msg, separators=(",", ":")).encode("utf-8")))
        except (OSError, RuntimeError):
            self.alive = False

    def new_ch(self):
        self.next_ch -= 1
        return self.next_ch

    def info(self):
        return {"name": self.name, "code": self.code, "status": self.status, "client": self.kind}


class Server:
    def __init__(self):
        self.clients = {}                   # code -> Client
        self.codes = load_json(CODES_FILE, {})          # player id -> code (players keep their code)
        if not isinstance(self.codes, dict):
            self.codes = {}
        self.puzzles = Puzzles()
        self.password = admin_password()
        self.fails = {}                     # ip -> [times of wrong admin passwords]
        self.engine_js = None
        self.codes_dirty = False

    # -- codes ---------------------------------------------------------------------------------------------------
    def code_for(self, pid):
        code = self.codes.get(pid) if pid else None
        if code and CODE_RE.match(code) and code not in self.clients:
            return code
        taken = set(self.codes.values()) | set(self.clients)
        alphabet = string.ascii_lowercase + string.digits
        while True:
            code = "".join(random.choice(alphabet) for _ in range(3)) + "-" + \
                "".join(random.choice(alphabet) for _ in range(3))
            if code not in taken:
                break
        if pid:
            self.codes[pid] = code
            if len(self.codes) > 50000:                  # forget the oldest
                for k in list(self.codes)[:10000]:
                    del self.codes[k]
            self.codes_dirty = True
        return code

    # -- channels ------------------------------------------------------------------------------------------------
    def link(self, a, cha, b, chb):
        a.channels[cha] = (b, chb)
        b.channels[chb] = (a, cha)

    def close_channel(self, c, ch, tell_self=False):
        other = c.channels.pop(ch, None)
        if other:
            b, chb = other
            b.channels.pop(chb, None)
            b.send({"op": "close", "ch": chb})
        if tell_self:
            c.send({"op": "close", "ch": ch})

    def drop(self, c):
        if not c.alive and c.code not in self.clients:
            return
        c.alive = False
        if self.clients.get(c.code) is c:
            del self.clients[c.code]
        for ch in list(c.channels):
            self.close_channel(c, ch)
        c.queued = None
        try:
            c.writer.close()
        except (OSError, RuntimeError):
            pass

    # -- messages from players -----------------------------------------------------------------------------------
    def handle(self, c, m):
        op = m.get("op")
        if op == "data":
            other = c.channels.get(m.get("ch"))
            if other and isinstance(m.get("msg"), dict):
                other[0].send({"op": "data", "ch": other[1], "msg": m["msg"]})
        elif op == "ping":
            c.send({"op": "pong"})
        elif op == "open":
            ch, to = m.get("ch"), str(m.get("to", "")).strip().lower()
            if not isinstance(ch, int) or ch <= 0 or ch in c.channels:
                return
            target = self.clients.get(to)
            if target is None or not target.alive:
                c.send({"op": "fail", "ch": ch, "why": "Nobody is online with code %s" % to})
            elif target is c:
                c.send({"op": "fail", "ch": ch, "why": "That's your own code"})
            elif len(c.channels) >= MAX_CHANNELS or len(target.channels) >= MAX_CHANNELS:
                c.send({"op": "fail", "ch": ch, "why": "Too many connections open"})
            else:
                tch = target.new_ch()
                self.link(c, ch, target, tch)
                target.send({"op": "incoming", "ch": tch, "from": c.code, "name": c.name, "client": c.kind})
                c.send({"op": "opened", "ch": ch, "to": target.code, "name": target.name})
        elif op == "close":
            self.close_channel(c, m.get("ch"))
        elif op == "who":
            c.send({"op": "players", "list": [x.info() for x in self.clients.values() if x is not c][:200],
                    "online": len(self.clients)})
        elif op == "status":
            if m.get("status") in ("idle", "playing", "searching"):
                c.status = m["status"]
        elif op == "name":
            c.name = clean_name(m.get("name"))
        elif op == "queue":
            v = m.get("variant")
            if v not in MATCH_VARIANTS:
                return
            try:
                rating = max(100, min(3500, int(m.get("rating", 1200))))
            except (TypeError, ValueError):
                rating = 1200
            c.queued = {"variant": v, "rated": bool(m.get("rated")), "rating": rating, "since": time.time()}
            c.status = "searching"
            self.match()
        elif op == "unqueue":
            c.queued = None
            if c.status == "searching":
                c.status = "idle"

    def match(self):
        """Pair players searching for the same mode; the allowed rating gap widens the longer they wait."""
        waiting = sorted((c for c in self.clients.values() if c.queued and c.alive), key=lambda c: c.queued["since"])
        used = set()
        now = time.time()
        for i, a in enumerate(waiting):
            if a.code in used:
                continue
            qa = a.queued
            for b in waiting[i + 1:]:
                qb = b.queued
                if b.code in used or qb["variant"] != qa["variant"] or qb["rated"] != qa["rated"]:
                    continue
                wait = now - min(qa["since"], qb["since"])
                if qa["rated"] and abs(qa["rating"] - qb["rating"]) > 150 + 40 * wait:
                    continue
                used.update((a.code, b.code))
                cha, chb = a.new_ch(), b.new_ch()
                self.link(a, cha, b, chb)
                side = random.choice((1, -1))
                for me, ch, opp, s, q in ((a, cha, b, side, qb), (b, chb, a, -side, qa)):
                    me.queued, me.status = None, "playing"
                    me.send({"op": "matched", "ch": ch, "side": s, "variant": qa["variant"], "rated": qa["rated"],
                             "opp": opp.name, "opp_code": opp.code, "opp_rating": q["rating"]})
                log("matched", a.name, "vs", b.name, qa["variant"], "rated" if qa["rated"] else "unrated")
                break

    # -- a WebSocket session ---------------------------------------------------------------------------------------
    async def session(self, reader, writer, ip):
        c = Client(self, writer, ip)
        try:
            kind, raw = await asyncio.wait_for(ws_read(reader), 15)
            hello = json.loads(raw) if kind == "text" else {}
            if not isinstance(hello, dict) or hello.get("op") != "hello":
                return
            if len(self.clients) >= MAX_PLAYERS:
                c.send({"op": "error", "why": "The server is full - try again later"})
                return
            pid = str(hello.get("id", ""))[:64]
            c.code = self.code_for(pid)
            c.name = clean_name(hello.get("name"))
            c.kind = "web" if hello.get("client") == "web" else "py"
            self.clients[c.code] = c
            c.send({"op": "welcome", "code": c.code, "online": len(self.clients), "version": VERSION})
            log("hello", c.name, c.code, c.kind, ip, "-", len(self.clients), "online")
            while c.alive:
                kind, raw = await asyncio.wait_for(ws_read(reader), IDLE_TIMEOUT)
                c.last_rx = time.time()
                if kind == "ping":
                    writer.write(ws_frame(raw, 0xA))
                    continue
                try:
                    m = json.loads(raw)
                except ValueError:
                    continue
                if isinstance(m, dict):
                    self.handle(c, m)
                if writer.transport.get_write_buffer_size() > (4 << 20):     # a client that stopped reading
                    break
                await writer.drain()
        except (asyncio.TimeoutError, asyncio.IncompleteReadError, ConnectionError, WSClosed, OSError, ValueError):
            pass
        finally:
            if c.code:
                log("bye", c.name, c.code)
            self.drop(c)

    # -- HTTP --------------------------------------------------------------------------------------------------------
    def engine(self):
        """The rules engine of chess.html, for the admin page's board (legal moves, checkmate)."""
        if self.engine_js is None:
            try:
                with open(CHESS_HTML, encoding="utf-8") as f:
                    html = f.read()
                src = html.split("// ENGINE-START", 1)[1].split("// ENGINE-END", 1)[0]
                self.engine_js = ("window.E = (function () {\n// ENGINE-START" + src +
                                  "\nreturn {Board, fmtMove, moveText2, gameEnd2, GLYPH};\n})();\n")
            except (OSError, IndexError):
                self.engine_js = "window.E = null;"
        return self.engine_js

    def authorized(self, ip, headers):
        now = time.time()
        fails = [t for t in self.fails.get(ip, []) if now - t < 600]
        self.fails[ip] = fails
        if len(fails) >= 10:
            return None                       # too many wrong passwords: locked for a while
        given = headers.get("x-admin-key", "")
        if hmac.compare_digest(given.encode("utf-8"), self.password.encode("utf-8")):
            return True
        fails.append(now)
        return False

    async def http(self, method, path, headers, body, ip):
        url = urllib.parse.urlsplit(path)
        q = dict(urllib.parse.parse_qsl(url.query))
        p = url.path.rstrip("/") or "/"
        if method == "OPTIONS":
            return 204, "text/plain", b""
        if p == "/" and method == "GET":
            return 200, "text/html", (
                "<!doctype html><meta charset=utf-8><title>Pygame Chess server</title>"
                "<body style='font-family:sans-serif;background:#242220;color:#ebe8e2;padding:40px'>"
                "<h1>Pygame Chess server</h1><p>%d players online.</p><p>Put this server's address in the game's "
                "Settings to play online. The owner makes puzzles at <a style='color:#6eaa5a' href='/admin'>/admin</a>."
                "</p>" % len(self.clients)).encode("utf-8")
        if p == "/api/status":
            return 200, "application/json", json.dumps({"online": len(self.clients), "version": VERSION}).encode()
        if p == "/api/puzzle" and method == "GET":
            date = q.get("date") or datetime.datetime.utcnow().date().isoformat()
            if not DATE_RE.match(date):
                return 400, "application/json", b'{"error":"bad date"}'
            puz = self.puzzles.for_date(date)
            return 200, "application/json", json.dumps({"puzzle": puz, "today": date}).encode()
        if p == "/admin" and method == "GET":
            try:
                with open(os.path.join(HERE, "admin.html"), "rb") as f:
                    return 200, "text/html", f.read()
            except OSError:
                return 500, "text/plain", b"admin.html is missing"
        if p == "/admin/engine.js" and method == "GET":
            return 200, "application/javascript", self.engine().encode("utf-8")
        if p.startswith("/api/admin/"):
            ok = self.authorized(ip, headers)
            if ok is None:
                return 429, "application/json", b'{"error":"Too many wrong passwords - wait 10 minutes"}'
            if not ok:
                return 401, "application/json", b'{"error":"Wrong password"}'
            if p == "/api/admin/login":
                return 200, "application/json", b'{"ok":true}'
            if p == "/api/admin/puzzles" and method == "GET":
                return 200, "application/json", json.dumps({"puzzles": self.puzzles.items}).encode()
            if p == "/api/admin/puzzles" and method == "POST":
                try:
                    puz = valid_puzzle(json.loads(body.decode("utf-8") or "{}"))
                except (ValueError, UnicodeDecodeError) as exc:
                    return 400, "application/json", json.dumps({"error": str(exc)}).encode()
                self.puzzles.put(puz)
                log("puzzle saved for", puz["date"])
                return 200, "application/json", json.dumps({"ok": True, "puzzle": puz}).encode()
            if p == "/api/admin/puzzles" and method == "DELETE":
                return 200, "application/json", json.dumps({"ok": self.puzzles.delete(q.get("date", ""))}).encode()
        return 404, "text/plain", b"not found"

    async def connection(self, reader, writer):
        peer = writer.get_extra_info("peername") or ("?", 0)
        ip = peer[0]
        try:
            head = await asyncio.wait_for(reader.readuntil(b"\r\n\r\n"), 15)
            if len(head) > 16384:
                return
            lines = head.decode("latin-1").split("\r\n")
            method, path = (lines[0].split(" ") + ["", ""])[:2]
            headers = {}
            for line in lines[1:]:
                k, _, v = line.partition(":")
                if k:
                    headers[k.strip().lower()] = v.strip()
            fwd = headers.get("x-forwarded-for")
            if fwd and ip in ("127.0.0.1", "::1"):           # behind a local HTTPS proxy (Caddy)
                ip = fwd.split(",")[0].strip()
            if headers.get("upgrade", "").lower() == "websocket" and urllib.parse.urlsplit(path).path in ("/ws", "/"):
                key = headers.get("sec-websocket-key")
                if not key:
                    return
                accept = base64.b64encode(hashlib.sha1((key + WS_GUID).encode()).digest()).decode()
                writer.write(("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
                              "Sec-WebSocket-Accept: %s\r\n\r\n" % accept).encode())
                await writer.drain()
                await self.session(reader, writer, ip)
                return
            n = int(headers.get("content-length", "0") or 0)
            if n > 256 * 1024:
                return
            body = await asyncio.wait_for(reader.readexactly(n), 15) if n else b""
            status, ctype, data = await self.http(method.upper(), path, headers, body, ip)
            reason = {200: "OK", 204: "No Content", 400: "Bad Request", 401: "Unauthorized", 404: "Not Found",
                      429: "Too Many Requests", 500: "Server Error"}.get(status, "OK")
            writer.write(("HTTP/1.1 %d %s\r\nContent-Type: %s; charset=utf-8\r\nContent-Length: %d\r\n"
                          "Access-Control-Allow-Origin: *\r\nAccess-Control-Allow-Headers: Content-Type, X-Admin-Key\r\n"
                          "Access-Control-Allow-Methods: GET, POST, DELETE, OPTIONS\r\nCache-Control: no-store\r\n"
                          "X-Content-Type-Options: nosniff\r\nConnection: close\r\n\r\n"
                          % (status, reason, ctype, len(data))).encode() + data)
            await writer.drain()
        except (asyncio.TimeoutError, asyncio.IncompleteReadError, asyncio.LimitOverrunError, ConnectionError,
                OSError, ValueError):
            pass
        finally:
            try:
                writer.close()
            except (OSError, RuntimeError):
                pass

    async def housekeeping(self):
        while True:
            await asyncio.sleep(2)
            self.match()                           # waiting players' allowed rating gap keeps widening
            now = time.time()
            for c in list(self.clients.values()):
                if now - c.last_rx > IDLE_TIMEOUT + 5:
                    self.drop(c)
            if self.codes_dirty:
                self.codes_dirty = False
                try:
                    save_json(CODES_FILE, self.codes)
                except OSError as exc:
                    log("couldn't save codes:", exc)


async def main():
    host = os.environ.get("HOST", "0.0.0.0")
    port = int(os.environ.get("PORT", "8765"))
    srv = Server()
    server = await asyncio.start_server(srv.connection, host, port, limit=1 << 17)
    log("Pygame Chess server listening on %s:%d (data in %s)" % (host, port, DATA))
    if not os.environ.get("CHESS_ADMIN_PASSWORD"):
        log("admin password is in", PASSWORD_FILE)
    asyncio.ensure_future(srv.housekeeping())
    async with server:
        await server.serve_forever()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        sys.exit(0)
