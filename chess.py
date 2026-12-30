#!/usr/bin/env python3
"""
Pygame Chess  -  Normal / Blitz / Army / Military / 4 Player
Bots from ~100 to ~1500 Elo.   Install:  pip3 install pygame-ce    Run:  python3 chess_game.py
LAN play: challenge other players on the same network by IP address (all variants, TCP port 5555),
watch friends' games, and run single-elimination tournaments (Tournament button on the menu).
"""
import sys
import os
import re
import json
import queue
import socket
import atexit
import math
import ipaddress
import base64
import hashlib
import struct
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from xml.sax.saxutils import escape as xml_escape
import time
import random
import threading
import textwrap
from collections import deque
import pygame

# ----------------------------------------------------------------------------
# Constants
# ----------------------------------------------------------------------------
PAWN, KNIGHT, BISHOP, ROOK, QUEEN, KING = 1, 2, 3, 4, 5, 6
LETTER = {PAWN: "", KNIGHT: "N", BISHOP: "B", ROOK: "R", QUEEN: "Q", KING: "K"}
GLYPH = {KING: "\u265a", QUEEN: "\u265b", ROOK: "\u265c",
         BISHOP: "\u265d", KNIGHT: "\u265e", PAWN: "\u265f"}
VALS = [0, 100, 320, 330, 500, 900, 0]
INF = 10 ** 7
MATE = 10 ** 6

KN_D = [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]
ORTH = [(1, 0), (-1, 0), (0, 1), (0, -1)]
DIAG = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
KG_D = ORTH + DIAG
CASTLE_RM = {0: "Q", 7: "K", 56: "q", 63: "k", 4: "KQ", 60: "kq"}

PASSED = [0, 5, 10, 18, 30, 50, 80, 0]      # passed-pawn bonus by how far it has advanced (normal chess)
PASSED_END = [v * 3 // 2 for v in PASSED]   # worth more in the endgame

# elo -> (max depth, eval noise in centipawns, chance of a pure random move, seconds per move)
LEVELS = {
    100: (1, 350, 0.55, 0.5),
    300: (1, 250, 0.25, 0.5),
    500: (1, 150, 0.10, 0.5),
    700: (2, 130, 0.04, 1.0),
    900: (2, 80, 0.00, 1.5),
    1100: (2, 40, 0.00, 2.0),
    1300: (3, 20, 0.00, 2.5),
    1500: (5, 0, 0.00, 3.0),
    # 1700+ use the stronger search (deep_choose): transposition table, killer moves, late-move reductions
    1700: (6, 0, 0.00, 3.0),
    1900: (7, 0, 0.00, 4.0),
    2100: (8, 0, 0.00, 5.0),
    2300: (10, 0, 0.00, 6.0),
    2500: (16, 0, 0.00, 7.5),
}
# 4-player bots: elo -> (noise in points, random-move chance)
LEVELS4 = {100: (10, 0.6), 300: (7, 0.3), 500: (5, 0.1), 700: (3.5, 0.03),
           900: (2.5, 0), 1100: (1.6, 0), 1300: (1.0, 0), 1500: (0.5, 0),
           1700: (0.35, 0), 1900: (0.25, 0), 2100: (0.15, 0), 2300: (0.08, 0), 2500: (0.0, 0)}
ELOS = sorted(LEVELS)


def level(table, elo):
    """The settings for the nearest strength (a game made by another version may name one this copy lacks)."""
    try:
        elo = int(elo)
    except (TypeError, ValueError):
        elo = 900
    return table[min(table, key=lambda e: abs(e - elo))]


def roll_path(f, t, width):
    """Squares strictly between f and t on a straight rank / file (the squares a tank rolls over)."""
    fr, fc = divmod(f, width)
    tr, tc = divmod(t, width)
    step = ((tr > fr) - (tr < fr)) * width + ((tc > fc) - (tc < fc))
    out, s = [], f + step
    while s != t:
        out.append(s)
        s += step
    return out


# Promotion flags.  2P: 4=Queen 6=Rook 7=Bishop 8=Knight.   4P: 1=Queen 4=Rook 6=Bishop 7=Knight.
# (flag 5 is the ranged shot, flags >= 100 / >= 1000 are helicopter double jumps)
PROMO_KIND = {4: QUEEN, 6: ROOK, 7: BISHOP, 8: KNIGHT}
PROMO4 = {1: QUEEN, 4: ROOK, 6: BISHOP, 7: KNIGHT}
JET_HITS_OWN = False      # Jet blast only destroys ENEMY non-king pieces (True = also your own)
ARTILLERY_COOLDOWN = 3     # owner moves an artillery must wait between two shots
ARMY_VALS = [0, 110, 550, 1100, 800, 1000, 0]    # soldier, heli, artillery, tank, jet (engine values)


# ----------------------------------------------------------------------------
# Two-player board (Normal / Blitz / Military)
# ----------------------------------------------------------------------------
class Board:
    def __init__(self, variant="normal"):
        self.military = variant in ("military", "fullarmy")
        self.army = variant in ("army", "fullarmy")
        self.vals = ARMY_VALS if self.army else VALS
        self.cd = {}                      # artillery cooldowns {square: owner moves left} (never mutated in place)
        self.rows, self.cols = (10, 9) if self.military else (8, 8)
        self.sq = [0] * (self.rows * self.cols)
        self.turn = 1
        self.castle = frozenset()
        self.ep = -1
        self.halfmove = 0
        self.kings = {1: -1, -1: -1}
        self.history = []
        cr, cc = (self.rows - 1) / 2, (self.cols - 1) / 2
        self.cen = [-int((abs(i // self.cols - cr) + abs(i % self.cols - cc)) * 3)
                    for i in range(self.rows * self.cols)]
        self._setup()
        self.end_thr = 0
        self.end_thr = int(self._nonpawn() * 0.35)
        self.history.append(self.key())

    def _setup(self):
        cols, rows = self.cols, self.rows
        if self.military:
            layout = [[ROOK, ROOK, QUEEN, ROOK, KING, ROOK, QUEEN, ROOK, ROOK],
                      [BISHOP, KNIGHT, KNIGHT, BISHOP, KNIGHT, BISHOP, KNIGHT, KNIGHT, BISHOP],
                      [PAWN] * cols, [PAWN] * cols]
        else:
            layout = [[ROOK, KNIGHT, BISHOP, QUEEN, KING, BISHOP, KNIGHT, ROOK], [PAWN] * cols]
            self.castle = frozenset("KQkq")
        for r, row in enumerate(layout):
            for c, k in enumerate(row):
                self.sq[r * cols + c] = k
                self.sq[(rows - 1 - r) * cols + c] = -k
        for i, p in enumerate(self.sq):
            if abs(p) == KING:
                self.kings[1 if p > 0 else -1] = i

    def _nonpawn(self):
        return sum(self.vals[abs(p)] for p in self.sq if p and abs(p) not in (PAWN, KING))

    def copy(self):
        b = Board.__new__(Board)
        b.military, b.rows, b.cols = self.military, self.rows, self.cols
        b.army, b.vals = self.army, self.vals
        b.cd = self.cd
        b.sq = self.sq[:]
        b.turn, b.castle, b.ep, b.halfmove = self.turn, self.castle, self.ep, self.halfmove
        b.kings = dict(self.kings)
        b.history = []
        b.cen, b.end_thr = self.cen, self.end_thr
        return b

    def key(self):
        return hash((tuple(self.sq), self.turn, self.castle, self.ep, tuple(sorted(self.cd.items()))))

    # -- attacks -----------------------------------------------------------
    def attacked(self, s, by):
        sq, rows, cols = self.sq, self.rows, self.cols
        r, c = divmod(s, cols)
        pr = r - by
        if 0 <= pr < rows:
            for dc in (-1, 1):
                pc = c + dc
                if 0 <= pc < cols and sq[pr * cols + pc] == by * PAWN:
                    return True
        n = by * KNIGHT
        for dr, dc in KN_D:
            nr, nc = r + dr, c + dc
            if 0 <= nr < rows and 0 <= nc < cols and sq[nr * cols + nc] == n:
                return True
        k = by * KING
        for dr, dc in KG_D:
            nr, nc = r + dr, c + dc
            if 0 <= nr < rows and 0 <= nc < cols and sq[nr * cols + nc] == k:
                return True
        rk, bs, q = by * ROOK, by * BISHOP, by * QUEEN
        if self.army:                       # tanks roll over enemy pieces: only own pieces and kings stop them
            for dr, dc in ORTH:
                nr, nc = r + dr, c + dc
                seen = False
                while 0 <= nr < rows and 0 <= nc < cols:
                    v = sq[nr * cols + nc]
                    if v:
                        if v == rk or (v == q and not seen):
                            return True
                        if v * by > 0 or abs(v) == KING:
                            break
                        seen = True
                    nr += dr
                    nc += dc
            ray_sets = ((DIAG, bs),)
        else:
            ray_sets = ((ORTH, rk), (DIAG, bs))
        for dirs, a in ray_sets:
            for dr, dc in dirs:
                nr, nc = r + dr, c + dc
                while 0 <= nr < rows and 0 <= nc < cols:
                    v = sq[nr * cols + nc]
                    if v:
                        if v == a or v == q:
                            return True
                        break
                    nr += dr
                    nc += dc
        return False

    def in_check(self, color=None):
        color = color or self.turn
        return self.attacked(self.kings[color], -color)

    # -- move generation ---------------------------------------------------
    def pseudo(self, color, caps_only=False):
        sq, rows, cols = self.sq, self.rows, self.cols
        out = []
        ap = out.append
        for i in range(len(sq)):
            p = sq[i]
            if p * color <= 0:
                continue
            k = abs(p)
            r, c = divmod(i, cols)
            if k == PAWN:
                nr = r + color
                promo = 4 if (nr == rows - 1 if color == 1 else nr == 0) else 0
                base = nr * cols
                for dc in (-1, 1):
                    nc = c + dc
                    if 0 <= nc < cols:
                        t = base + nc
                        v = sq[t]
                        if v * color < 0:
                            ap((i, t, promo))
                        elif v == 0 and t == self.ep:
                            ap((i, t, 1))
                if self.army:                                   # soldier: shoot the piece ahead
                    v = sq[base + c]
                    if v * color < 0 and abs(v) != KING:
                        ap((i, base + c, 5))
                if not caps_only or promo:
                    t = base + c
                    if sq[t] == 0:
                        ap((i, t, promo))
                        if not self.military and r == (1 if color == 1 else rows - 2):
                            t2 = t + color * cols
                            if sq[t2] == 0:
                                ap((i, t2, 0))
            elif k == KNIGHT or k == KING:
                for dr, dc in (KN_D if k == KNIGHT else KG_D):
                    nr, nc = r + dr, c + dc
                    if 0 <= nr < rows and 0 <= nc < cols:
                        t = nr * cols + nc
                        v = sq[t]
                        if v * color < 0 or (v == 0 and not caps_only):
                            ap((i, t, 0))
                if k == KING and self.castle and not caps_only:
                    self._castles(i, color, ap)
                elif k == KNIGHT and self.army:
                    self._heli(i, color, caps_only, ap)
            else:
                dirs = ORTH if k == ROOK else DIAG if k == BISHOP else KG_D
                for dr, dc in dirs:
                    nr, nc = r + dr, c + dc
                    rolled = False
                    while 0 <= nr < rows and 0 <= nc < cols:
                        t = nr * cols + nc
                        v = sq[t]
                        if v == 0:
                            if rolled or not caps_only:
                                ap((i, t, 9 if rolled else 0))
                        else:
                            if v * color < 0:
                                ap((i, t, 9 if rolled else 0))
                                if self.army and k == ROOK and abs(v) != KING:   # tank keeps rolling
                                    rolled = True
                                    nr += dr
                                    nc += dc
                                    continue
                            break
                        nr += dr
                        nc += dc
        if self.army:                                           # artillery: hit any enemy non-king piece
            targets = None
            for i in range(len(sq)):
                if sq[i] == color * BISHOP and not self.cd.get(i):
                    if targets is None:
                        targets = [t for t in range(len(sq)) if sq[t] * color < 0 and abs(sq[t]) != KING]
                    for t in targets:
                        ap((i, t, 5))
        return out

    def _heli(self, i, color, caps_only, ap):
        sq, rows, cols = self.sq, self.rows, self.cols
        r, c = divmod(i, cols)
        for dr, dc in KN_D:
            vr, vc = r + dr, c + dc
            if not (0 <= vr < rows and 0 <= vc < cols):
                continue
            v = vr * cols + vc
            pv = sq[v]
            if pv * color > 0 or abs(pv) == KING:
                continue
            for er, ec in KN_D:
                wr, wc = vr + er, vc + ec
                if 0 <= wr < rows and 0 <= wc < cols:
                    w = wr * cols + wc
                    pw = sq[w]
                    if w == i:                         # out and back: only when the first landing captures
                        if pv != 0:
                            ap((i, w, 100 + v))
                        continue
                    if pw * color > 0 or abs(pw) == KING or (caps_only and pw == 0 and pv == 0):
                        continue
                    ap((i, w, 100 + v))

    def blast_squares(self, t, color):
        sq, rows, cols = self.sq, self.rows, self.cols
        r, c = divmod(t, cols)
        out = []
        for dr, dc in KG_D:
            nr, nc = r + dr, c + dc
            if 0 <= nr < rows and 0 <= nc < cols:
                n = nr * cols + nc
                v = sq[n]
                if v and abs(v) != KING and (JET_HITS_OWN or v * color < 0):
                    out.append(n)
        return out

    def _castles(self, i, color, ap):
        sq = self.sq
        home = 4 if color == 1 else 60
        if i != home or self.attacked(i, -color):
            return
        ks, qs = ("K", "Q") if color == 1 else ("k", "q")
        if ks in self.castle and sq[i + 1] == 0 and sq[i + 2] == 0 and sq[i + 3] == color * ROOK \
                and not self.attacked(i + 1, -color) and not self.attacked(i + 2, -color):
            ap((i, i + 2, 2))
        if qs in self.castle and sq[i - 1] == 0 and sq[i - 2] == 0 and sq[i - 3] == 0 \
                and sq[i - 4] == color * ROOK \
                and not self.attacked(i - 1, -color) and not self.attacked(i - 2, -color):
            ap((i, i - 2, 3))

    def _tick(self, color):
        """The mover's artillery cooldowns drop by one on each of the owner's moves."""
        new = {}
        for s, n in self.cd.items():
            if self.sq[s] * color > 0:
                n -= 1
            if n > 0:
                new[s] = n
        return new

    def make(self, m):
        f, t, fl = m
        sq, cols = self.sq, self.cols
        p = sq[f]
        cap = sq[t] if t != f else 0
        color = 1 if p > 0 else -1
        old_c, old_ep, old_h = self.castle, self.ep, self.halfmove
        old_cd = self.cd
        ticked = self._tick(color) if old_cd else {}
        extra = None
        self.ep = -1
        if fl == 5:                                    # ranged shot: the shooter stays put
            sq[t] = 0
            touched = (t,)
        else:
            sq[f] = 0
            sq[t] = p
            if fl == 1:
                cs = t - color * cols
                cap = sq[cs]
                sq[cs] = 0
            elif fl in PROMO_KIND:
                sq[t] = PROMO_KIND[fl] * color
            elif fl == 2:
                sq[f + 1] = sq[f + 3]
                sq[f + 3] = 0
            elif fl == 3:
                sq[f - 1] = sq[f - 4]
                sq[f - 4] = 0
            elif fl == 9:                              # tank: crushes every piece it rolls over
                extra = [(n, sq[n]) for n in roll_path(f, t, cols) if sq[n]]
                for n, _ in extra:
                    sq[n] = 0
            elif fl >= 100:                            # helicopter: first jump landed on `via`
                v = fl - 100
                if sq[v]:
                    extra = [(v, sq[v])]
                    sq[v] = 0
            if self.army and cap and (p == QUEEN or p == -QUEEN):      # jet blast
                bl = self.blast_squares(t, color)
                if bl:
                    extra = (extra or []) + [(n, sq[n]) for n in bl]
                    for n in bl:
                        sq[n] = 0
            touched = (f, t)
            k = abs(p)
            if k == PAWN and abs(t - f) == 2 * cols:
                self.ep = (f + t) // 2
            elif k == KING:
                self.kings[color] = t
        if self.castle:
            rm = "".join(CASTLE_RM.get(x, "") for x in touched)
            if extra:
                rm += "".join(CASTLE_RM.get(n, "") for n, _ in extra)
            if rm:
                self.castle = frozenset(x for x in self.castle if x not in rm)
        self.halfmove = 0 if (abs(p) == PAWN or cap or extra or fl == 5) else self.halfmove + 1
        self.turn = -color
        if old_cd or (fl == 5 and abs(p) == BISHOP):
            new = ticked
            new.pop(t, None)                           # a destroyed piece takes its cooldown with it
            for n2, _ in (extra or ()):
                new.pop(n2, None)
            if fl == 5:
                if abs(p) == BISHOP:
                    new[f] = ARTILLERY_COOLDOWN        # artillery just fired
            elif f in new:
                new[t] = new.pop(f)                    # the cooldown travels with the artillery
            self.cd = new
        return ((f, t, fl), p, cap, old_c, old_ep, old_h, extra, old_cd)

    def unmake(self, u):
        (f, t, fl), p, cap, oc, oep, oh, extra, ocd = u
        self.cd = ocd
        sq, cols = self.sq, self.cols
        color = 1 if p > 0 else -1
        sq[f] = p
        if fl == 1:
            sq[t] = 0
            sq[t - color * cols] = cap
        elif t != f:
            sq[t] = cap
        if fl == 2:
            sq[f + 3] = sq[f + 1]
            sq[f + 1] = 0
        elif fl == 3:
            sq[f - 4] = sq[f - 1]
            sq[f - 1] = 0
        if extra:
            for n, v in extra:
                sq[n] = v
        if abs(p) == KING:
            self.kings[color] = f
        self.castle, self.ep, self.halfmove, self.turn = oc, oep, oh, color

    def legal(self):
        color = self.turn
        res = []
        for m in self.pseudo(color):
            u = self.make(m)
            if not self.attacked(self.kings[color], -color):
                res.append(m)
            self.unmake(u)
        return res

    def order(self, moves):
        sq, VALS = self.sq, self.vals

        def key(m):
            v = sq[m[1]]
            s = 10 * VALS[abs(v)] - VALS[abs(sq[m[0]])] // 10 if v else 0
            if m[2] == 4:
                s += 800
            elif m[2] == 1:
                s += 100
            elif m[2] == 9:
                s += 400
            return -s
        moves.sort(key=key)

    # -- evaluation (centipawns, white positive) ----------------------------
    def evaluate(self):
        if not self.military and not self.army:
            return self.evaluate_classic()
        sq, cols, rows, cen = self.sq, self.cols, self.rows, self.cen
        VALS = self.vals
        s = 0
        npm = 0
        for i, p in enumerate(sq):
            if p == 0:
                continue
            k = p if p > 0 else -p
            v = VALS[k]
            if k > 1 and k < 6:
                npm += v
            if k == PAWN:
                r = i // cols
                v += (r if p > 0 else rows - 1 - r) * 7 + cen[i] // 2
            elif k == KNIGHT or k == BISHOP:
                v += cen[i]
            s += v if p > 0 else -v
        endgame = npm < self.end_thr * 2
        for color in (1, -1):
            ki = self.kings[color]
            r = ki // cols
            home = r if color == 1 else rows - 1 - r
            kv = cen[ki] * 3 if endgame else -home * 12
            s += kv if color == 1 else -kv
        if endgame and abs(s) > 250:
            # mop-up: drive the losing king to the edge, bring the winner's king closer
            win = 1 if s > 0 else -1
            wk, lk = self.kings[win], self.kings[-win]
            dist = abs(wk // cols - lk // cols) + abs(wk % cols - lk % cols)
            bonus = -cen[lk] * 2 + (cols + rows - dist) * 4
            s += bonus * win
        return s

    def evaluate_classic(self):
        """Normal chess: material and piece placement, opening principles (develop the knights and bishops, take
        the centre, castle, keep the queen home early, don't block the d/e pawns) and long-term structure
        (passed / doubled / isolated pawns, rooks on open files, the bishop pair, a pawn shield for the king)."""
        sq, cen = self.sq, self.cen
        s = npm = 0
        wfile, bfile = [0] * 8, [0] * 8
        wmin, bmax = [8] * 8, [-1] * 8          # lowest white pawn / highest black pawn on each file
        wp, bp, rooks = [], [], []
        wbish = bbish = 0
        wq = bq = -1
        i = -1
        for p in sq:
            i += 1
            if not p:
                continue
            if p == 1:
                r = i >> 3
                f = i & 7
                wfile[f] += 1
                if r < wmin[f]:
                    wmin[f] = r
                wp.append(i)
                s += 100 + r * 3 + (cen[i] >> 1)
            elif p == -1:
                r = i >> 3
                f = i & 7
                bfile[f] += 1
                if r > bmax[f]:
                    bmax[f] = r
                bp.append(i)
                s -= 100 + (7 - r) * 3 + (cen[i] >> 1)
            elif p > 0:
                if p == 2:
                    s += 320 + cen[i]
                    npm += 320
                elif p == 3:
                    s += 330 + cen[i]
                    npm += 330
                    wbish += 1
                elif p == 4:
                    s += 500
                    npm += 500
                    rooks.append(i)
                elif p == 5:
                    s += 900
                    npm += 900
                    wq = i
            else:
                if p == -2:
                    s -= 320 + cen[i]
                    npm += 320
                elif p == -3:
                    s -= 330 + cen[i]
                    npm += 330
                    bbish += 1
                elif p == -4:
                    s -= 500
                    npm += 500
                    rooks.append(i)
                elif p == -5:
                    s -= 900
                    npm += 900
                    bq = i
        endgame = npm < self.end_thr * 2
        # pawn structure: isolated, passed (no enemy pawn ahead on this file or the next ones), doubled
        for i in wp:
            r = i >> 3
            f = i & 7
            if (f == 0 or not wfile[f - 1]) and (f == 7 or not wfile[f + 1]):
                s -= 12
            if bmax[f] <= r and (f == 0 or bmax[f - 1] <= r) and (f == 7 or bmax[f + 1] <= r):
                s += PASSED_END[r] if endgame else PASSED[r]
        for i in bp:
            r = i >> 3
            f = i & 7
            if (f == 0 or not bfile[f - 1]) and (f == 7 or not bfile[f + 1]):
                s += 12
            if wmin[f] >= r and (f == 0 or wmin[f - 1] >= r) and (f == 7 or wmin[f + 1] >= r):
                s -= PASSED_END[7 - r] if endgame else PASSED[7 - r]
        for f in range(8):
            if wfile[f] > 1:
                s -= 14 * (wfile[f] - 1)
            if bfile[f] > 1:
                s += 14 * (bfile[f] - 1)
        for i in rooks:                                   # rooks: open / half-open files, the 7th rank
            f = i & 7
            if sq[i] > 0:
                if not wfile[f]:
                    s += 8 if bfile[f] else 16
                if i >> 3 == 6:
                    s += 10
            else:
                if not bfile[f]:
                    s -= 8 if wfile[f] else 16
                if i >> 3 == 1:
                    s -= 10
        if wbish >= 2:
            s += 30
        if bbish >= 2:
            s -= 30
        wk, bk = self.kings[1], self.kings[-1]
        if endgame:
            s += cen[wk] * 3 - cen[bk] * 3
            if abs(s) > 250:
                # mop-up: drive the losing king to the edge, bring the winner's king closer
                win = 1 if s > 0 else -1
                wki, lk = self.kings[win], self.kings[-win]
                dist = abs((wki >> 3) - (lk >> 3)) + abs((wki & 7) - (lk & 7))
                s += (-cen[lk] * 2 + (16 - dist) * 4) * win
            return s
        # opening and middlegame
        s += ((7 - (bk >> 3)) - (wk >> 3)) * 12                              # king off its back rank
        wu = (sq[1] == 2) + (sq[6] == 2) + (sq[2] == 3) + (sq[5] == 3)
        bu = (sq[57] == -2) + (sq[62] == -2) + (sq[58] == -3) + (sq[61] == -3)
        s += 14 * (bu - wu)                                                  # develop the minor pieces
        if wq >= 0 and wq != 3 and wu >= 2:
            s -= 10 * wu                                                     # queen out before the pieces
        if bq >= 0 and bq != 59 and bu >= 2:
            s += 10 * bu
        if sq[11] == 1 and sq[19]:
            s -= 15                                                          # d / e pawn blocked at home
        if sq[12] == 1 and sq[20]:
            s -= 15
        if sq[51] == -1 and sq[43]:
            s += 15
        if sq[52] == -1 and sq[44]:
            s += 15
        s += 12 * ((sq[27] == 1) + (sq[28] == 1) + (sq[35] == 1) + (sq[36] == 1) -
                   (sq[27] == -1) - (sq[28] == -1) - (sq[35] == -1) - (sq[36] == -1))      # pawns in the centre
        castle = self.castle
        if wk in (1, 2, 6, 7):                                               # castled: likes a pawn shield
            s += 28
            f = wk & 7
            for g in range(max(0, f - 1), min(7, f + 1) + 1):
                if sq[8 + g] == 1 or sq[16 + g] == 1:
                    s += 8
        elif wk in (3, 4, 5) and "K" not in castle and "Q" not in castle:
            s -= 40                                                          # stuck in the middle
        if bk in (57, 58, 62, 63):
            s -= 28
            f = bk & 7
            for g in range(max(0, f - 1), min(7, f + 1) + 1):
                if sq[48 + g] == -1 or sq[40 + g] == -1:
                    s -= 8
        elif bk in (59, 60, 61) and "k" not in castle and "q" not in castle:
            s += 40
        return s

    # -- game state --------------------------------------------------------
    def insufficient(self):
        if self.army:
            return all(abs(p) == KING for p in self.sq if p)
        minors = 0
        for p in self.sq:
            k = abs(p)
            if k in (PAWN, ROOK, QUEEN):
                return False
            if k in (KNIGHT, BISHOP):
                minors += 1
        return minors <= 1


# ----------------------------------------------------------------------------
# Search
# ----------------------------------------------------------------------------
class Timeout(Exception):
    pass


class Ctx:
    def __init__(self):
        self.nodes = 0
        self.deadline = float("inf")


def qsearch(b, alpha, beta, ctx, qd):
    ctx.nodes += 1
    if ctx.nodes & 1023 == 0 and time.time() > ctx.deadline:
        raise Timeout
    color = b.turn
    stand = b.evaluate() * color
    if stand >= beta:
        return stand
    if stand > alpha:
        alpha = stand
    if qd <= 0:
        return stand
    moves = b.pseudo(color, caps_only=True)
    b.order(moves)
    if b.army:                       # artillery can hit anything: only look at the most promising captures
        moves = moves[:8]
    for m in moves:
        u = b.make(m)
        if b.attacked(b.kings[color], -color):
            b.unmake(u)
            continue
        s = -qsearch(b, -beta, -alpha, ctx, qd - 1)
        b.unmake(u)
        if s >= beta:
            return s
        if s > alpha:
            alpha = s
    return alpha


def negamax(b, depth, alpha, beta, ply, ctx):
    if depth <= 0:
        return qsearch(b, alpha, beta, ctx, 2 if b.army else 4)
    ctx.nodes += 1
    if ctx.nodes & 1023 == 0 and time.time() > ctx.deadline:
        raise Timeout
    color = b.turn
    moves = b.pseudo(color)
    b.order(moves)
    best = -INF
    legal = 0
    for m in moves:
        u = b.make(m)
        if b.attacked(b.kings[color], -color):
            b.unmake(u)
            continue
        legal += 1
        s = -negamax(b, depth - 1, -beta, -alpha, ply + 1, ctx)
        b.unmake(u)
        if s > best:
            best = s
        if best > alpha:
            alpha = best
        if alpha >= beta:
            break
    if legal == 0:
        return -MATE + ply if b.attacked(b.kings[color], -color) else 0
    return best


TT_MAX = 400000


def tactical(b, m):
    """Captures, promotions, en passant and the special Military moves: never reduced, searched first."""
    return b.sq[m[1]] != 0 or (m[2] != 0 and m[2] not in (2, 3))


def deep_negamax(b, depth, alpha, beta, ply, ctx):
    """Alpha-beta with a transposition table, killer / history move ordering, principal-variation search,
    late-move reductions and check extensions: the engine of the 1700+ bots."""
    color = b.turn
    in_check = b.attacked(b.kings[color], -color)
    if in_check and ply < 24:
        depth += 1
    if depth <= 0:
        return qsearch(b, alpha, beta, ctx, 2 if b.army else 4)
    ctx.nodes += 1
    if ctx.nodes & 1023 == 0 and time.time() > ctx.deadline:
        raise Timeout
    key = b.key()
    ent = ctx.tt.get(key)
    tt_move = None
    if ent is not None:
        e_depth, flag, val, tt_move = ent
        if e_depth >= depth and abs(val) < MATE - 1000:
            if flag == 0 or (flag == 1 and val >= beta) or (flag == -1 and val <= alpha):
                return val
    moves = b.pseudo(color)
    b.order(moves)
    killers = ctx.killers.get(ply, ())
    hist = ctx.hist
    if tt_move is not None or killers:
        def k(m):
            if m == tt_move:
                return 0
            if tactical(b, m):
                return 1
            if m in killers:
                return 2
            return 3 + 1.0 / (2 + hist.get(m, 0))
        moves.sort(key=k)
    a0, best, best_m, legal = alpha, -INF, None, 0
    for m in moves:
        quiet = not tactical(b, m)
        u = b.make(m)
        if b.attacked(b.kings[color], -color):
            b.unmake(u)
            continue
        legal += 1
        if legal == 1:
            s = -deep_negamax(b, depth - 1, -beta, -alpha, ply + 1, ctx)
        else:
            r = 1 if (quiet and legal > 3 and depth >= 3 and not in_check and m not in killers) else 0
            if r and legal > 10 and depth >= 5:
                r = 2
            s = -deep_negamax(b, depth - 1 - r, -alpha - 1, -alpha, ply + 1, ctx)
            if s > alpha and (r or s < beta):
                s = -deep_negamax(b, depth - 1, -beta, -alpha, ply + 1, ctx)
        b.unmake(u)
        if s > best:
            best, best_m = s, m
        if best > alpha:
            alpha = best
        if alpha >= beta:
            if quiet:
                ks = ctx.killers.setdefault(ply, [])
                if m not in ks:
                    ks.insert(0, m)
                    del ks[2:]
                hist[m] = hist.get(m, 0) + depth * depth
            break
    if legal == 0:
        return -MATE + ply if in_check else 0
    if len(ctx.tt) > TT_MAX:
        ctx.tt.clear()
    ctx.tt[key] = (depth, 1 if best >= beta else (-1 if best <= a0 else 0), best, best_m)
    return best


def deep_choose(b, legal, depth_max, tlimit):
    """Iterative deepening with the stronger search; returns the best move found in the time."""
    ctx = Ctx()
    ctx.tt, ctx.killers, ctx.hist = {}, {}, {}
    ctx.deadline = time.time() + tlimit
    order = list(legal)
    best_m = order[0]
    for d in range(1, depth_max + 1):
        alpha, cur_best, cur_m = -INF, -INF, None
        try:
            for n, m in enumerate(order):
                u = b.make(m)
                try:
                    if n == 0:
                        s = -deep_negamax(b, d - 1, -INF, INF, 1, ctx)
                    else:
                        s = -deep_negamax(b, d - 1, -alpha - 1, -alpha, 1, ctx)
                        if s > alpha:
                            s = -deep_negamax(b, d - 1, -INF, -alpha, 1, ctx)
                finally:
                    b.unmake(u)
                if s > cur_best:
                    cur_best, cur_m = s, m
                    alpha = max(alpha, s)
        except Timeout:
            if cur_m is not None and cur_m != order[0] and cur_best > -INF:
                best_m = cur_m              # a move already proved better than the last best at this depth
            break
        best_m = cur_m
        order.remove(cur_m)
        order.insert(0, cur_m)
        if abs(cur_best) > MATE - 100 or time.time() > ctx.deadline - tlimit * 0.45:
            break                           # a forced mate, or the next depth wouldn't finish in time
    return best_m


_BOOK_POS = None


def book_moves(b):
    """Opening-book continuations from this position (normal chess): {(from, to): how many book lines play it}."""
    global _BOOK_POS
    if b.military or b.army:
        return {}
    if _BOOK_POS is None:
        _BOOK_POS = {}
        sqn = lambda t: (int(t[1]) - 1) * 8 + ord(t[0]) - 97
        for line in OPENING_BOOK.split("\n"):
            bb = Board("normal")
            for t in line.split():
                f, to = sqn(t[:2]), sqn(t[2:4])
                mv = next((m for m in bb.legal() if m[0] == f and m[1] == to), None)
                if mv is None:
                    break
                d = _BOOK_POS.setdefault(bb.key(), {})
                d[(f, to)] = d.get((f, to), 0) + 1
                bb.make(mv)
    return _BOOK_POS.get(b.key(), {})


def book_chance(elo):
    """How often a bot plays a book move when it has one: always from 1300 up."""
    elo = level({e: e for e in LEVELS}, elo)
    return 1.0 if elo >= 1300 else 0.8 if elo >= 900 else 0.5 if elo >= 500 else 0.25


def choose_move(b, elo, tlimit):
    depth_max, noise, rand_p, _ = level(LEVELS, elo)
    legal = b.legal()
    if not legal:
        return None
    if len(legal) == 1:
        return legal[0]
    book = book_moves(b)
    if book and random.random() < book_chance(elo):
        pick = random.choices(list(book), weights=list(book.values()))[0]
        mv = next((m for m in legal if (m[0], m[1]) == pick), None)
        if mv is not None:
            return mv
    if random.random() < rand_p:
        return random.choice(legal)
    random.shuffle(legal)
    b.order(legal)
    if depth_max > LEVELS[1500][0]:                # 1700 and up
        return deep_choose(b, legal, depth_max, tlimit)
    color = b.turn
    quick = []                                   # static look at every move: fallback if the search runs out of time
    for m in legal:
        u = b.make(m)
        quick.append((b.evaluate() * color, m))
        b.unmake(u)
    ctx = Ctx()
    end = time.time() + tlimit
    result = None
    for d in range(1, depth_max + 1):
        ctx.deadline = end
        res = []
        try:
            alpha = -INF
            for m in legal:
                u = b.make(m)
                if noise:
                    s = -negamax(b, d - 1, -INF, INF, 1, ctx)
                else:
                    s = -negamax(b, d - 1, -INF, -alpha, 1, ctx)
                b.unmake(u)
                res.append((s, m))
                if s > alpha:
                    alpha = s
        except Timeout:
            if d == 1:                           # keep what was searched, static scores for the rest
                done = {mv for _, mv in res}
                result = res + [q for q in quick if q[1] not in done]
            break
        result = res
        if time.time() > end or abs(alpha) > MATE - 100:
            break
        legal = [m for s, m in sorted(result, key=lambda x: -x[0])]
    if not result:
        return legal[0]
    if noise:
        return max(result, key=lambda x: x[0] + random.gauss(0, noise))[1]
    return max(result, key=lambda x: x[0])[1]


# ----------------------------------------------------------------------------
# Four-player board (chess.com style FFA: standard 14x14, or Military 17x17)
# ----------------------------------------------------------------------------
PLAYER_NAMES = ["Red", "Blue", "Yellow", "Green"]
PLAYER_COLORS = [(214, 60, 60), (62, 108, 226), (232, 196, 36), (56, 168, 78)]
DEAD_COLOR = (128, 128, 128)
FDIRS = [(1, 0), (0, 1), (-1, 0), (0, -1)]          # pawn forward direction per player
SIDE = [(0, 1), (-1, 0), (0, -1), (1, 0)]           # direction from each king to its short-side rook
POINTS = {PAWN: 1, KNIGHT: 3, BISHOP: 5, ROOK: 5, QUEEN: 9, KING: 0}
SAFE_V = {PAWN: 1, KNIGHT: 3, BISHOP: 3.2, ROOK: 5, QUEEN: 9, KING: 0}
NOCAP_LIMIT = 160       # plies without a capture before the game is scored
PIECE_NAME = {PAWN: "pawn", KNIGHT: "knight", BISHOP: "bishop", ROOK: "rook", QUEEN: "queen", KING: "king"}

# Army variants: unit name + 3 letter tag drawn on the piece.
# EDIT THIS TABLE to match the units from the video. Only "Soldier = pawn" is confirmed;
# the others are placeholders that move exactly like the chess piece they replace.
ARMY_UNITS = {
    PAWN: ("Soldier", "SOL", "shoots piece ahead"),
    KNIGHT: ("Helicopter", "HEL", "2 jumps per turn"),
    BISHOP: ("Artillery", "ART", "shoots any piece, CD 3"),
    ROOK: ("Tank", "TNK", "rolls over enemies"),
    QUEEN: ("Fighter Jet", "JET", "blast radius 1"),
    KING: ("Commander", "CMD", ""),
}


class Board4:
    def __init__(self, layout="standard", army=False, teams=False):
        self.layout = layout
        self.army = army
        self.teams = teams                 # 2v2: Red + Yellow against Blue + Green
        self.hostile = [[o != p and (not teams or o % 2 != p % 2) for o in range(4)] for p in range(4)]
        self.cd = {}
        self.N, self.cut = (17, 4) if layout == "military" else (14, 3)
        N, cut = self.N, self.cut
        self.ok = [not ((r < cut or r > N - 1 - cut) and (c < cut or c > N - 1 - cut))
                   for r in range(N) for c in range(N)]
        self.sq = [None] * (N * N)
        self.alive = [True] * 4
        self.score = [0] * 4
        self.kings = [-1] * 4
        self.turn = 0
        self.since_cap = 0
        self.dbl = layout == "standard"                      # pawn double step
        if layout == "military":
            rows = [[ROOK, ROOK, QUEEN, ROOK, KING, ROOK, QUEEN, ROOK, ROOK],
                    [BISHOP, KNIGHT, KNIGHT, BISHOP, KNIGHT, BISHOP, KNIGHT, KNIGHT, BISHOP],
                    [PAWN] * 9, [PAWN] * 9]
        else:
            rows = [[ROOK, KNIGHT, BISHOP, QUEEN, KING, BISHOP, KNIGHT, ROOK], [PAWN] * 8]
        for p in range(4):
            for r, row in enumerate(rows):
                for c, k in enumerate(row):
                    rr, cc = r, cut + c
                    for _ in range(p):                      # rotate clockwise 90 degrees per seat
                        rr, cc = N - 1 - cc, rr
                    self.sq[rr * N + cc] = (p, k)
                    if k == KING:
                        self.kings[p] = rr * N + cc
        # castling (standard layout only)
        self.step = [d[0] * N + d[1] for d in SIDE]
        self.king_home = list(self.kings)
        self.rook_home = {}
        self.cr = tuple(frozenset() for _ in range(4))
        if layout == "standard":
            self.cr = tuple(frozenset("KQ") for _ in range(4))
            for p in range(4):
                s, ki = self.step[p], self.kings[p]
                self.rook_home[ki + 3 * s] = (p, "K")
                self.rook_home[ki - 4 * s] = (p, "Q")

    def foes(self, p):
        """foes(p)[o] is True when player p may capture / attack pieces owned by o (dead pieces are fair game)."""
        h, al = self.hostile[p], self.alive
        return [h[o] or (o != p and not al[o]) for o in range(4)]

    def is_foe(self, p, x):
        o = x[0]
        return o != p and (self.hostile[p][o] or not self.alive[o])

    def over(self):
        al = self.alive
        if sum(al) <= 1:
            return True
        return self.teams and (not (al[0] or al[2]) or not (al[1] or al[3]))

    def is_promo(self, p, r, c):
        e = self.N - 1 - self.cut
        return (r == e, c == e, r == self.cut, c == self.cut)[p]

    def on_start(self, p, r, c):
        e = self.N - 2
        return (r == 1, c == 1, r == e, c == e)[p]

    def pseudo(self, p):
        hs = self.foes(p)
        sq, N = self.sq, self.N
        out = []
        ap = out.append
        for i in range(N * N):
            pc = sq[i]
            if pc is not None and pc[0] == p:
                self._piece_moves(i, pc[1], p, hs, ap)
        if self.army:                                           # artillery: hit any non-own non-king piece
            targets = None
            for i in range(N * N):
                pc = sq[i]
                if pc is not None and pc[0] == p and pc[1] == BISHOP and not self.cd.get(i):
                    if targets is None:
                        targets = [t for t in range(N * N) if sq[t] is not None and hs[sq[t][0]] and sq[t][1] != KING]
                    for t in targets:
                        ap((i, t, 5))
        return out

    def pseudo_from(self, i, p):
        """Moves of the one piece on square i (no artillery shots)."""
        out = []
        self._piece_moves(i, self.sq[i][1], p, self.foes(p), out.append)
        return out

    def _piece_moves(self, i, k, p, hs, ap):
        sq, ok, N = self.sq, self.ok, self.N
        r, c = divmod(i, N)
        if k == PAWN:
            dr, dc = FDIRS[p]
            nr, nc = r + dr, c + dc
            if self.army and 0 <= nr < N and 0 <= nc < N and ok[nr * N + nc]:      # soldier shot
                x = sq[nr * N + nc]
                if x is not None and hs[x[0]] and x[1] != KING:
                    ap((i, nr * N + nc, 5))
            if 0 <= nr < N and 0 <= nc < N and ok[nr * N + nc] and sq[nr * N + nc] is None:
                ap((i, nr * N + nc, 1 if self.is_promo(p, nr, nc) else 0))
                if self.dbl and self.on_start(p, r, c):
                    r2, c2 = nr + dr, nc + dc
                    if ok[r2 * N + c2] and sq[r2 * N + c2] is None:
                        ap((i, r2 * N + c2, 0))
            perps = ((0, -1), (0, 1)) if dr else ((-1, 0), (1, 0))
            for pr_, pc_ in perps:
                nr, nc = r + dr + pr_, c + dc + pc_
                if 0 <= nr < N and 0 <= nc < N and ok[nr * N + nc]:
                    x = sq[nr * N + nc]
                    if x is not None and hs[x[0]] and x[1] != KING:
                        ap((i, nr * N + nc, 1 if self.is_promo(p, nr, nc) else 0))
        elif k == KNIGHT or k == KING:
            for dr, dc in (KN_D if k == KNIGHT else KG_D):
                nr, nc = r + dr, c + dc
                if 0 <= nr < N and 0 <= nc < N and ok[nr * N + nc]:
                    x = sq[nr * N + nc]
                    if x is None or (hs[x[0]] and x[1] != KING):
                        ap((i, nr * N + nc, 0))
            if k == KING and self.cr[p] and i == self.king_home[p]:
                self._castles(i, p, ap)
            elif k == KNIGHT and self.army:
                self._heli(i, p, ap)
        else:
            dirs = ORTH if k == ROOK else DIAG if k == BISHOP else KG_D
            for dr, dc in dirs:
                nr, nc = r + dr, c + dc
                rolled = False
                while 0 <= nr < N and 0 <= nc < N and ok[nr * N + nc]:
                    x = sq[nr * N + nc]
                    if x is None:
                        ap((i, nr * N + nc, 9 if rolled else 0))
                    else:
                        if hs[x[0]] and x[1] != KING:
                            ap((i, nr * N + nc, 9 if rolled else 0))
                            if self.army and k == ROOK:                  # tank keeps rolling
                                rolled = True
                                nr += dr
                                nc += dc
                                continue
                        break
                    nr += dr
                    nc += dc

    def _heli(self, i, p, ap):
        hs = self.foes(p)
        sq, ok, N = self.sq, self.ok, self.N
        r, c = divmod(i, N)
        for dr, dc in KN_D:
            vr, vc = r + dr, c + dc
            if not (0 <= vr < N and 0 <= vc < N and ok[vr * N + vc]):
                continue
            v = vr * N + vc
            x = sq[v]
            if x is not None and (not hs[x[0]] or x[1] == KING):
                continue
            for er, ec in KN_D:
                wr, wc = vr + er, vc + ec
                if 0 <= wr < N and 0 <= wc < N and ok[wr * N + wc]:
                    w = wr * N + wc
                    y = sq[w]
                    if w == i:                         # out and back: only when the first landing captures
                        if x is not None:
                            ap((i, w, 1000 + v))
                    elif not (y is not None and (not hs[y[0]] or y[1] == KING)):
                        ap((i, w, 1000 + v))

    def blast_squares(self, t, p):
        sq, ok, N = self.sq, self.ok, self.N
        r, c = divmod(t, N)
        out = []
        for dr, dc in KG_D:
            nr, nc = r + dr, c + dc
            if 0 <= nr < N and 0 <= nc < N and ok[nr * N + nc]:
                x = sq[nr * N + nc]
                if x is not None and x[1] != KING and (JET_HITS_OWN or self.is_foe(p, x)):
                    out.append(nr * N + nc)
        return out

    def _castles(self, i, p, ap):
        sq, s = self.sq, self.step[p]
        if self.attacked(i, p):
            return
        rights = self.cr[p]
        if "K" in rights and sq[i + s] is None and sq[i + 2 * s] is None and sq[i + 3 * s] == (p, ROOK) \
                and not self.attacked(i + s, p) and not self.attacked(i + 2 * s, p):
            ap((i, i + 2 * s, 2))
        if "Q" in rights and sq[i - s] is None and sq[i - 2 * s] is None and sq[i - 3 * s] is None \
                and sq[i - 4 * s] == (p, ROOK) \
                and not self.attacked(i - s, p) and not self.attacked(i - 2 * s, p):
            ap((i, i - 2 * s, 3))

    def attacked(self, s, me):
        sq, ok, al, N = self.sq, self.ok, self.alive, self.N
        r, c = divmod(s, N)
        foe = [o != me and al[o] and not (self.teams and o % 2 == me % 2) for o in range(4)]
        for q in range(4):
            if not foe[q]:
                continue
            dr, dc = FDIRS[q]
            pr_, pc_ = (0, 1) if dr else (1, 0)
            for sg in (-1, 1):
                rr, cc = r - dr - sg * pr_, c - dc - sg * pc_
                if 0 <= rr < N and 0 <= cc < N:
                    x = sq[rr * N + cc]
                    if x is not None and x[0] == q and x[1] == PAWN:
                        return True
        for dirs, kind in ((KN_D, KNIGHT), (KG_D, KING)):
            for dr, dc in dirs:
                nr, nc = r + dr, c + dc
                if 0 <= nr < N and 0 <= nc < N:
                    x = sq[nr * N + nc]
                    if x is not None and x[1] == kind and foe[x[0]]:
                        return True
        for dirs, kind in ((ORTH, ROOK), (DIAG, BISHOP)):
            for dr, dc in dirs:
                nr, nc = r + dr, c + dc
                if self.army and kind == ROOK:          # tanks roll over everything except their own pieces and kings
                    owners, first = set(), True
                    while 0 <= nr < N and 0 <= nc < N and ok[nr * N + nc]:
                        x = sq[nr * N + nc]
                        if x is not None:
                            o = x[0]
                            if foe[o] and ((x[1] == ROOK and (o % 2 if self.teams else o) not in owners) or (x[1] == QUEEN and first)):
                                return True
                            if x[1] == KING:
                                break
                            if al[o]:
                                owners.add(o % 2 if self.teams else o)
                            first = False
                        nr += dr
                        nc += dc
                    continue
                while 0 <= nr < N and 0 <= nc < N and ok[nr * N + nc]:
                    x = sq[nr * N + nc]
                    if x is not None:
                        if foe[x[0]] and (x[1] == kind or x[1] == QUEEN):
                            return True
                        break
                    nr += dr
                    nc += dc
        return False

    def make(self, m, p):
        f, t, fl = m
        sq = self.sq
        pc, cap, old = sq[f], (sq[t] if t != f else None), self.cr
        extra = None
        old_cd = self.cd
        ticked = {}
        for s, n in old_cd.items():                    # the mover's artillery cooldowns tick down
            if sq[s] is not None and sq[s][0] == p:
                n -= 1
            if n > 0:
                ticked[s] = n
        if fl == 5:                                    # ranged shot: shooter stays put
            sq[t] = None
            touched = [t]
        else:
            sq[f] = None
            sq[t] = (p, PROMO4[fl]) if fl in PROMO4 else pc
            if fl == 2 or fl == 3:
                s = self.step[p]
                if fl == 2:
                    sq[f + s], sq[f + 3 * s] = sq[f + 3 * s], None
                else:
                    sq[f - s], sq[f - 4 * s] = sq[f - 4 * s], None
            elif fl == 9:                              # tank: crushes every piece it rolls over
                extra = [(n, sq[n]) for n in roll_path(f, t, self.N) if sq[n] is not None]
                for n, _ in extra:
                    sq[n] = None
            elif fl >= 1000:
                v = fl - 1000
                if sq[v] is not None:
                    extra = [(v, sq[v])]
                    sq[v] = None
            if self.army and pc[1] == QUEEN and cap is not None:          # jet blast
                bl = self.blast_squares(t, p)
                if bl:
                    extra = (extra or []) + [(n, sq[n]) for n in bl]
                    for n in bl:
                        sq[n] = None
            if pc[1] == KING:
                self.kings[p] = t
            touched = [f, t]
        if self.rook_home:
            if extra:
                touched = touched + [n for n, _ in extra]
            rm = set()
            if pc[1] == KING and f == self.king_home[p] and fl != 5:
                rm.update(((p, "K"), (p, "Q")))
            for sqi in touched:
                if sqi in self.rook_home:
                    rm.add(self.rook_home[sqi])
            if rm:
                new = list(old)
                for q, side in rm:
                    new[q] = new[q] - {side}
                self.cr = tuple(new)
        if old_cd or (fl == 5 and pc[1] == BISHOP):
            new = ticked
            new.pop(t, None)
            for n2, _ in (extra or ()):
                new.pop(n2, None)
            if fl == 5:
                if pc[1] == BISHOP:
                    new[f] = ARTILLERY_COOLDOWN
            elif f in new:
                new[t] = new.pop(f)
            self.cd = new
        return (f, t, pc, cap, old, fl, extra, old_cd)

    def unmake(self, u):
        f, t, pc, cap, old, fl, extra, old_cd = u
        self.cd = old_cd
        p = pc[0]
        sq = self.sq
        sq[t] = cap
        sq[f] = pc
        if fl == 2 or fl == 3:
            s = self.step[p]
            if fl == 2:
                sq[f + 3 * s], sq[f + s] = sq[f + s], None
            else:
                sq[f - 4 * s], sq[f - s] = sq[f - s], None
        if extra:
            for n, x in extra:
                sq[n] = x
        if pc[1] == KING:
            self.kings[p] = f
        self.cr = old

    def legal(self, p):
        res = []
        for m in self.pseudo(p):
            u = self.make(m, p)
            if not self.attacked(self.kings[p], p):
                res.append(m)
            self.unmake(u)
        return res

    def in_check(self, p):
        return self.attacked(self.kings[p], p)


ATT_V = {PAWN: 1, KNIGHT: 3, BISHOP: 3.2, ROOK: 5, QUEEN: 9, KING: 30}     # attacker values (a king recaptures last)


def least_attacker(b, s, side):
    """Value of the cheapest piece of the players in `side` (4 booleans) that attacks square s, or None.
    Army units are treated as their chess shapes, plus soldiers shooting ahead.  Artillery (which can hit any
    piece) is left out: that threat is always there, so it says nothing about which move is safer."""
    sq, N = b.sq, b.N
    r, c = divmod(s, N)
    best = None
    for q in range(4):
        if not side[q]:
            continue
        dr, dc = FDIRS[q]
        pr_, pc_ = (0, 1) if dr else (1, 0)
        for sg in (-1, 1):
            rr, cc = r - dr - sg * pr_, c - dc - sg * pc_
            if 0 <= rr < N and 0 <= cc < N:
                x = sq[rr * N + cc]
                if x is not None and x[0] == q and x[1] == PAWN:
                    return 1
        if b.army:                                         # a soldier shoots the square in front of it
            rr, cc = r - dr, c - dc
            if 0 <= rr < N and 0 <= cc < N:
                x = sq[rr * N + cc]
                if x is not None and x[0] == q and x[1] == PAWN:
                    return 1
    for dirs, kind in ((KN_D, KNIGHT), (KG_D, KING)):
        for dr, dc in dirs:
            nr, nc = r + dr, c + dc
            if 0 <= nr < N and 0 <= nc < N:
                x = sq[nr * N + nc]
                if x is not None and x[1] == kind and side[x[0]]:
                    if kind == KNIGHT:
                        return 3
                    best = ATT_V[KING]
    for dirs, kind in ((DIAG, BISHOP), (ORTH, ROOK)):
        for dr, dc in dirs:
            nr, nc = r + dr, c + dc
            while 0 <= nr < N and 0 <= nc < N:
                x = sq[nr * N + nc]
                if x is not None:
                    if side[x[0]] and (x[1] == kind or x[1] == QUEEN):
                        v = ATT_V[x[1]]
                        if best is None or v < best:
                            best = v
                    break
                nr += dr
                nc += dc
    return best


def bot4_risk(b, s, kind, foes, friends):
    """What the piece on s probably loses to the next capture: all of it if it hangs, the difference if a cheaper
    piece can take it and we recapture."""
    att = least_attacker(b, s, foes)
    if att is None:
        return 0.0
    v = SAFE_V[kind]
    if least_attacker(b, s, friends) is None:
        return v
    return max(0.0, v - att)


def bot4_home(b, p, i):
    r, c = divmod(i, b.N)
    e = b.N - 1
    return (r == 0, c == 0, r == e, c == e)[p] or (b.layout == "military" and (r == 1, c == 1, r == e - 1, c == e - 1)[p])


def bot4_move(b, p, elo, legal):
    """4-player bots: every move is scored by what it wins, what the next captures would cost us (the moved piece
    and anything left hanging, counting defenders), the threats it makes, checks and mates, and opening sense
    (develop the knights and bishops, castle, keep the king and queen home early)."""
    noise, rand_p = level(LEVELS4, elo)
    if random.random() < rand_p:
        return random.choice(legal)
    al = b.alive
    foes = [q != p and al[q] and b.hostile[p][q] for q in range(4)]
    friends = [q == p or (al[q] and not b.hostile[p][q]) for q in range(4)]
    mine = [i for i, x in enumerate(b.sq) if x is not None and x[0] == p and x[1] != KING]
    undeveloped = sum(1 for i in mine if b.sq[i][1] in (KNIGHT, BISHOP) and bot4_home(b, p, i))
    can_castle = bool(b.cr[p]) and b.kings[p] == b.king_home[p]
    sharp = elo >= 1100
    best, best_s = None, -1e9
    mid = (b.N - 1) / 2
    for m in legal:
        f, t, fl = m
        pc, cap = b.sq[f], b.sq[t]
        kind = pc[1]
        gain = POINTS[cap[1]] if (cap and b.alive[cap[0]]) else 0
        loss = 0.0
        if b.army:
            extra_sq = [fl - 1000] if fl >= 1000 else []
            if fl == 9:
                extra_sq = roll_path(f, t, b.N)
            if kind == QUEEN and cap and fl != 5:
                extra_sq += b.blast_squares(t, p)
            for n in extra_sq:
                x = b.sq[n]
                if x is None:
                    continue
                if not b.is_foe(p, x):
                    loss += SAFE_V[x[1]]
                elif b.alive[x[0]]:
                    gain += POINTS[x[1]]
        dest = f if fl == 5 else t
        u = b.make(m, p)
        moved = b.sq[dest][1] if b.sq[dest] is not None else kind
        s = gain - loss + (8 if fl == 1 else 0)
        # what the next captures cost: the biggest loss counts fully, a second one partly (others may take it too)
        risks = sorted((bot4_risk(b, i if i != f else dest, b.sq[i if i != f else dest][1], foes, friends)
                        for i in mine if b.sq[i if i != f else dest] is not None), reverse=True)
        if risks:
            s -= risks[0] * 0.9 + (risks[1] * 0.3 if len(risks) > 1 else 0)
        if sharp and fl != 5 and moved != KING:          # threats: enemy pieces the moved piece now hits
            hits = []
            for x2 in b.pseudo_from(dest, p):
                y = b.sq[x2[1]]
                if y is not None and foes[y[0]] and y[1] != KING:
                    gain2 = SAFE_V[y[1]] if least_attacker(b, x2[1], [q == y[0] or (al[q] and not b.hostile[y[0]][q])
                                                                        for q in range(4)]) is None \
                        else SAFE_V[y[1]] - SAFE_V[moved]
                    if gain2 > 0:
                        hits.append(gain2)
            hits.sort(reverse=True)
            if hits:
                s += hits[0] * 0.15 + (hits[1] * 0.35 if len(hits) > 1 else 0)          # a fork is hard to escape
        if elo >= 900:
            for q in range(4):
                if q != p and b.alive[q] and b.hostile[p][q] and b.attacked(b.kings[q], q):
                    s += 1.2
                    if elo >= 1100 and not b.legal(q):
                        s += 20
        b.unmake(u)
        r, c = divmod(t, b.N)
        if kind in (KNIGHT, BISHOP, PAWN) and fl != 5:
            s += (mid - abs(r - mid) + mid - abs(c - mid)) * 0.04
        if elo >= 500:                                     # opening sense
            if fl in (2, 3):
                s += 0.8
            elif kind == KING and can_castle:
                s -= 0.7
            elif kind in (KNIGHT, BISHOP) and bot4_home(b, p, f) and not bot4_home(b, p, t):
                s += 0.35
            elif kind == QUEEN and gain == 0 and undeveloped >= 2:
                s -= 0.4
            elif kind == ROOK and gain == 0 and can_castle:
                s -= 0.2
        if kind == QUEEN and gain == 0:
            s -= 0.3
        s += random.gauss(0, noise)
        if s > best_s:
            best, best_s = m, s
    return best


# ----------------------------------------------------------------------------
# Rendering helpers
# ----------------------------------------------------------------------------
W, H = 1000, 760               # design size of the menu screens (drawn centered in the window)
WIN_W = 1200                   # the window: games use the extra width for a wider side panel
VIEW_DX = (WIN_W - W) // 2     # where menu screens sit inside the window
MOUSE_DX = [0]                 # subtracted from mouse positions while a menu screen is shown


def mouse_pos():
    x, y = pygame.mouse.get_pos()
    return x - MOUSE_DX[0], y
BOARD_PX = 720
LIGHT, DARK = (238, 216, 180), (172, 128, 92)
BG = (36, 34, 32)
PANEL = (50, 47, 44)
TEXT = (235, 232, 226)
MUTED = (160, 155, 148)
ACCENT = (110, 170, 90)


class Glyphs:
    def __init__(self):
        self.path = None
        for name in ("applesymbols", "arialunicodems", "dejavusans", "segoeuisymbol",
                     "notosanssymbols2", "symbola", "freeserif", "menlo", "arial"):
            path = pygame.font.match_font(name)
            if not path:
                continue
            try:
                f = pygame.font.Font(path, 40)
                if all(m is not None for m in f.metrics("".join(GLYPH.values()))):
                    self.path = path
                    break
            except Exception:
                pass
        self.cache = {}
        self.fonts = {}

    def get(self, kind, fill, outline, size, label=None):
        key = (kind, fill, outline, size, label)
        if len(self.cache) > 1500:
            self.cache.clear()
        s = self.cache.get(key)
        if s is not None:
            return s
        if self.path:
            fs = int(size * 0.92)
            font = self.fonts.setdefault(fs, pygame.font.Font(self.path, fs))
            base = font.render(GLYPH[kind], True, fill)
            edge = font.render(GLYPH[kind], True, outline)
            w, h = base.get_size()
            s = pygame.Surface((w + 4, h + 4), pygame.SRCALPHA)
            for dx in (0, 2, 4):
                for dy in (0, 2, 4):
                    if (dx, dy) != (2, 2):
                        s.blit(edge, (dx, dy))
            s.blit(base, (2, 2))
        else:
            s = pygame.Surface((size, size), pygame.SRCALPHA)
            pygame.draw.circle(s, outline, (size // 2, size // 2), int(size * 0.42))
            pygame.draw.circle(s, fill, (size // 2, size // 2), int(size * 0.36))
            font = self.fonts.setdefault(("f", size), pygame.font.Font(None, int(size * 0.6)))
            lum = fill[0] * 0.3 + fill[1] * 0.6 + fill[2] * 0.1
            t = font.render(LETTER[kind] or "P", True, (20, 20, 20) if lum > 120 else (240, 240, 240))
            s.blit(t, t.get_rect(center=(size // 2, size // 2)))
        if label:
            lf = self.fonts.setdefault(("lbl", size), pygame.font.Font(None, max(13, size // 4)))
            t, sh = lf.render(label, True, (255, 255, 255)), lf.render(label, True, (0, 0, 0))
            pos = ((s.get_width() - t.get_width()) // 2, int(s.get_height() * 0.76))
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                s.blit(sh, (pos[0] + dx, pos[1] + dy))
            s.blit(t, pos)
        self.cache[key] = s
        return s


FONTS = {}


def font(size):
    if size not in FONTS:
        FONTS[size] = pygame.font.Font(None, size)
    return FONTS[size]


def text(surf, s, size, pos, color=TEXT, center=False, right=False):
    img = font(size).render(s, True, color)
    rect = img.get_rect()
    if center:
        rect.center = pos
    elif right:
        rect.topright = pos
    else:
        rect.topleft = pos
    surf.blit(img, rect)
    return rect


def button(surf, rect, label, selected=False, enabled=True):
    mouse = mouse_pos()
    hover = rect.collidepoint(mouse) and enabled
    col = ACCENT if selected else (88, 84, 80) if hover else (68, 64, 60)
    if not enabled:
        col = (52, 50, 48)
    pygame.draw.rect(surf, col, rect, border_radius=8)
    text(surf, label, 26, rect.center, TEXT if enabled else MUTED, center=True)


def fmt_clock(t):
    t = max(0, t)
    return "%d:%02d" % (t // 60, t % 60) if t >= 10 else "%d:%04.1f" % (t // 60, t % 60)


# ----------------------------------------------------------------------------
# Game controllers
# ----------------------------------------------------------------------------
class AnimMixin:
    """0.5 second slide animations (4x faster when self.fast is set)."""
    anim = None
    fast = False

    def start_anim(self, items, ghosts, shots=(), blasts=(), span=1.0):
        self.anim = {"t0": time.time(), "dur": 0.12 if self.fast else 0.5, "items": items, "ghosts": ghosts,
                     "shots": shots, "blasts": blasts, "span": span, "cell": self.cell}

    def animating(self):
        a = self.anim
        if a and time.time() - a["t0"] >= a["dur"]:
            self.anim = None
        return self.anim is not None

    def hidden_squares(self):
        return {it[3] for it in self.anim["items"]} if self.anim else set()

    def draw_anim(self, s):
        a = self.anim
        if not a:
            return
        raw = min(1.0, (time.time() - a["t0"]) / a["dur"])
        span = a["span"]
        rm = min(1.0, raw / span)
        default_until = span if span < 1.0 else 0.85
        for g in a["ghosts"]:
            if raw < (g[2] if len(g) > 2 else default_until):
                s.blit(g[0], g[0].get_rect(center=g[1]))

        def lerp(p, q, e):
            return (p[0] + (q[0] - p[0]) * e, p[1] + (q[1] - p[1]) * e)

        def ease(u):
            return u * u * (3 - 2 * u)
        for it in a["items"]:
            img, c0, c1 = it[0], it[1], it[2]
            via = it[4] if len(it) > 4 else None
            if via is None:
                pos = lerp(c0, c1, ease(rm))
            elif rm < 0.5:
                pos = lerp(c0, via, ease(rm * 2))
            else:
                pos = lerp(via, c1, ease((rm - 0.5) * 2))
            s.blit(img, img.get_rect(center=pos))
        cell = a["cell"]
        for c0, c1 in a["shots"]:
            if raw < 0.7:
                pos = lerp(c0, c1, raw / 0.7)
                pygame.draw.line(s, (255, 190, 60), c0, pos, 3)
                pygame.draw.circle(s, (255, 240, 150), (int(pos[0]), int(pos[1])), max(4, cell // 7))
            else:
                rad = int(cell * 0.6 * (raw - 0.7) / 0.3)
                pygame.draw.circle(s, (255, 120, 40), (int(c1[0]), int(c1[1])), max(2, rad), 3)
        for c in a["blasts"]:
            if raw > span:
                rad = int(cell * 1.5 * (raw - span) / max(0.01, 1 - span))
                pygame.draw.circle(s, (255, 140, 40), c, max(2, rad), 4)
                pygame.draw.circle(s, (255, 225, 100), c, max(1, rad // 2), 3)


class ChoiceMixin:
    """Little popup used for promotions and for ambiguous army moves."""
    choice = None

    def open_choice(self, options):
        self.choice = options

    def choice_rects(self):
        w, h, gap = 300, 36, 6
        total = (h + gap) * len(self.choice) + 50
        x = 20 + (BOARD_PX - w) // 2
        y = 20 + (BOARD_PX - total) // 2
        return pygame.Rect(x, y, w, total), \
            [pygame.Rect(x + 12, y + 40 + i * (h + gap), w - 24, h) for i in range(len(self.choice))]

    def draw_choice(self, s):
        if not self.choice:
            return
        box, rects = self.choice_rects()
        pygame.draw.rect(s, (24, 22, 20), box, border_radius=12)
        pygame.draw.rect(s, ACCENT, box, 2, border_radius=12)
        text(s, "Choose (right-click cancels)", 24, (box.centerx, box.y + 20), TEXT, center=True)
        for (label, _), rect in zip(self.choice, rects):
            button(s, rect, label)

    def choice_click(self, pos):
        _, rects = self.choice_rects()
        for (label, mv), rect in zip(self.choice, rects):
            if rect.collidepoint(pos):
                self.choice = None
                self.play(mv)
                return
        self.cancel()


def draw_markers(s, moves, centers, cell, occupied, qsq=frozenset(), heli_min=100):
    """Draw legal-move hints: dot/ring = move, red cross-hair = fires, blue = double jump, orange = jet blast."""
    for m in sorted(moves, key=lambda mv: (mv[2] == 5, mv[2] >= heli_min)):
        t, fl = m[1], m[2]
        cx, cy = centers(t)
        if fl == 5:
            pygame.draw.circle(s, (220, 60, 50), (cx, cy), max(6, cell // 3), 3)
            d = max(8, cell // 2 - 4)
            pygame.draw.line(s, (220, 60, 50), (cx - d, cy), (cx + d, cy), 2)
            pygame.draw.line(s, (220, 60, 50), (cx, cy - d), (cx, cy + d), 2)
        elif fl == 9:                                      # tank rolls over pieces on the way
            pygame.draw.circle(s, (150, 90, 200), (cx, cy), max(5, cell // 2 - 3), 3)
            pygame.draw.rect(s, (150, 90, 200), (cx - cell // 8, cy - cell // 8, cell // 4, cell // 4))
        elif fl >= heli_min:
            pygame.draw.circle(s, (70, 130, 230), (cx, cy), max(5, cell // 2 - 3), 3)
            pygame.draw.circle(s, (70, 130, 230), (cx, cy), max(3, cell // 10))
        elif occupied(t):
            col = (240, 150, 40) if m[0] in qsq else (90, 160, 90)
            pygame.draw.circle(s, col, (cx, cy), max(6, cell // 2 - 2), 4)
        else:
            pygame.draw.circle(s, (90, 160, 90), (cx, cy), max(3, cell // 8))


def draw_cooldowns(s, cd, center, cell, hidden):
    """Small red badge with the turns left on every artillery that is reloading."""
    for sq_i, n in cd.items():
        if sq_i in hidden:
            continue
        cx, cy = center(sq_i)
        pos = (cx + cell // 2 - max(8, cell // 6), cy - cell // 2 + max(8, cell // 6))
        pygame.draw.circle(s, (200, 50, 45), pos, max(8, cell // 6))
        text(s, str(n), max(16, cell // 3), pos, (255, 255, 255), center=True)


def draw_legend(s, x, y):
    text(s, "Units", 22, (x, y), MUTED)
    y += 20
    for k in (PAWN, KNIGHT, BISHOP, ROOK, QUEEN, KING):
        n, a, blurb = ARMY_UNITS[k]
        text(s, "%s %s" % (a, blurb or n), 19, (x, y))
        y += 18
    return y + 8


# ----------------------------------------------------------------------------
# Game review: classify every move of a finished 2-player game
# ----------------------------------------------------------------------------
REVIEW_CATS = [("Brilliant", (27, 172, 166)), ("Great", (92, 139, 220)), ("Tricky", (164, 106, 196)),
               ("Best", (129, 182, 76)), ("Excellent", (104, 160, 60)), ("Good", (150, 175, 139)),
               ("Book", (168, 128, 90)), ("Forced", (140, 140, 140)), ("Inaccuracy", (247, 198, 49)),
               ("Mistake", (255, 160, 60)), ("Miss", (255, 119, 105)), ("Blunder", (220, 50, 47))]
REVIEW_COLOR = dict(REVIEW_CATS)
GOOD_CATS = ("Best", "Great", "Brilliant", "Book", "Forced")     # no "better move" to suggest for these

# A small opening book (normal chess / Blitz): popular lines, from-square to-square.  A move is "Book" while
# the whole game so far follows one of these lines.
OPENING_BOOK = """
e2e4 e7e5 g1f3 b8c6 f1b5 a7a6 b5a4 g8f6 e1g1 f8e7 f1e1 b7b5 a4b3 d7d6 c2c3 e8g8
e2e4 e7e5 g1f3 b8c6 f1b5 g8f6 e1g1 f6e4 d2d4 e4d6
e2e4 e7e5 g1f3 b8c6 f1c4 f8c5 c2c3 g8f6 d2d3 d7d6
e2e4 e7e5 g1f3 b8c6 f1c4 g8f6 d2d3 f8e7
e2e4 e7e5 g1f3 b8c6 d2d4 e5d4 f3d4 g8f6 d4c6 b7c6
e2e4 e7e5 g1f3 b8c6 b1c3 g8f6 d2d4 e5d4 f3d4
e2e4 e7e5 g1f3 g8f6 f3e5 d7d6 e5f3 f6e4 d2d4 d6d5
e2e4 e7e5 g1f3 d7d6 d2d4 g8f6 b1c3 b8d7
e2e4 e7e5 f2f4 e5f4 g1f3 g7g5
e2e4 e7e5 b1c3 g8f6 f2f4 d7d5
e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6 b1c3 a7a6 c1e3 e7e5
e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6 b1c3 g7g6 c1e3 f8g7
e2e4 c7c5 g1f3 b8c6 d2d4 c5d4 f3d4 g8f6 b1c3 e7e5
e2e4 c7c5 g1f3 e7e6 d2d4 c5d4 f3d4 a7a6
e2e4 c7c5 c2c3 g8f6 e4e5 f6d5 d2d4 c5d4
e2e4 c7c5 d2d4 c5d4 c2c3 d4c3 b1c3
e2e4 e7e6 d2d4 d7d5 b1c3 g8f6 c1g5 f8e7 e4e5 f6d7
e2e4 e7e6 d2d4 d7d5 e4e5 c7c5 c2c3 b8c6 g1f3 d8b6
e2e4 e7e6 d2d4 d7d5 b1c3 f8b4 e4e5 c7c5
e2e4 c7c6 d2d4 d7d5 b1c3 d5e4 c3e4 c8f5 e4g3 f5g6
e2e4 c7c6 d2d4 d7d5 e4e5 c8f5 g1f3 e7e6
e2e4 d7d5 e4d5 d8d5 b1c3 d5a5 d2d4 g8f6
e2e4 d7d6 d2d4 g8f6 b1c3 g7g6 g1f3 f8g7 f1e2 e8g8
e2e4 g8f6 e4e5 f6d5 d2d4 d7d6 g1f3
d2d4 d7d5 c2c4 e7e6 b1c3 g8f6 c1g5 f8e7 e2e3 e8g8 g1f3
d2d4 d7d5 c2c4 d5c4 g1f3 g8f6 e2e3 e7e6 f1c4 c7c5
d2d4 d7d5 c2c4 c7c6 g1f3 g8f6 b1c3 d5c4 a2a4 c8f5
d2d4 d7d5 c1f4 g8f6 e2e3 c7c5 c2c3 b8c6 g1f3 e7e6
d2d4 d7d5 g1f3 g8f6 e2e3 e7e6 f1d3 c7c5
d2d4 g8f6 c1f4 e7e6 e2e3 c7c5 g1f3
d2d4 g8f6 c2c4 g7g6 b1c3 f8g7 e2e4 d7d6 g1f3 e8g8 f1e2 e7e5
d2d4 g8f6 c2c4 g7g6 b1c3 d7d5 c4d5 f6d5 e2e4 d5c3 b2c3 f8g7
d2d4 g8f6 c2c4 e7e6 b1c3 f8b4 e2e3 e8g8 f1d3 d7d5
d2d4 g8f6 c2c4 e7e6 g1f3 b7b6 g2g3 c8b7 f1g2 f8e7
d2d4 g8f6 c2c4 e7e6 g2g3 d7d5 f1g2 f8e7 g1f3 e8g8
d2d4 g8f6 c2c4 c7c5 d4d5 e7e6 b1c3 e6d5 c4d5 d7d6
d2d4 f7f5 g2g3 g8f6 f1g2 e7e6 g1f3 f8e7
c2c4 e7e5 b1c3 g8f6 g1f3 b8c6 g2g3 d7d5
c2c4 c7c5 b1c3 b8c6 g2g3 g7g6 f1g2 f8g7
g1f3 d7d5 g2g3 g8f6 f1g2 e7e6 e1g1 f8e7 d2d3
"""


def _book_prefixes():
    sq = lambda t: (int(t[1]) - 1) * 8 + ord(t[0]) - 97
    out = set()
    for line in OPENING_BOOK.split("\n"):
        moves = [(sq(m[:2]), sq(m[2:4])) for m in line.split()]
        for k in range(1, len(moves) + 1):
            out.add(tuple(moves[:k]))
    return out


BOOK_PREFIXES = _book_prefixes()


def in_book(variant, moves, i):
    """Is move i (0-based) still following one of the book lines?"""
    return variant in ("normal", "blitz") and tuple((m[0], m[1]) for m in moves[:i + 1]) in BOOK_PREFIXES
CLAMP = 1500                       # mate scores count as +-15 pawns when measuring how much a move lost


def _clamp(s):
    return max(-CLAMP, min(CLAMP, s))


def root_scores(b, depth, deadline):
    """Score of every legal move for the side to move (full window, so the numbers are exact at this depth).
    Works on a copy: a search that times out stops mid-move and would leave the board half-changed."""
    b = b.copy()
    ctx = Ctx()
    ctx.deadline = deadline
    legal = b.legal()
    b.order(legal)
    out = {}
    for m in legal:
        u = b.make(m)
        try:
            out[m] = -negamax(b, depth - 1, -INF, INF, 1, ctx)
        finally:
            b.unmake(u)
    return out


def mate_in_one(b):
    """A move that checkmates right away for the side to move, or None."""
    b = b.copy()
    for m in b.legal():
        u = b.make(m)
        mate = b.in_check() and not b.legal()
        b.unmake(u)
        if mate:
            return m
    return None


def fmt_move(b, m):
    """Short notation for move m in position b (before it is played)."""
    f, t, fl = m
    name = lambda i: "%s%d" % (chr(97 + i % b.cols), i // b.cols + 1)
    if fl == 2:
        return "O-O"
    if fl == 3:
        return "O-O-O"
    L = LETTER[abs(b.sq[f])]
    if fl == 5:
        return L + name(f) + "*" + name(t)
    if fl >= 100:
        return L + name(f) + "-" + name(fl - 100) + "-" + name(t)
    s = L + name(f) + ("x" if (b.sq[t] != 0 or fl == 1) else "-") + name(t)
    return s + ("=" + LETTER[PROMO_KIND[fl]] if fl in PROMO_KIND else "")


def sets_trap(b, m, vals, deadline):
    """True if, after move m, the opponent has a capture that looks like it wins material but loses badly."""
    after = b.copy()
    after.make(m)
    mover = b.turn
    try:
        replies = root_scores(after, 3, deadline)
    except Timeout:
        try:
            replies = root_scores(after, 2, float("inf"))
        except Timeout:
            return False
    if len(replies) < 2:
        return False
    best_reply = max(replies.values())
    if best_reply >= 600:                                    # the opponent is winning anyway: no trap needed
        return False
    for (f, t, fl), sc in replies.items():
        if fl == 5 or not after.sq[t] or (after.sq[t] > 0) == (mover < 0):
            continue                                         # only captures of the mover's pieces
        taken, taker = vals[abs(after.sq[t])], vals[abs(after.sq[f])]
        looks_like = taken - (taker if after.attacked(t, mover) else 0)
        if taken >= 300 and looks_like >= 200 and best_reply - sc >= 250:
            return True                                      # the bait: it looks free, but taking it loses
    return False


def classify_move(b, m, budget, last_to=None):
    """Return (category, centipawns lost, best move text, best move, score after the move for the mover)."""
    vals = ARMY_VALS if b.army else VALS
    start = time.time()
    scores = root_scores(b, 1, float("inf"))                 # always have an answer...
    for depth, limit in ((2, max(2 * budget, 0.3)), (3, budget)):
        try:                                                 # ...and look deeper while there is time
            scores = root_scores(b, depth, start + limit)
        except Timeout:
            break
    n = len(scores)
    if m not in scores:                                      # under-promotion: score it on its own
        bb = b.copy()
        bb.make(m)
        scores[m] = -negamax(bb, 1, -INF, INF, 1, Ctx())
    # One-move mates matter most and a short search can miss them: check them directly.
    mate = mate_in_one(b)
    if mate is not None:
        scores[mate] = MATE
    after = b.copy()
    after.make(m)
    if not after.legal():
        scores[m] = MATE if after.in_check() else min(scores[m], 0)
    elif mate_in_one(after) is not None:
        scores[m] = -MATE                                    # this move lets the opponent mate at once
    ranked = sorted(scores.items(), key=lambda kv: -kv[1])
    best_m, best = ranked[0][0], _clamp(ranked[0][1])
    played = _clamp(scores[m])
    second = _clamp(ranked[1][1]) if len(ranked) > 1 else best
    loss = max(0, best - played)
    best_txt = fmt_move(b, best_m)
    if n <= 1:
        return "Forced", loss, best_txt, list(best_m), played          # the only legal move
    if loss <= 10:
        f, t, fl = m
        mover = b.turn
        piece = abs(b.sq[f])
        taken = abs(b.sq[t]) if b.sq[t] and fl != 5 else 0
        sacrifice = False
        if fl not in (2, 3, 5) and vals[piece] >= 300 and vals[piece] - vals[taken] >= 200:
            u = b.make(m)
            attacked = b.attacked(t, -mover)
            defended = b.attacked(t, mover)
            b.unmake(u)
            sacrifice = attacked and (not defended or vals[piece] >= 500)
        if sacrifice and loss <= 25 and played >= -50 and best < 700:
            return "Brilliant", loss, best_txt, list(best_m), played
        recapture = last_to is not None and t == last_to
        if best - second >= 150 and -300 < best < 600 and not recapture:
            return "Great", loss, best_txt, list(best_m), played                   # the only good move, and you found it
    if loss <= 60 and -400 < played < 600 and sets_trap(b, m, vals, time.time() + max(budget, 0.3)):
        return "Tricky", loss, best_txt, list(best_m), played                      # a good move that sets a trap
    if loss <= 10:
        return "Best", loss, best_txt, list(best_m), played
    if loss <= 30:
        return "Excellent", loss, best_txt, list(best_m), played
    if loss <= 60:
        return "Good", loss, best_txt, list(best_m), played
    if best >= 200 and played > -150 and loss >= 150:
        return "Miss", loss, best_txt, list(best_m), played                        # a winning chance was there and slipped away
    if loss <= 120:
        return "Inaccuracy", loss, best_txt, list(best_m), played
    if loss <= 250:
        return "Mistake", loss, best_txt, list(best_m), played
    return "Blunder", loss, best_txt, list(best_m), played


def game_names(g):
    """(white, black) display names for a 2-player game screen."""
    if hasattr(g, "white"):
        return g.white, g.black
    if hasattr(g, "opp_name"):
        me = my_name()
        return (me, g.opp_name[:NAME_MAX]) if g.human == 1 else (g.opp_name[:NAME_MAX], me)
    bot = "Bot %d" % g.elo
    return (my_name(), bot) if g.human == 1 else (bot, my_name())


def game_record(g):
    """The saved form of a finished game (2-player: moves; 4 Player: events).  No analysis yet."""
    variant = getattr(g, "variant", None) or {("standard", False): "4p", ("standard", True): "4parmy",
                                              ("military", False): "4pmil", ("military", True): "4pfull"}[
        (g.b.layout, bool(g.army))]
    base = {"version": 2, "date": time.strftime("%Y-%m-%d %H:%M"), "variant": variant}
    if hasattr(g, "board"):
        w, b = game_names(g)
        base.update(kind=2, white=w, black=b, result=g.result or "", moves=[list(m) for m in g.moves],
                    texts=list(g.log[:len(g.moves)]), analysis=None)
    else:
        names = [(g.names[p] if hasattr(g, "names") else None) or PLAYER_NAMES[p] + " bot" for p in range(4)]
        if 0 <= getattr(g, "human", -1) <= 3:
            names[g.human] = my_name()
        base.update(kind=4, teams=g.teams, names=names, elo=g.elo, events=list(g.events),
                    result=getattr(g, "result_neutral", None) or g.result or "")
    return base


def auto_title(rec):
    if rec.get("kind") == 4 or "names" in rec:
        return " / ".join(str(n) for n in rec.get("names", []))[:60]
    return "%s vs %s" % (rec.get("white", "?"), rec.get("black", "?"))


def write_record(path, rec):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(rec, f)
    os.replace(tmp, path)


def record_for(g):
    """What saving this screen's game writes: a live game, or a replay (with its analysis if it's done)."""
    if getattr(g, "is_replay", False):
        rec = dict(g.rec)
        an = getattr(g, "analyzer", None)
        if an and an.finished:
            rec["analysis"] = [list(r) if r else None for r in an.results]
        return rec
    rec = game_record(g)
    rv = getattr(g, "review", None)
    if rv and rv.finished:
        rec["analysis"] = [list(r) if r else None for r in rv.results]
    return rec


def add_analysis(path, analysis):
    """Store the ratings in an already saved game.  Returns the path, or None."""
    try:
        with open(path, encoding="utf-8") as f:
            rec = json.load(f)
        rec["analysis"] = analysis
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(rec, f)
        os.replace(tmp, path)
        return path
    except (OSError, ValueError) as exc:
        print("couldn't save the analysis:", exc)
        return None


class GameReview:
    """Analyses a finished game in a background thread and draws the review over the board."""
    BOX = pygame.Rect(20, 20, BOARD_PX, BOARD_PX)
    CLOSE = pygame.Rect(20 + BOARD_PX - 170, 20 + BOARD_PX - 54, 150, 40)
    TOTAL_BUDGET = 20.0                    # seconds of analysis for a whole game (roughly)

    def __init__(self, owner, variant, moves, texts, names, path=None):
        """owner: the screen showing it (analysis stops when owner.dead); path: the saved game to add ratings to."""
        self.game = owner
        self.variant = variant
        self.moves = [tuple(m) for m in moves]
        self.texts = list(texts[:len(self.moves)])
        self.white, self.black = names
        self.path = path
        self.results = [None] * len(self.moves)
        self.done, self.finished, self.sel = 0, False, None
        self.saved = None
        threading.Thread(target=self._run, daemon=True).start()

    def _run(self):
        b = Board({"military": "military", "army": "army", "fullarmy": "fullarmy"}.get(self.variant, "normal"))
        per = max(0.15, min(0.6, self.TOTAL_BUDGET / max(1, len(self.moves))))
        last_to = None
        for i, m in enumerate(self.moves):
            if getattr(self.game, "dead", False):
                return                                       # the game was closed: stop working
            try:
                r = classify_move(b, m, per, last_to)
                if r[0] != "Forced" and in_book(self.variant, self.moves, i):
                    r = ("Book",) + tuple(r[1:])
                self.results[i] = r
            except Exception as exc:                         # never let a review crash the game
                print("review error:", exc)
                self.results[i] = None
            try:
                b.make(m)
            except Exception:
                break
            last_to = m[1]
            self.done = i + 1
        self.finished = True
        if self.path and not getattr(self.game, "dead", False):
            self.saved = add_analysis(self.path, [list(r) if r else None for r in self.results])

    def counts(self, side):                                  # side 0 = White (even plies), 1 = Black
        c = {name: 0 for name, _ in REVIEW_CATS}
        for i in range(side, len(self.results), 2):
            if self.results[i]:
                c[self.results[i][0]] += 1
        return c

    def rows(self):
        return [(name, col, pygame.Rect(40, 140 + k * 29, BOARD_PX - 40, 26)) for k, (name, col) in
                enumerate(REVIEW_CATS)]

    def click(self, pos):
        if not self.BOX.collidepoint(pos):
            return False
        for name, _, r in self.rows():
            if r.collidepoint(pos):
                self.sel = None if self.sel == name else name
        return True

    def names(self):
        return self.white, self.black

    def draw(self, s):
        box = self.BOX
        pygame.draw.rect(s, (24, 22, 20), box)
        pygame.draw.rect(s, ACCENT, box, 2)
        text(s, "Game Review", 40, (box.centerx, 52), TEXT, center=True)
        n = len(self.moves)
        if not self.finished:
            w = int((box.w - 80) * self.done / max(1, n))
            pygame.draw.rect(s, (60, 57, 54), (60, 84, box.w - 80, 10), border_radius=5)
            pygame.draw.rect(s, ACCENT, (60, 84, w, 10), border_radius=5)
            text(s, "Analyzing move %d of %d..." % (min(self.done + 1, n), n), 20, (box.centerx, 100), MUTED,
                 center=True)
        else:
            text(s, "%d moves analyzed - click a row to see which moves%s" % (
                n, "  (replay it from Saved games)" if self.saved else ""), 20, (box.centerx, 92), MUTED,
                center=True)
        wn, bn = self.names()
        text(s, "White: " + wn, 24, (box.x + 330, 122), TEXT, center=True)
        text(s, "Black: " + bn, 24, (box.x + 560, 122), TEXT, center=True)
        cw, cb = self.counts(0), self.counts(1)
        for name, col, r in self.rows():
            sel = self.sel == name
            pygame.draw.rect(s, (52, 49, 46) if sel else (34, 32, 30), r, border_radius=6)
            if sel:
                pygame.draw.rect(s, col, r, 2, border_radius=6)
            draw_badge(s, name, (r.x + 20, r.centery), 10)
            text(s, name, 24, (r.x + 40, r.y + 3), TEXT)
            text(s, str(cw[name]), 26, (box.x + 330, r.centery), col if cw[name] else MUTED, center=True)
            text(s, str(cb[name]), 26, (box.x + 560, r.centery), col if cb[name] else MUTED, center=True)
        y = 140 + len(REVIEW_CATS) * 29 + 10
        if not self.sel:
            for k, line in enumerate(("Brilliant: a good sacrifice   Great: the only good move   "
                                      "Tricky: a good move that sets a trap",
                                      "Book: a known opening move   Forced: the only legal move   "
                                      "Miss: a winning chance let go")):
                text(s, line, 16, (box.centerx, y + 6 + k * 20), MUTED, center=True)
            return
        col = REVIEW_COLOR[self.sel]
        text(s, self.sel + " moves", 26, (40, y), col)
        y += 30
        for side, x in ((0, 40), (1, 40 + (box.w - 40) // 2)):
            text(s, "White" if side == 0 else "Black", 22, (x, y), MUTED)
            yy, shown = y + 24, 0
            items = [(i, r) for i, r in enumerate(self.results) if r and r[0] == self.sel and i % 2 == side]
            for i, (cat, loss, best_txt) in ((i, r[:3]) for i, r in items):
                if yy > box.bottom - 72:
                    text(s, "+%d more" % (len(items) - shown), 18, (x, yy), MUTED)
                    break
                mv = self.texts[i] if i < len(self.texts) else "?"
                line = "%d%s %s" % (i // 2 + 1, "." if side == 0 else "...", mv)
                if cat not in GOOD_CATS:
                    line += "  (best %s, -%.1f)" % (best_txt, loss / 100)
                text(s, line[:40], 19, (x, yy), TEXT)
                yy += 21
                shown += 1
            if not items:
                text(s, "none", 19, (x, yy), MUTED)


class PlanMixin:
    """Planning marks: right-click a square to highlight it, right-drag between squares to draw an arrow.
    Any left click clears them.  They are only on your screen."""
    ARROW_COL = (60, 170, 70, 175)
    MARK_COL = (230, 80, 60, 130)
    arrows = frozenset()
    marks = frozenset()
    rdrag = None

    def plan_down(self, pos):
        self.rdrag = self.pos_to_sq(pos)

    def plan_up(self, pos):
        a, b = self.rdrag, self.pos_to_sq(pos)
        self.rdrag = None
        if a is None or b is None:
            return
        if a == b:
            self.marks = self.marks ^ {a}
        else:
            self.arrows = self.arrows ^ {(a, b)}

    def plan_clear(self):
        self.arrows, self.marks, self.rdrag = frozenset(), frozenset(), None

    def draw_marks(self, s):
        if not self.marks:
            return
        tint = pygame.Surface((self.cell, self.cell), pygame.SRCALPHA)
        tint.fill(self.MARK_COL)
        for i in self.marks:
            s.blit(tint, self.sq_to_xy(i))

    def draw_arrows(self, s):
        arrows = set(self.arrows)
        if self.rdrag is not None:                       # live preview while dragging
            cur = self.pos_to_sq(mouse_pos())
            if cur is not None and cur != self.rdrag:
                arrows.add((self.rdrag, cur))
        if not arrows:
            return
        layer = pygame.Surface((WIN_W, H), pygame.SRCALPHA)
        width = max(4, int(self.cell * 0.2))
        head = max(10, int(self.cell * 0.45))
        for a, b in arrows:
            (x1, y1), (x2, y2) = self.center(a), self.center(b)
            dx, dy = x2 - x1, y2 - y1
            d = max(1.0, (dx * dx + dy * dy) ** 0.5)
            ux, uy = dx / d, dy / d
            bx, by = x2 - ux * head, y2 - uy * head          # where the arrow head starts
            sx, sy = x1 + ux * self.cell * 0.25, y1 + uy * self.cell * 0.25
            px, py = -uy, ux
            hw, hh = width / 2, head * 0.55
            pygame.draw.polygon(layer, self.ARROW_COL, [
                (sx + px * hw, sy + py * hw), (bx + px * hw, by + py * hw), (bx + px * hh, by + py * hh),
                (x2, y2), (bx - px * hh, by - py * hh), (bx - px * hw, by - py * hw), (sx - px * hw, sy - py * hw)])
        s.blit(layer, (0, 0))


class Game2P(AnimMixin, ChoiceMixin, PlanMixin):
    coach = False                          # bot games with the menu's Coach option: rate each move, allow Undo
    UNDO_BTN = pygame.Rect(760, 600, 205, 40)

    def __init__(self, glyphs, variant, elo, side):
        self.g = glyphs
        self.variant, self.elo = variant, elo
        self.army = variant in ("army", "fullarmy")
        self.board_kind = {"military": "military", "army": "army", "fullarmy": "fullarmy"}.get(variant, "normal")
        self.board = Board(self.board_kind)
        self.human = side
        self.coach_notes = {}              # ply -> (rating, pawns lost, better move text, better move) when coached
        self.gen = 0                       # bumped by Undo: bot moves / coach notes for the old position are dropped
        self.flip = side == -1
        self.sel, self.sel_moves = None, []
        self.last = None
        self.legal = self.board.legal()
        self.result = None
        self.log = []
        self.thinking, self.bot_done, self.bot_move, self.bot_start = False, False, None, 0
        self.blitz = variant == "blitz"
        self.clock = {1: 180.0, -1: 180.0}
        self.inc = 2
        self.tick = time.time()
        self.cell = min(BOARD_PX // self.board.cols, BOARD_PX // self.board.rows)
        self.ox = 20 + (BOARD_PX - self.cell * self.board.cols) // 2
        self.oy = 20 + (BOARD_PX - self.cell * self.board.rows) // 2
        self.dead = False
        self.moves = []                    # every move played, for the game review
        self.review, self.show_review = None, False
        self.title = {"normal": "Normal Chess", "blitz": "Blitz 3+2", "military": "Army Chess",
                      "army": "Military Chess", "fullarmy": "Full Military"}[variant]

    # geometry
    def sq_to_xy(self, i):
        r, c = divmod(i, self.board.cols)
        if self.flip:
            return self.ox + (self.board.cols - 1 - c) * self.cell, self.oy + r * self.cell
        return self.ox + c * self.cell, self.oy + (self.board.rows - 1 - r) * self.cell

    def center(self, i):
        x, y = self.sq_to_xy(i)
        return x + self.cell // 2, y + self.cell // 2

    def pos_to_sq(self, pos):
        x, y = pos[0] - self.ox, pos[1] - self.oy
        if not (0 <= x < self.cell * self.board.cols and 0 <= y < self.cell * self.board.rows):
            return None
        c, rr = x // self.cell, y // self.cell
        if self.flip:
            return rr * self.board.cols + (self.board.cols - 1 - c)
        return (self.board.rows - 1 - rr) * self.board.cols + c

    def name(self, i):
        r, c = divmod(i, self.board.cols)
        return "%s%d" % (chr(97 + c), r + 1)

    def kname(self, kind):
        return ARMY_UNITS[kind][0] if self.army else PIECE_NAME[kind].capitalize()

    def piece_img(self, p):
        white = p > 0
        fill, edge = piece_colors(white)
        return self.g.get(abs(p), fill, edge, self.cell,
                          ARMY_UNITS[abs(p)][1] if self.army else None)

    # notation
    def move_text(self, m):
        f, t, fl = m
        b = self.board
        if fl == 2:
            return "O-O"
        if fl == 3:
            return "O-O-O"
        L = LETTER[abs(b.sq[f])]
        if fl == 5:
            return L + self.name(f) + "*" + self.name(t)
        if fl >= 100:
            return L + self.name(f) + "-" + self.name(fl - 100) + "-" + self.name(t)
        cap = b.sq[t] != 0 or fl == 1
        s = L + self.name(f) + ("x" if cap else "-") + self.name(t)
        if self.army and abs(b.sq[f]) == QUEEN and b.sq[t]:
            s += "*"
        if fl in PROMO_KIND:
            s += "=" + LETTER[PROMO_KIND[fl]]
        return s

    # choices
    def build_options(self, cands):
        moves = []
        for m in cands:
            if m[2] == 4:
                moves += [(m[0], m[1], fl) for fl in (4, 6, 7, 8)]
            else:
                moves.append(m)
        plain = {m[1] for m in moves if m[2] == 0}
        seen, out = set(), []
        for m in moves:
            if m[2] >= 100 and self.board.sq[m[2] - 100] == 0:
                if m[1] in plain or m[1] in seen:
                    continue
                seen.add(m[1])
            out.append((self.option_label(m, moves), m))
        return out

    def option_label(self, m, group):
        f, t, fl = m
        if fl in PROMO_KIND:
            return "Promote to " + self.kname(PROMO_KIND[fl])
        if fl == 5:
            return "Fire (stay in place)"
        if fl >= 100:
            return ("Jump out and back, hitting " if t == f else "Double jump via ") + self.name(fl - 100)
        if any(g[2] == 5 for g in group):
            return "Move and capture"
        if any(g[2] >= 100 for g in group):
            return "Single jump"
        return "Move"

    def cancel(self):
        self.sel, self.sel_moves, self.choice = None, [], None

    # play
    def play(self, m):
        b = self.board
        mover = b.turn
        if self.coach and mover == self.human:
            self.coach_rate(m)
        self.moves.append(m)
        f, t, fl = m
        p = b.sq[f]
        items, ghosts, shots, blasts, span = [], [], [], [], 1.0
        if fl != 5:
            via = self.center(fl - 100) if fl >= 100 else None
            items.append((self.piece_img(p), self.center(f), self.center(t), t, via))
        if fl == 2:
            items.append((self.piece_img(b.sq[f + 3]), self.center(f + 3), self.center(f + 1), f + 1))
        elif fl == 3:
            items.append((self.piece_img(b.sq[f - 4]), self.center(f - 4), self.center(f - 1), f - 1))
        txt = self.move_text(m)
        u = b.make(m)
        cap, extra = u[2], u[6] or []
        b.history.append(b.key())
        if fl == 5:
            shots.append((self.center(f), self.center(t)))
            ghosts.append((self.piece_img(cap), self.center(t), 0.7))
        elif fl == 1:
            ghosts.append((self.piece_img(cap), self.center(t - mover * b.cols)))
        elif cap:
            ghosts.append((self.piece_img(cap), self.center(t)))
        is_heli = fl >= 100
        if self.army and abs(p) == QUEEN and cap and fl != 5:
            blasts.append(self.center(t))
            span = 0.7
        for s2, v in extra:
            until = 0.5 if is_heli else 0.7
            if fl == 9:                                   # crushed as the tank passes over it
                span_t = max(abs(t // b.cols - f // b.cols), abs(t % b.cols - f % b.cols), 1)
                until = 0.9 * max(abs(s2 // b.cols - f // b.cols), abs(s2 % b.cols - f % b.cols)) / span_t
            ghosts.append((self.piece_img(v), self.center(s2), until))
        self.start_anim(items, ghosts, shots, blasts, span)
        if self.blitz:
            self.clock[mover] += self.inc
        self.last = (f, t)
        self.legal = b.legal()
        self.cancel()
        if b.in_check() and self.legal:
            txt += "+"
        elif not self.legal and b.in_check():
            txt += "#"
        self.log.append(txt)
        self.check_end()

    def check_end(self):
        b = self.board
        if not self.legal:
            if b.in_check():
                self.result = "Checkmate - %s wins!" % ("White" if b.turn == -1 else "Black")
            else:
                self.result = "Stalemate - draw"
        elif b.halfmove >= 100:
            self.result = "Draw - 50 move rule"
        elif b.history.count(b.key()) >= 3:
            self.result = "Draw - threefold repetition"
        elif not b.military and b.insufficient():
            self.result = "Draw - insufficient material"

    # coach
    def coach_rate(self, m):
        """Rate the move the player is about to make, in the background (shown as soon as it's ready)."""
        ply, before, gen = len(self.moves), self.board.copy(), self.gen
        last_to = self.last[1] if self.last else None
        if in_book(self.variant, self.moves + [m], ply):
            self.coach_notes[ply] = ("Book", 0, "", None)
            return
        self.coach_notes[ply] = None                       # analysing

        def work():
            try:
                cat, loss, best_txt, best_m, _ = classify_move(before, m, 0.5, last_to)
                note = (cat, loss, best_txt, best_m)
            except Exception as exc:
                print("coach error:", exc)
                note = ("", 0, "", None)
            if gen == self.gen and not self.dead:
                self.coach_notes[ply] = note
        threading.Thread(target=work, daemon=True).start()

    def coach_last(self):
        """(ply, note) of the player's latest move, or None."""
        plies = [k for k in self.coach_notes if k < len(self.moves)]
        if not plies:
            return None
        k = max(plies)
        return k, self.coach_notes[k]

    def undo(self):
        """Take back the player's last move (and the bot's reply)."""
        first_human = 0 if self.human == 1 else 1
        k = len(self.moves) - 1
        while k >= 0 and k % 2 != first_human:
            k -= 1
        if k < 0:
            return
        self.gen += 1                                     # a bot move or coach note still being worked out is dropped
        keep = self.moves[:k]
        b = Board(self.board_kind)
        for m in keep:
            b.make(m)
            b.history.append(b.key())
        self.board, self.moves, self.log = b, keep, self.log[:k]
        self.last = tuple(keep[-1][:2]) if keep else None
        self.legal = b.legal()
        self.result, self.review, self.show_review = None, None, False
        self.thinking, self.bot_done, self.bot_move = False, False, None
        self.anim = None
        self.saved_path = None
        self.coach_notes = {p: n for p, n in self.coach_notes.items() if p < k}
        self.cancel()
        self.tick = time.time()

    def draw_coach(self, s):
        """The latest rating as a badge on the square the piece went to."""
        last = self.coach_last()
        if not last or not last[1] or not last[1][0]:
            return
        ply, (cat, loss, best_txt, best_m) = last
        x, y = self.sq_to_xy(self.moves[ply][1])
        draw_badge(s, cat, (x + self.cell - self.cell // 6, y + self.cell // 6), max(9, self.cell // 6))

    def coach_arrow(self):
        """The better move as an arrow, while the player's rated move is still the latest one of theirs."""
        last = self.coach_last()
        if last and last[1] and last[1][0] not in GOOD_CATS and last[1][3]:
            return tuple(last[1][3][:2])
        return None

    def resign(self):
        if not self.result:
            self.result = "You resigned"

    def click(self, pos):
        if self.result or self.board.turn != self.human or self.thinking or self.animating():
            return
        if self.choice:
            self.choice_click(pos)
            return
        i = self.pos_to_sq(pos)
        if i is None:
            return
        if self.sel is not None:
            cands = [m for m in self.sel_moves if m[1] == i]
            if cands:
                opts = self.build_options(cands)
                if len(opts) == 1 and opts[0][1][0] != opts[0][1][1]:   # out-and-back always asks first
                    self.play(opts[0][1])
                else:
                    self.open_choice(opts)
                return
        if self.board.sq[i] * self.human > 0:
            self.sel = i
            self.sel_moves = [m for m in self.legal if m[0] == i]
        else:
            self.cancel()

    def time_limit(self):
        tl = level(LEVELS, self.elo)[3]
        if self.blitz:
            c = self.clock[-self.human]
            tl = min(tl, max(0.15, c / 30 + self.inc * 0.5))
        return tl

    def update(self):
        now = time.time()
        dt, self.tick = now - self.tick, now
        busy = self.animating()
        if self.result:
            return
        turn = self.board.turn
        if self.blitz and not busy:                         # clocks pause while a piece is sliding
            self.clock[turn] -= dt
            if self.clock[turn] <= 0:
                self.clock[turn] = 0
                loser = "White" if turn == 1 else "Black"
                self.result = "%s ran out of time - %s wins!" % (loser, "Black" if turn == 1 else "White")
                return
        if busy:
            return
        if turn != self.human and not self.thinking:
            self.thinking, self.bot_done, self.bot_move, self.bot_start = True, False, None, now
            b, elo, tl, gen = self.board.copy(), self.elo, self.time_limit(), self.gen

            def work():
                try:
                    mv = choose_move(b, elo, tl)
                except Exception as exc:  # never let the bot thread die silently
                    print("bot error:", exc)
                    mv = None
                if gen == self.gen:                       # not undone meanwhile
                    self.bot_move, self.bot_done = mv, True
            threading.Thread(target=work, daemon=True).start()
        elif self.thinking and self.bot_done and now - self.bot_start > 0.3:
            self.thinking = False
            mv = self.bot_move
            if mv not in self.legal:
                mv = random.choice(self.legal)
            self.play(mv)

    # draw
    def draw(self, s):
        b = self.board
        cell = self.cell
        self.animating()
        hidden = self.hidden_squares()
        king_sq = b.kings[b.turn] if (b.in_check() and not self.result) else -1
        for i in range(len(b.sq)):
            x, y = self.sq_to_xy(i)
            r, c = divmod(i, b.cols)
            pygame.draw.rect(s, LIGHT if (r + c) % 2 else DARK, (x, y, cell, cell))
            if self.last and i in self.last:
                pygame.draw.rect(s, (205, 210, 100), (x, y, cell, cell), 0)
                pygame.draw.rect(s, LIGHT if (r + c) % 2 else DARK, (x + 3, y + 3, cell - 6, cell - 6))
            if i == king_sq:
                pygame.draw.rect(s, (220, 60, 50), (x, y, cell, cell), 4)
            if i == self.sel:
                pygame.draw.rect(s, (250, 230, 90), (x, y, cell, cell), 4)
        self.draw_marks(s)
        for i, p in enumerate(b.sq):
            if p and i not in hidden:
                img = self.piece_img(p)
                s.blit(img, img.get_rect(center=self.center(i)))
        draw_cooldowns(s, b.cd, self.center, cell, hidden)
        qsq = {self.sel} if (self.army and self.sel is not None and abs(b.sq[self.sel]) == QUEEN) else frozenset()
        draw_markers(s, self.sel_moves, self.center, cell, lambda t: b.sq[t] != 0, qsq, 100)
        better = self.coach_arrow() if self.coach else None
        if better:
            mine = self.arrows
            self.arrows = mine | {better}
            self.draw_arrows(s)
            self.arrows = mine
        else:
            self.draw_arrows(s)
        if self.coach and not self.anim:
            self.draw_coach(s)
        for c in range(b.cols):
            col = c if not self.flip else b.cols - 1 - c
            text(s, chr(97 + col), 18, (self.ox + c * cell + cell - 12, self.oy + b.rows * cell - 16), (60, 50, 40))
        for r in range(b.rows):
            row = (b.rows - 1 - r) if not self.flip else r
            text(s, str(row + 1), 18, (self.ox + 3, self.oy + r * cell + 3), (60, 50, 40))
        self.draw_anim(s)
        self.draw_panel(s)
        self.draw_choice(s)
        if self.result and not self.anim:
            if self.show_review and self.review:
                self.review.draw(s)
            else:
                overlay(s, self.result, self.HINT)
            for label, rect in self.review_buttons():
                button(s, rect, label)

    REVIEW_BTN = pygame.Rect(20 + BOARD_PX // 2 - 170, 20 + BOARD_PX // 2 + 66, 160, 42)
    SAVE_BTN = pygame.Rect(20 + BOARD_PX // 2 + 10, 20 + BOARD_PX // 2 + 66, 160, 42)
    SAVE_IN_REVIEW = pygame.Rect(40, 20 + BOARD_PX - 54, 150, 40)

    def review_buttons(self):
        """Buttons over the board once the game is over: Review / Close review, and Save (or Rename)."""
        if not (self.result and not self.anim and self.moves):
            return []
        save = "Rename" if getattr(self, "saved_path", None) else "Save"
        if self.show_review:
            return [("Close review", GameReview.CLOSE), (save, self.SAVE_IN_REVIEW)]
        return [("Review", self.REVIEW_BTN), (save, self.SAVE_BTN)]

    def start_review(self):
        """Analyse the finished game in the background (when Review is pressed)."""
        if self.review is None and self.result and self.moves:
            self.review = GameReview(self, self.variant, self.moves, self.log, game_names(self),
                                     getattr(self, "saved_path", None))

    # panel text (overridden by the LAN game)
    HINT = "Restart for a rematch, or go back to the menu"
    opp_label = "Bot"
    me_label = "You"

    def side_text(self):
        return "You play " + ("White" if self.human == 1 else "Black")

    def subtitle(self):
        return "Bot - Elo %d%s" % (self.elo, "  -  Coach on" if self.coach else "")

    def status_text(self):
        if self.result:
            return "Game over"
        if self.board.turn != self.human:
            return "Bot thinking..."
        return "Check! Your move" if self.board.in_check() else "Your move"

    def draw_panel(self, s):
        px = 760
        pygame.draw.rect(s, PANEL, (px - 10, 0, WIN_W - px + 10, H))
        text(s, self.title, 34 if len(self.title) < 18 else 28 if len(self.title) < 22 else 24, (px, 22))
        text(s, self.subtitle(), 26, (px, 62), MUTED)
        opp, me = -self.human, self.human
        if self.blitz:
            text(s, self.opp_label + " " + fmt_clock(self.clock[opp]), 34, (px, 100), TEXT if self.board.turn == opp else MUTED)
            text(s, self.me_label + " " + fmt_clock(self.clock[me]), 34, (px, 135), TEXT if self.board.turn == me else MUTED)
        text(s, self.status_text(), 28, (px, 185), ACCENT)
        text(s, self.side_text(), 22, (px, 215), MUTED)
        y = 245
        if self.coach:
            y = self.draw_coach_line(s, px, y)
        if self.army:
            y = draw_legend(s, px, y)
        self.draw_log(s, px, y)
        for label, rect in self.buttons():
            button(s, rect, label)

    def draw_coach_line(self, s, px, y):
        last = self.coach_last()
        if not last:
            text(s, "Coach: make a move and I'll rate it", 22, (px, y + 4), MUTED)
            return y + 40
        ply, note = last
        if note is None:
            text(s, "Coach: thinking about %s..." % self.log[ply], 22, (px, y + 4), MUTED)
            return y + 40
        cat, loss, best_txt, best_m = note
        if not cat:
            return y
        col = dict(REVIEW_CATS).get(cat, TEXT)
        draw_badge(s, cat, (px + 12, y + 16), 12)
        line = "%s  %s" % (self.log[ply], cat)
        if cat not in GOOD_CATS and best_txt:
            line += "  (-%.1f)  best was %s" % (loss / 100.0, best_txt)
        text(s, line, 24 if len(line) < 34 else 20, (px + 32, y + 4), col)
        return y + 40

    def draw_log(self, s, px, y):
        self.draw_moves(s, px, y, 590 if self.coach else 640)

    def draw_moves(self, s, px, y, bottom):
        rows = [self.log[i:i + 2] for i in range(0, len(self.log), 2)]
        n_show = max(1, (bottom - y) // 24)
        for n, pair in enumerate(rows[-n_show:], max(1, len(rows) - n_show + 1)):
            text(s, "%d." % n, 24, (px, y), MUTED)
            text(s, pair[0], 24, (px + 50, y))
            if len(pair) > 1:
                text(s, pair[1], 24, (px + 200, y))
            y += 24

    def buttons(self):
        return [("Menu", pygame.Rect(760, 650, 205, 40)), ("Restart", pygame.Rect(975, 650, 205, 40)),
                ("Flip board", pygame.Rect(760, 700, 205, 40)), ("Resign", pygame.Rect(975, 700, 205, 40))] + \
            ([("Undo", self.UNDO_BTN)] if self.coach else []) + self.review_buttons()

    def press(self, label):
        if label == "Undo":
            self.undo()
        elif label == "Review":
            self.start_review()
            self.show_review = True
        elif label == "Close review":
            self.show_review = False
        elif label == "Flip board":
            self.flip = not self.flip
        elif label == "Resign":
            self.resign()
        return label


class Game4P(AnimMixin, ChoiceMixin, PlanMixin):
    rot = 0
    HINT = "Restart for a rematch, or go back to the menu"          # quarter turns the view is rotated so the local player's pieces sit at the bottom

    def __init__(self, glyphs, elo, layout="standard", army=False, teams=False, human=0):
        self.g = glyphs
        self.elo = elo
        self.army = army
        self.teams = teams
        self.b = Board4(layout, army, teams)
        self.N = self.b.N
        self.cell = BOARD_PX // self.N
        self.ox = 20 + (BOARD_PX - self.cell * self.N) // 2
        self.oy = 20 + (BOARD_PX - self.cell * self.N) // 2
        self.human = self.rot = human       # the board is turned so your pieces are at the bottom
        self.sel, self.sel_moves = None, []
        self.last = None
        self.result = None
        self.log = []
        self.events = []                    # every move / resignation, for saving and replays
        self.legal = self.b.legal(0)
        self.pause_until = 0.0
        self.fade = {}
        self.banner = None
        self.fast = False
        self.dead = False
        self.title = "4 Player" + ((" Full Military" if army else " Army") if layout == "military" else
                                   (" Military" if army else "")) \
            + (" 2v2" if teams else "")

    def name(self, i):
        r, c = divmod(i, self.N)
        return "%s%d" % (chr(97 + c), r + 1)

    def kname(self, kind):
        return ARMY_UNITS[kind][0] if self.army else PIECE_NAME[kind].capitalize()

    def sq_to_xy(self, i):
        r, c = divmod(i, self.N)
        for _ in range(self.rot):                    # undo the board's per-seat clockwise rotation
            r, c = c, self.N - 1 - r
        return self.ox + c * self.cell, self.oy + (self.N - 1 - r) * self.cell

    def center(self, i):
        x, y = self.sq_to_xy(i)
        return x + self.cell // 2, y + self.cell // 2

    def pos_to_sq(self, pos):
        x, y = pos[0] - self.ox, pos[1] - self.oy
        if not (0 <= x < self.N * self.cell and 0 <= y < self.N * self.cell):
            return None
        r, c = self.N - 1 - y // self.cell, x // self.cell
        for _ in range(self.rot):
            r, c = self.N - 1 - c, r
        i = r * self.N + c
        return i if self.b.ok[i] else None

    def piece_color(self, p):
        if self.b.alive[p]:
            return PLAYER_COLORS[p]
        t0 = self.fade.get(p)
        if t0 is None:
            return DEAD_COLOR
        k = min(8, int((time.time() - t0) / 0.8 * 8)) / 8.0
        a, d = PLAYER_COLORS[p], DEAD_COLOR
        return tuple(int(a[j] + (d[j] - a[j]) * k) for j in range(3))

    def piece_img(self, pc):
        return self.g.get(pc[1], self.piece_color(pc[0]), (25, 25, 25), self.cell,
                          ARMY_UNITS[pc[1]][1] if self.army else None)

    # choices
    def build_options(self, cands):
        moves = []
        for m in cands:
            if m[2] == 1:
                moves += [(m[0], m[1], fl) for fl in (1, 4, 6, 7)]
            else:
                moves.append(m)
        plain = {m[1] for m in moves if m[2] == 0}
        seen, out = set(), []
        for m in moves:
            if m[2] >= 1000 and self.b.sq[m[2] - 1000] is None:
                if m[1] in plain or m[1] in seen:
                    continue
                seen.add(m[1])
            out.append((self.option_label(m, moves), m))
        return out

    def option_label(self, m, group):
        f, t, fl = m
        if fl in PROMO4:
            return "Promote to " + self.kname(PROMO4[fl])
        if fl == 5:
            return "Fire (stay in place)"
        if fl >= 1000:
            return ("Jump out and back, hitting " if t == f else "Double jump via ") + self.name(fl - 1000)
        if any(g[2] == 5 for g in group):
            return "Move and capture"
        if any(g[2] >= 1000 for g in group):
            return "Single jump"
        return "Move"

    def cancel(self):
        self.sel, self.sel_moves, self.choice = None, [], None

    def play(self, m):
        b = self.b
        p = b.turn
        self.events.append(["m", p, list(m)])
        f, t, fl = m
        pc = b.sq[f]
        items, ghosts, shots, blasts, span = [], [], [], [], 1.0
        if fl != 5:
            via = self.center(fl - 1000) if fl >= 1000 else None
            items.append((self.piece_img(pc), self.center(f), self.center(t), t, via))
        if fl == 2 or fl == 3:
            s = b.step[p]
            rf, rt = (f + 3 * s, f + s) if fl == 2 else (f - 4 * s, f - s)
            items.append((self.piece_img(b.sq[rf]), self.center(rf), self.center(rt), rt))
        cap0 = b.sq[t]
        if fl == 2:
            txt = "O-O"
        elif fl == 3:
            txt = "O-O-O"
        elif fl == 5:
            txt = "%s*%s" % (self.name(f), self.name(t))
        elif fl >= 1000:
            txt = "%s-%s-%s" % (self.name(f), self.name(fl - 1000), self.name(t))
        else:
            txt = "%s%s%s" % (self.name(f), "x" if cap0 else "-", self.name(t))
        self.log.append("%s: %s" % (PLAYER_NAMES[p][0], txt))
        u = b.make(m, p)
        cap, extra = u[3], u[6] or []
        got = [cap] + [x for _, x in extra]
        if any(x is not None and b.alive[x[0]] for x in got):
            b.since_cap = 0
        else:
            b.since_cap += 1
        b.score[p] += sum(POINTS[x[1]] for x in got if x is not None and b.alive[x[0]])
        if fl == 5:
            shots.append((self.center(f), self.center(t)))
            ghosts.append((self.piece_img(cap), self.center(t), 0.7))
        elif cap:
            ghosts.append((self.piece_img(cap), self.center(t)))
        if self.army and pc[1] == QUEEN and cap and fl != 5:
            blasts.append(self.center(t))
            span = 0.7
        for s2, v in extra:
            until = 0.5 if fl >= 1000 else 0.7
            if fl == 9:
                span_t = max(abs(t // self.N - f // self.N), abs(t % self.N - f % self.N), 1)
                until = 0.9 * max(abs(s2 // self.N - f // self.N), abs(s2 % self.N - f % self.N)) / span_t
            ghosts.append((self.piece_img(v), self.center(s2), until))
        self.start_anim(items, ghosts, shots, blasts, span)
        self.last = (f, t)
        self.cancel()
        self.pause_until = time.time() + (0.03 if self.fast else 0.15)
        self.advance(p)

    def advance(self, mover):
        b = self.b
        cur = mover
        while True:
            if b.over() or b.since_cap >= NOCAP_LIMIT:
                self.finish()
                return
            cur = (cur + 1) % 4
            if not b.alive[cur]:
                continue
            moves = b.legal(cur)
            if moves:
                b.turn, self.legal = cur, moves
                return
            b.alive[cur] = False
            if b.in_check(cur):
                b.score[mover] += 20
                note = "%s checkmated %s! (+20)" % (PLAYER_NAMES[mover], PLAYER_NAMES[cur])
            else:
                b.score[cur] += 20
                note = "%s is stalemated (+20)" % PLAYER_NAMES[cur]
            now = time.time()
            self.fade[cur] = now
            self.log.append(note)
            self.banner = (note, now + (0.6 if self.fast else 2.2))
            self.pause_until = max(self.pause_until, now + (0.2 if self.fast else 1.3))

    def team_score(self, t):
        return self.b.score[t] + self.b.score[t + 2]

    def finish(self):
        b = self.b
        if self.teams:
            a, c = self.team_score(0), self.team_score(1)
            out0 = not (b.alive[0] or b.alive[2])
            out1 = not (b.alive[1] or b.alive[3])
            if out1 and not out0:
                a_wins = True
            elif out0 and not out1:
                a_wins = False
            else:
                a_wins = None if a == c else a > c
            mine = self.human % 2
            self.result_neutral = "Draw - teams tied on %d" % a if a_wins is None else \
                ("Red & Yellow win! (%d - %d)" % (a, c) if a_wins else "Blue & Green win! (%d - %d)" % (c, a))
            if a_wins is None:
                self.result = "Draw - teams tied on %d" % a
            elif a_wins == (mine == 0):
                self.result = "Your team wins! (%d - %d)" % ((a, c) if mine == 0 else (c, a))
            else:
                self.result = "%s win! (%d - %d)" % (("Red & Yellow", a, c) if a_wins else ("Blue & Green", c, a))
            self.legal = []
            return
        top = max(b.score)
        winners = [PLAYER_NAMES[i] for i in range(4) if b.score[i] == top]
        self.result = ("%s wins with %d points!" % (winners[0], top)) if len(winners) == 1 \
            else "Draw - %s tied on %d" % (" & ".join(winners), top)
        self.result_neutral = self.result
        self.legal = []

    def resign(self):
        self.resign_seat(self.human)

    def resign_seat(self, p):
        if self.result or not self.b.alive[p]:
            return
        self.events.append(["r", p])
        mover = self.b.turn
        self.b.alive[p] = False
        self.fade[p] = time.time()
        self.log.append("%s resigned" % PLAYER_NAMES[p])
        if mover == p:
            self.advance(p)

    def input_locked(self):
        return False

    def click(self, pos):
        b = self.b
        h = self.human
        if self.result or b.turn != h or not b.alive[h] or self.animating() or self.input_locked():
            return
        if self.choice:
            self.choice_click(pos)
            return
        i = self.pos_to_sq(pos)
        if i is None:
            return
        if self.sel is not None:
            cands = [m for m in self.sel_moves if m[1] == i]
            if cands:
                opts = self.build_options(cands)
                if len(opts) == 1 and opts[0][1][0] != opts[0][1][1]:   # out-and-back always asks first
                    self.play(opts[0][1])
                else:
                    self.open_choice(opts)
                return
        x = b.sq[i]
        if x is not None and x[0] == h:
            self.sel = i
            self.sel_moves = [m for m in self.legal if m[0] == i]
        else:
            self.cancel()

    def update(self):
        now = time.time()
        self.animating()
        if self.result:
            return
        if (self.b.turn == self.human and self.b.alive[self.human]) or self.anim or now < self.pause_until:
            return
        self.play(bot4_move(self.b, self.b.turn, self.elo, self.legal))

    def draw(self, s):
        b, cell, N = self.b, self.cell, self.N
        self.animating()
        hidden = self.hidden_squares()
        for r in range(N):
            for c in range(N):
                i = r * N + c
                if not b.ok[i]:
                    continue
                x, y = self.sq_to_xy(i)
                pygame.draw.rect(s, LIGHT if (r + c) % 2 else DARK, (x, y, cell, cell))
                if self.last and i in self.last:
                    pygame.draw.rect(s, (205, 210, 100), (x, y, cell, cell), 3)
                if i == self.sel:
                    pygame.draw.rect(s, (250, 230, 90), (x, y, cell, cell), 3)
        for p in range(4):
            if b.alive[p] and b.in_check(p):
                x, y = self.sq_to_xy(b.kings[p])
                pygame.draw.rect(s, (230, 40, 40), (x, y, cell, cell), 4)
        self.draw_marks(s)
        for i, pc in enumerate(b.sq):
            if pc and i not in hidden:
                img = self.piece_img(pc)
                s.blit(img, img.get_rect(center=self.center(i)))
        draw_cooldowns(s, b.cd, self.center, cell, hidden)
        qsq = {self.sel} if (self.army and self.sel is not None and b.sq[self.sel][1] == QUEEN) else frozenset()
        draw_markers(s, self.sel_moves, self.center, cell, lambda t: b.sq[t] is not None, qsq, 1000)
        self.draw_arrows(s)
        self.draw_anim(s)
        if self.banner and time.time() < self.banner[1]:
            box = pygame.Surface((520, 44), pygame.SRCALPHA)
            pygame.draw.rect(box, (20, 20, 20, 220), box.get_rect(), border_radius=10)
            s.blit(box, (20 + (BOARD_PX - 520) // 2, 20 + BOARD_PX // 2 - 22))
            text(s, self.banner[0], 30, (20 + BOARD_PX // 2, 20 + BOARD_PX // 2), TEXT, center=True)
        self.draw_panel(s)
        self.draw_choice(s)
        if self.result and not self.anim:
            overlay(s, self.result, self.HINT)
            for label, rect in self.review_buttons():
                button(s, rect, label)

    SAVE_BTN = pygame.Rect(20 + BOARD_PX // 2 - 80, 20 + BOARD_PX // 2 + 66, 160, 42)

    def review_buttons(self):
        if not self.result or self.anim or getattr(self, "is_replay", False) or not self.events:
            return []
        return [("Rename" if getattr(self, "saved_path", None) else "Save", self.SAVE_BTN)]

    def draw_panel(self, s):
        px = 760
        pygame.draw.rect(s, PANEL, (px - 10, 0, WIN_W - px + 10, H))
        text(s, self.title, 34 if len(self.title) < 16 else 28 if len(self.title) < 20 else 24, (px, 24))
        text(s, self.subtitle(), 20, (px, 58), MUTED)
        y = 92
        for p in range(4):
            col_dot = PLAYER_COLORS[p] if self.b.alive[p] else DEAD_COLOR
            pygame.draw.circle(s, col_dot, (px + 8, y + 10), 8)
            col = TEXT if self.b.turn == p and not self.result else MUTED
            text(s, self.seat_label(p), 28 if len(self.seat_label(p)) < 15 else 22, (px + 26, y), col)
            text(s, "%d" % self.b.score[p], 28, (WIN_W - 30, y), col, right=True)
            y += 30
        h = self.human
        status = "Game over" if self.result else ("Your move" if self.b.turn == h and self.b.alive[h]
                                                  else "%s to move" % PLAYER_NAMES[self.b.turn])
        text(s, status, 28, (px, y + 6), ACCENT)
        y += 40
        if self.teams:
            text(s, "Team score  %d - %d" % (self.team_score(0), self.team_score(1)), 22, (px, y - 4), TEXT)
            y += 22
        if self.army:
            y = draw_legend(s, px, y)
        self.draw_log(s, px, y)
        for label, rect in self.buttons():
            button(s, rect, label)

    def draw_log(self, s, px, y):
        self.draw_moves(s, px, y, 640)

    def draw_moves(self, s, px, y, bottom):
        n_show = max(1, (bottom - y) // 21)
        for line in self.log[-n_show:]:
            text(s, line, 21, (px, y), TEXT if "checkmated" in line else MUTED)
            y += 21

    def subtitle(self):
        return ("Teams 2v2" if self.teams else "Free-for-all") + " - Bots Elo ~%d" % self.elo

    def player_name(self, p):
        return "You" if p == self.human else PLAYER_NAMES[p]

    def seat_label(self, p):
        ally = self.teams and p == (self.human + 2) % 4
        return self.player_name(p) + (" (ally)" if ally else "") + ("" if self.b.alive[p] else " (out)")

    def buttons(self):
        return [("Menu", pygame.Rect(760, 650, 205, 40)), ("Restart", pygame.Rect(975, 650, 205, 40)),
                ("Resign", pygame.Rect(760, 700, 205, 40)),
                ("Speed: 4x" if self.fast else "Speed: 1x", pygame.Rect(975, 700, 205, 40))]

    def press(self, label):
        if label == "Resign":
            self.resign()
        elif label.startswith("Speed"):
            self.fast = not self.fast
        return label


def overlay(s, msg, hint="Restart for a rematch, or go back to the menu"):
    box = pygame.Surface((560, 110), pygame.SRCALPHA)
    pygame.draw.rect(box, (20, 20, 20, 225), box.get_rect(), border_radius=14)
    s.blit(box, (20 + (BOARD_PX - 560) // 2, 20 + BOARD_PX // 2 - 55))
    text(s, msg, 38, (20 + BOARD_PX // 2, 20 + BOARD_PX // 2 - 15), TEXT, center=True)
    text(s, hint, 22, (20 + BOARD_PX // 2, 20 + BOARD_PX // 2 + 25),
         MUTED, center=True)


# ----------------------------------------------------------------------------
# LAN play: challenge another player on the same network by IP address
# ----------------------------------------------------------------------------
# Protocol: one JSON object per line over TCP.  The challenger connects and sends
#   {"type": "challenge", "proto": 1, "name": ..., "variant": ..., "host_side": 1 | -1}
# the host answers {"type": "accept", "name": ...} or {"type": "decline", "reason": ...}.
# In game: {"type": "move", "m": [from, to, flag], "clock": secs}, "resign", "timeout", "rematch".
NET_PORT = 5555
NET_PROTO = 5
PING_EVERY, PEER_TIMEOUT = 4.0, 20.0     # keep-alive: a silent connection is dropped instead of hanging
LAN_VARIANTS = {"normal", "blitz", "military", "army", "fullarmy"}
LAN4_VARIANTS = {"4p", "4pmil", "4parmy", "4pfull"}


def move_ok(m, legal, promos, queen_flag):
    """Legal move lists only hold the queen promotion; the other promotion choices share its from/to squares."""
    if m in legal:
        return True
    f, t, fl = m
    return fl in promos and (f, t, queen_flag) in legal


def all_local_ips():
    ips = []
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            ip = info[4][0]
            if not ip.startswith("127.") and ip not in ips:
                ips.append(ip)
    except OSError:
        pass
    return ips


def connect_error(exc):
    """A short, useful explanation of why a challenge could not be delivered."""
    if isinstance(exc, ConnectionRefusedError):
        return "Not running", "the game isn't open there, or it couldn't open port %d" % NET_PORT
    if isinstance(exc, (socket.timeout, TimeoutError)):
        return "No answer", ("wrong address, or they're on another network without 'Other networks' on, "
                             "or a firewall is blocking port %d" % NET_PORT)
    if isinstance(exc, socket.gaierror):
        return "Bad address", "that address doesn't exist"
    return "Unreachable", str(getattr(exc, "strerror", None) or exc)


def local_ip():
    """Best guess at this machine's LAN address (no packets are actually sent)."""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as u:
            u.connect(("10.255.255.255", 1))
            return u.getsockname()[0]
    except OSError:
        try:
            return socket.gethostbyname(socket.gethostname())
        except OSError:
            return "127.0.0.1"


def parse_address(s):
    """'192.168.1.20' or '192.168.1.20:6000' -> (host, port)."""
    s = s.strip()
    if s.count(":") == 1:
        host, port = s.split(":")
        return host.strip(), int(port)
    return s, NET_PORT


# ----------------------------------------------------------------------------
# Other networks: accept players from outside the local network, open the port on the router (UPnP)
# ----------------------------------------------------------------------------
SETTINGS_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "chess_settings.json")
CGNAT = ipaddress.ip_network("100.64.0.0/10")        # shared ISP space; also used by Tailscale


def load_settings():
    try:
        with open(SETTINGS_FILE, encoding="utf-8") as f:
            d = json.load(f)
        return d if isinstance(d, dict) else {}
    except (OSError, ValueError):
        return {}


def save_settings(**changes):
    d = load_settings()
    d.update(changes)
    try:
        with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
            json.dump(d, f, indent=2)
    except OSError:
        pass


def is_local_address(ip):
    """True for addresses on this computer / the local network (and Tailscale-style VPN addresses)."""
    try:
        a = ipaddress.ip_address(ip)
    except ValueError:
        return False
    if getattr(a, "ipv4_mapped", None):
        a = a.ipv4_mapped
    return a.is_private or a.is_loopback or a.is_link_local or (a.version == 4 and a in CGNAT)


class UPnPError(Exception):
    pass


UPNP_SERVICES = ("urn:schemas-upnp-org:service:WANIPConnection:2", "urn:schemas-upnp-org:service:WANIPConnection:1",
                 "urn:schemas-upnp-org:service:WANPPPConnection:1")
_NO_PROXY = urllib.request.build_opener(urllib.request.ProxyHandler({}))      # the router is always local


def upnp_find(timeout=3.0, target=("239.255.255.250", 1900)):
    """Ask the local network for an internet gateway (the router).  Returns (control URL, service type)."""
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, 2)
        s.settimeout(0.5)
        for st in ("urn:schemas-upnp-org:device:InternetGatewayDevice:1",
                   "urn:schemas-upnp-org:device:InternetGatewayDevice:2") + UPNP_SERVICES[1:2]:
            msg = ('M-SEARCH * HTTP/1.1\r\nHOST: 239.255.255.250:1900\r\nMAN: "ssdp:discover"\r\nMX: 2\r\n'
                   'ST: %s\r\n\r\n' % st).encode()
            s.sendto(msg, target)
        locations, deadline = [], time.time() + timeout
        while time.time() < deadline:
            try:
                data, _ = s.recvfrom(4096)
            except socket.timeout:
                if locations:
                    break
                continue
            for line in data.decode("latin-1").split("\r\n"):
                if line.lower().startswith("location:"):
                    loc = line.split(":", 1)[1].strip()
                    if loc not in locations:
                        locations.append(loc)
    except OSError as exc:
        raise UPnPError("network error (%s)" % (exc.strerror or exc))
    finally:
        s.close()
    if not locations:
        raise UPnPError("no router answered - UPnP may be switched off on it")
    for loc in locations:
        try:
            return upnp_control(loc)
        except (UPnPError, OSError, ValueError, ET.ParseError):
            continue
    raise UPnPError("the router doesn't offer port forwarding over UPnP")


def upnp_control(location):
    with _NO_PROXY.open(location, timeout=3) as r:
        root = ET.fromstring(r.read())
    base = location
    for el in root.iter():
        if el.tag.endswith("URLBase") and el.text:
            base = el.text.strip()
    for el in root.iter():
        if not el.tag.endswith("service"):
            continue
        fields = {child.tag.split("}")[-1]: (child.text or "").strip() for child in el}
        if fields.get("serviceType") in UPNP_SERVICES and fields.get("controlURL"):
            return urllib.parse.urljoin(base, fields["controlURL"]), fields["serviceType"]
    raise UPnPError("no port-forwarding service")


def upnp_call(control, service, action, **args):
    body = ('<?xml version="1.0"?><s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" '
            's:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/"><s:Body><u:%s xmlns:u="%s">%s</u:%s>'
            '</s:Body></s:Envelope>' % (action, service, "".join("<%s>%s</%s>" % (k, xml_escape(str(v)), k)
                                                                 for k, v in args.items()), action))
    req = urllib.request.Request(control, data=body.encode(), method="POST", headers={
        "Content-Type": 'text/xml; charset="utf-8"', "SOAPAction": '"%s#%s"' % (service, action)})
    try:
        with _NO_PROXY.open(req, timeout=4) as r:
            data = r.read()
    except urllib.error.HTTPError as exc:
        text_ = exc.read().decode("utf-8", "replace")
        code = re.search(r"<errorCode>(\d+)</errorCode>", text_)
        desc = re.search(r"<errorDescription>([^<]*)</errorDescription>", text_)
        raise UPnPError("%s%s" % ("error %s" % code.group(1) if code else "HTTP %d" % exc.code,
                                  " - " + desc.group(1) if desc else ""))
    except (urllib.error.URLError, OSError) as exc:
        raise UPnPError("the router didn't respond (%s)" % getattr(exc, "reason", exc))
    out = {}
    for el in ET.fromstring(data).iter():
        tag = el.tag.split("}")[-1]
        if tag.startswith("New"):
            out[tag] = (el.text or "").strip()
    return out


def upnp_open_port(control, service, port, client):
    for lease in (0, 86400):                     # some routers refuse permanent (0) mappings
        try:
            upnp_call(control, service, "AddPortMapping", NewRemoteHost="", NewExternalPort=port, NewProtocol="TCP",
                      NewInternalPort=port, NewInternalClient=client, NewEnabled=1,
                      NewPortMappingDescription="Pygame Chess", NewLeaseDuration=lease)
            return
        except UPnPError as exc:
            if "718" in str(exc):
                raise UPnPError("port %d is already forwarded to another computer" % port)
            last = exc
    raise last


class Internet:
    """The 'Other networks' option.  Off: only computers on the local network (or a VPN like Tailscale) can
    connect to this game.  On: anyone who knows your public address can, and the router is asked to forward
    the game's port to this computer."""

    def __init__(self):
        self.enabled = bool(load_settings().get("other_networks", False))
        self.status, self.status_ok, self.public_ip = "", True, None
        self.mapping = None                      # (control URL, service type) while the router forwards the port
        self.lock = threading.Lock()
        if self.enabled:
            self.start()

    def allows(self, ip):
        return self.enabled or is_local_address(ip)

    def set(self, on):
        if on == self.enabled:
            return
        self.enabled = on
        save_settings(other_networks=on)
        if on:
            self.start()
        else:
            self.status, self.public_ip = "", None
            threading.Thread(target=self.close, daemon=True).start()

    def start(self):
        self.status, self.status_ok = "Asking your router to open port %d..." % NET_PORT, True
        threading.Thread(target=self._open, daemon=True).start()

    def _open(self):
        me = local_ip()
        try:
            control, service = upnp_find()
            try:
                ext = upnp_call(control, service, "GetExternalIPAddress").get("NewExternalIPAddress") or None
            except UPnPError:
                ext = None
            upnp_open_port(control, service, NET_PORT, me)
        except UPnPError as exc:
            if self.enabled:
                self.status, self.status_ok = ("Router didn't open the port (%s). Forward TCP port %d to %s "
                                               "on your router, or use a VPN like Tailscale." % (exc, NET_PORT, me),
                                               False)
            return
        with self.lock:
            self.mapping = (control, service)
        if not self.enabled:                     # switched off while we were asking
            self.close()
            return
        self.public_ip = ext
        if ext and is_local_address(ext):
            self.status, self.status_ok = ("Port opened, but your internet provider shares one address between "
                                           "customers, so others can't reach you directly. Use a VPN like "
                                           "Tailscale, or let a friend host.", False)
        else:
            self.status, self.status_ok = ("Friends on other networks: use %s:%d" % (ext, NET_PORT) if ext else
                                           "Port %d opened on your router." % NET_PORT), True

    def close(self):
        """Remove the router's port forwarding (switching off, or quitting)."""
        with self.lock:
            m, self.mapping = self.mapping, None
        if m:
            try:
                upnp_call(m[0], m[1], "DeletePortMapping", NewRemoteHost="", NewExternalPort=NET_PORT,
                          NewProtocol="TCP")
            except UPnPError:
                pass


class Peer:
    """A connected opponent: newline-delimited JSON, read on a background thread into a queue."""

    def __init__(self, sock, addr):
        self.sock, self.addr = sock, str(addr[0]).lstrip("@")
        self.q = queue.Queue()
        self.alive = True
        self.lock = threading.Lock()
        self.last_rx = time.time()
        try:
            sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        except OSError:
            pass
        threading.Thread(target=self._read, daemon=True).start()
        threading.Thread(target=self._keepalive, daemon=True).start()

    def _keepalive(self):
        while self.alive:
            time.sleep(PING_EVERY)
            if not self.alive:
                break
            if time.time() - self.last_rx > PEER_TIMEOUT:     # the other side vanished (sleep, Wi-Fi drop...)
                self.close()
                break
            self.send({"type": "ping"})

    def _read(self):
        try:
            for line in self.sock.makefile("r", encoding="utf-8"):
                self.last_rx = time.time()
                try:
                    msg = json.loads(line)
                except ValueError:
                    continue
                if isinstance(msg, dict) and msg.get("type") != "ping":
                    self.q.put(msg)
        except (OSError, ValueError):
            pass
        self.alive = False
        self.q.put({"type": "_closed"})

    def send(self, msg):
        data = (json.dumps(msg) + "\n").encode("utf-8")
        try:
            with self.lock:
                self.sock.sendall(data)
        except OSError:
            self.alive = False

    def get(self):
        try:
            return self.q.get_nowait()
        except queue.Empty:
            return None

    def close(self):
        self.alive = False
        try:
            self.sock.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass
        try:
            self.sock.close()
        except OSError:
            pass


class Listener:
    """Accepts incoming challenge connections on NET_PORT."""

    def __init__(self, port=NET_PORT):
        self.port = port
        self.q = queue.Queue()
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        if hasattr(socket, "SO_EXCLUSIVEADDRUSE"):      # Windows: never share the port with a second copy
            self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
        else:
            self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.sock.bind(("", port))
        self.sock.listen(4)
        self.sock.settimeout(0.5)
        self.running = True
        threading.Thread(target=self._run, daemon=True).start()

    def _run(self):
        while self.running:
            try:
                c, a = self.sock.accept()
            except socket.timeout:
                continue
            except OSError:             # e.g. a connection reset before we accepted it: keep listening
                if not self.running:
                    break
                time.sleep(0.2)
                continue
            threading.Thread(target=self._sniff, args=(c, a), daemon=True).start()

    def _sniff(self, c, a):
        """A browser (chess.html) opens with an HTTP request for a WebSocket; the Python game sends JSON."""
        try:
            c.settimeout(3.0)
            head, end = b"", time.time() + 3.0
            while len(head) < 4 and b"GET "[:len(head)] == head and time.time() < end:
                head = c.recv(4, socket.MSG_PEEK)
                if not head:
                    raise OSError("closed")
                if len(head) < 4:
                    time.sleep(0.05)
            if head == b"GET ":
                c = ws_handshake(c)
            c.settimeout(None)
        except socket.timeout:
            c.settimeout(None)            # a quiet client: treat it as a normal connection
        except OSError:
            try:
                c.close()
            except OSError:
                pass
            return
        self.q.put((c, a))

    def get(self):
        try:
            return self.q.get_nowait()
        except queue.Empty:
            return None

    def stop(self):
        self.running = False
        try:
            self.sock.close()
        except OSError:
            pass


WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
BROWSER_CODE = re.compile(r"[a-z0-9]{3}-[a-z0-9]{3}")


def is_browser_code(s):
    """Browser players (chess.html) get a code like k3m-9q2 instead of an address; they have to connect to you."""
    return bool(BROWSER_CODE.fullmatch(s.strip().lower()))


def ws_handshake(sock):
    """Answer a browser's WebSocket upgrade request; returns a socket-like object for Peer."""
    data = b""
    while b"\r\n\r\n" not in data:
        chunk = sock.recv(4096)
        if not chunk or len(data) > 16384:
            raise OSError("bad request")
        data += chunk
    key = None
    for line in data.split(b"\r\n\r\n", 1)[0].decode("latin-1").split("\r\n")[1:]:
        k, _, v = line.partition(":")
        if k.strip().lower() == "sec-websocket-key":
            key = v.strip()
    if not key:
        sock.sendall(b"HTTP/1.1 400 Bad Request\r\nContent-Type: text/plain\r\nConnection: close\r\n\r\n"
                     b"This is a Pygame Chess player. Open chess.html and challenge this address from there.\n")
        raise OSError("not a WebSocket request")
    accept = base64.b64encode(hashlib.sha1((key + WS_GUID).encode("ascii")).digest()).decode("ascii")
    sock.sendall(("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
                  "Sec-WebSocket-Accept: %s\r\n\r\n" % accept).encode("ascii"))
    return WSSocket(sock)


class WSSocket:
    """A browser connection: looks like a plain socket to Peer, with one JSON message per WebSocket frame."""

    def __init__(self, sock):
        self.sock = sock
        self.wlock = threading.Lock()

    def setsockopt(self, *args):
        self.sock.setsockopt(*args)

    def settimeout(self, t):
        self.sock.settimeout(t)

    def getpeername(self):
        return self.sock.getpeername()

    def _frame(self, op, payload):
        n = len(payload)
        if n < 126:
            head = struct.pack("!BB", 0x80 | op, n)
        elif n < 65536:
            head = struct.pack("!BBH", 0x80 | op, 126, n)
        else:
            head = struct.pack("!BBQ", 0x80 | op, 127, n)
        with self.wlock:
            self.sock.sendall(head + payload)

    def sendall(self, data):
        for line in data.decode("utf-8").splitlines():
            if line:
                self._frame(0x1, line.encode("utf-8"))

    def _recv(self, n):
        buf = b""
        while len(buf) < n:
            chunk = self.sock.recv(n - len(buf))
            if not chunk:
                raise OSError("closed")
            buf += chunk
        return buf

    def makefile(self, *args, **kwargs):
        return self._lines()

    def _lines(self):
        parts = []
        while True:
            b1, b2 = self._recv(2)
            op, n = b1 & 0x0F, b2 & 0x7F
            if n == 126:
                n = struct.unpack("!H", self._recv(2))[0]
            elif n == 127:
                n = struct.unpack("!Q", self._recv(8))[0]
            if n > 1 << 22:
                return
            mask = self._recv(4) if b2 & 0x80 else None
            data = self._recv(n)
            if mask:
                data = bytes(c ^ mask[i % 4] for i, c in enumerate(data))
            if op == 0x8:                 # close
                return
            if op == 0x9:                 # ping
                self._frame(0xA, data)
            elif op in (0x0, 0x1):
                parts.append(data)
                if b1 & 0x80:
                    yield b"".join(parts).decode("utf-8", "replace") + "\n"
                    parts = []

    def shutdown(self, how):
        try:
            self._frame(0x8, b"")
        except OSError:
            pass
        self.sock.shutdown(how)

    def close(self):
        self.sock.close()


CHAT_MAX = 150
ME_COLOR = (130, 200, 110)
OPP_COLOR = (120, 170, 235)


def clean_chat(t):
    return "".join(ch for ch in str(t) if ch.isprintable())[:CHAT_MAX].strip()


def wrap_px(s, size, width):
    """Greedy word wrap by rendered pixel width."""
    f, lines, cur = font(size), [], ""
    for word in s.split(" "):
        cand = word if not cur else cur + " " + word
        if f.size(cand)[0] <= width:
            cur = cand
            continue
        if cur:
            lines.append(cur)
        while f.size(word)[0] > width:               # a single word longer than the line
            n = len(word)
            while n > 1 and f.size(word[:n])[0] > width:
                n -= 1
            lines.append(word[:n])
            word = word[n:]
        cur = word
    lines.append(cur)
    return lines


class ChatMixin:
    """Chat for LAN games: a Moves / Chat tab pair in the side panel.  Enter opens the chat box and sends;
    Esc closes it.  In 2v2 games Tab (or the All / Team button) switches between public and team chat."""
    CHAT_SIZE = 20
    TAB_MOVES = pygame.Rect(760, 0, 205, 28)        # y is set when the panel is drawn
    TAB_CHAT = pygame.Rect(975, 0, 205, 28)
    CHAT_W = 420
    CHAT_TOP_PAD = 36
    INPUT_Y = 604

    chat_readonly = False

    def chat_init(self):
        self.chat = []                # (who or None, text, color, team)
        self.chat_text = ""
        self.chat_focus = False
        self.tab = "moves"
        self.unread = 0
        self.team_chat = False
        self.tab_y = 245

    def inherit_chat(self, old):
        self.chat, self.tab, self.team_chat = old.chat, old.tab, old.team_chat
        self.chat_add(None, "- rematch started -", MUTED)

    def can_team_chat(self):
        return False

    def chat_add(self, who, msg, color, team=False):
        self.chat.append((who, msg, color, team))
        del self.chat[:-200]
        if self.tab != "chat":
            self.unread += 1

    def send_chat(self, msg, team):
        raise NotImplementedError

    # geometry
    def chat_rects(self):
        tm = self.TAB_MOVES.move(0, self.tab_y)
        tc = self.TAB_CHAT.move(0, self.tab_y)
        if self.can_team_chat():
            chan = pygame.Rect(760, self.INPUT_Y, 62, 36)
            box = pygame.Rect(826, self.INPUT_Y, self.CHAT_W - 66, 36)
        else:
            chan, box = None, pygame.Rect(760, self.INPUT_Y, self.CHAT_W, 36)
        return tm, tc, chan, box

    def open_chat(self):
        self.tab, self.unread, self.chat_focus = "chat", 0, True

    # input
    def chat_key(self, e):
        """Returns True when the key was used by the chat."""
        if not self.chat_focus:
            if e.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
                self.open_chat()
                self.chat_focus = not self.chat_readonly
                return True
            return False
        if e.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
            msg = clean_chat(self.chat_text)
            if msg:
                self.send_chat(msg, self.team_chat and self.can_team_chat())
            self.chat_text = ""
        elif e.key == pygame.K_ESCAPE:
            self.chat_focus = False
        elif e.key == pygame.K_TAB:
            if self.can_team_chat():
                self.team_chat = not self.team_chat
        elif e.key == pygame.K_BACKSPACE:
            self.chat_text = self.chat_text[:-1]
        elif e.key == pygame.K_F11:
            return False
        elif e.unicode and e.unicode.isprintable() and len(self.chat_text) < CHAT_MAX:
            self.chat_text += e.unicode
        return True

    def chat_click(self, pos):
        """Returns True when the click was used by the chat."""
        tm, tc, chan, box = self.chat_rects()
        if tm.collidepoint(pos):
            self.tab, self.chat_focus = "moves", False
            return True
        if tc.collidepoint(pos):
            self.tab, self.unread = "chat", 0
            return True
        if self.tab == "chat" and chan and chan.collidepoint(pos):
            self.team_chat = not self.team_chat
            self.chat_focus = True
            return True
        if self.tab == "chat" and box.collidepoint(pos):
            self.chat_focus = not self.chat_readonly
            return True
        self.chat_focus = False
        return False

    # drawing (replaces the plain move list in the side panel)
    def draw_log(self, s, px, y):
        self.tab_y = y
        tm, tc, chan, box = self.chat_rects()
        button(s, tm, "Moves", self.tab == "moves")
        button(s, tc, "Chat (%d)" % self.unread if self.unread else "Chat", self.tab == "chat")
        y += self.CHAT_TOP_PAD
        if self.tab == "moves":
            self.draw_moves(s, px, y, 640)
            return
        size, lh, width = self.CHAT_SIZE, 19, self.CHAT_W
        lines = []
        for who, msg, color, team in self.chat:
            if who is None:
                lines += [(None, ln, color) for ln in wrap_px(msg, size, width)]
                continue
            prefix = ("[Team] " if team else "") + who + ": "
            wrapped = wrap_px(prefix + msg, size, width)
            lines.append((prefix, wrapped[0], color))
            lines += [(None, ln, TEXT) for ln in wrapped[1:]]
        n_show = max(1, (self.INPUT_Y - 6 - y) // lh)
        if not lines:
            text(s, "No messages yet.", size, (px, y), MUTED)
            text(s, "Press Enter to chat.", size, (px, y + lh), MUTED)
        for prefix, ln, color in lines[-n_show:]:
            if prefix and ln.startswith(prefix):
                r = text(s, prefix, size, (px, y), color)
                text(s, ln[len(prefix):], size, (r.right, y), TEXT)
            else:
                text(s, ln, size, (px, y), color)
            y += lh
        if chan:
            button(s, chan, "Team" if self.team_chat else "All", self.team_chat)
        pygame.draw.rect(s, (24, 22, 20), box, border_radius=6)
        pygame.draw.rect(s, ACCENT if self.chat_focus else (78, 74, 70), box, 2, border_radius=6)
        if self.chat_text or self.chat_focus:
            shown = self.chat_text
            while shown and font(size).size(shown + "|")[0] > box.w - 14:
                shown = shown[1:]
            caret = "|" if self.chat_focus and int(time.time() * 2) % 2 else ""
            text(s, shown + caret, size, (box.x + 7, box.y + 10))
        else:
            text(s, "Spectating - read only" if self.chat_readonly else
                 "Enter to chat" + (" (Tab: team)" if chan and box.w > 200 else ""), size,
                 (box.x + 7, box.y + 10), (110, 106, 100))


class SpecHostMixin:
    """Lets friends watch a LAN game through this player: they get a snapshot of every move so far, then each
    move as it is played, plus the public chat (never team chat).  Watchers can't affect the game."""
    MAX_SPECS = 8
    specs = ()

    def spec_init(self):
        self.specs = []               # [(Peer, name)]
        self.spec_result_sent = False

    def spec_info(self):
        raise NotImplementedError

    def spec_log(self):
        raise NotImplementedError

    def neutral_result(self):
        return self.result

    def add_spectator(self, peer, name, quiet=False):
        peer.send({"type": "spec_start", "info": self.spec_info(), "events": self.spec_log(),
                   "result": self.neutral_result() if self.result else None})
        self.specs.append((peer, name))
        if not quiet:
            self.chat_add(None, "%s is watching" % name, MUTED)

    def adopt_spectators(self, old):
        for peer, name in old.specs:
            if peer.alive:
                self.add_spectator(peer, name, quiet=True)
        old.specs = []

    def spec_send(self, msg):
        for peer, _ in self.specs:
            peer.send(msg)

    def spec_ev(self, ev):
        if not getattr(self, "replaying", False):
            self.spec_send({"type": "spec", "ev": ev})

    def chat_add(self, who, msg, color, team=False):
        super().chat_add(who, msg, color, team)
        if self.specs and not team:
            self.spec_send({"type": "spec_chat", "who": my_name() if who == "You" else who, "text": msg,
                            "color": list(color)})

    def spec_pump(self):
        for item in list(self.specs):
            peer, name = item
            while True:
                m = peer.get()
                if m is None:
                    break
                if m.get("type") == "_closed":
                    self.specs.remove(item)
                    self.chat_add(None, "%s stopped watching" % name, MUTED)
                    break
            if item in self.specs and not peer.alive:
                self.specs.remove(item)
        if self.result and not self.spec_result_sent:
            self.spec_result_sent = True
            self.spec_ev(["end", self.neutral_result()])

    def spec_close(self):
        for peer, _ in self.specs:
            peer.send({"type": "spec_end", "text": "The player you were watching through left the game"})
            peer.close()
        self.specs = []

    def watching_note(self):
        return "  - %d watching" % len(self.specs) if self.specs else ""


class NetGame2P(SpecHostMixin, ChatMixin, Game2P):
    """Two humans on different machines.  Both sides run the same deterministic board and swap moves."""
    HINT = "Rematch to play again with colors swapped, or go back"
    FLAG_GRACE = 5.0      # seconds we wait for the opponent's own client to report their time loss

    def __init__(self, glyphs, variant, side, peer, opp_name, back_to="lan", opp_rating=None):
        super().__init__(glyphs, variant, ELOS[0], side)
        self.peer, self.opp_name, self.back_to = peer, opp_name, back_to
        # rated when both players asked for it (the opponent sent their rating)
        self.rated = variant in RATED_VARIANTS and isinstance(opp_rating, (int, float)) and \
            not isinstance(opp_rating, bool)
        self.opp_rating = int(round(opp_rating)) if self.rated else None
        self.rematch_rating = None
        self.chat_init()
        self.spec_init()
        self.spec_events = []
        self.opp_label = "Opp"
        where = "online" if isinstance(getattr(peer, "sock", None), RelayChannel) else "LAN"
        self.title += (" - rated (%s)" if self.rated else " (%s)") % where
        if self.rated:
            rated_started(self)
        self.rematch_me = self.rematch_them = False
        self.next_game = None
        self.flag_since = None

    def subtitle(self):
        return "vs %s (%s)%s" % (self.opp_name[:12], self.opp_rating if self.rated else self.peer.addr,
                                 self.watching_note())

    # spectators
    def spec_info(self):
        names = {self.human: my_name(), -self.human: self.opp_name}
        return {"kind": 2, "variant": self.variant, "white": names[1], "black": names[-1],
                "clock": {"1": round(self.clock[1], 2), "-1": round(self.clock[-1], 2)}}

    def spec_log(self):
        return self.spec_events

    def neutral_result(self):
        r, me = self.result, self.human
        if r == "You resigned":
            return "%s resigned - %s wins!" % (self.color(me), self.color(-me))
        if r == "Opponent resigned - you win!":
            return "%s resigned - %s wins!" % (self.color(-me), self.color(me))
        if r == "Opponent disconnected":
            return "%s disconnected" % self.color(-me)
        return r

    def status_text(self):
        if self.result:
            if self.rematch_me and not self.rematch_them:
                return "Rematch offered..."
            if self.rematch_them and not self.rematch_me:
                return "Opponent wants a rematch"
            return "Game over"
        if self.board.turn != self.human:
            return "Opponent's move"
        return "Check! Your move" if self.board.in_check() else "Your move"

    def color(self, side):
        return "White" if side == 1 else "Black"

    def play(self, m):
        local = self.board.turn == self.human
        super().play(m)
        ev = ["m", list(m), {"1": round(self.clock[1], 2), "-1": round(self.clock[-1], 2)}]
        self.spec_events.append(ev)
        self.spec_ev(ev)
        if local:
            self.peer.send({"type": "move", "m": list(m), "clock": round(self.clock[self.human], 2)})

    def resign(self):
        if not self.result:
            self.result = "You resigned"
            self.peer.send({"type": "resign"})

    def send_chat(self, msg, team):
        if not self.peer.alive:
            self.chat_add(None, "(not sent - opponent disconnected)", MUTED)
            return
        self.peer.send({"type": "chat", "text": msg})
        self.chat_add("You", msg, ME_COLOR)

    def close(self):
        """Leaving the game: resign if it is still running, then hang up."""
        self.resign()
        note_finished(self)
        self.spec_pump()                      # lets watchers see the resignation
        self.spec_close()
        self.peer.close()

    def handle(self, msg):
        t = msg.get("type")
        if t == "move":
            try:
                mv = tuple(int(x) for x in msg["m"])
            except (KeyError, TypeError, ValueError):
                return
            if self.result or self.board.turn == self.human:
                return
            if not move_ok(mv, self.legal, PROMO_KIND, 4):
                self.result = "Out of sync - illegal move received"
                return
            self.play(mv)
            if isinstance(msg.get("clock"), (int, float)):
                self.clock[-self.human] = float(msg["clock"])
            self.flag_since = None
        elif t == "resign":
            if not self.result:
                self.result = "Opponent resigned - you win!"
        elif t == "timeout":
            if not self.result:
                self.clock[-self.human] = 0
                self.result = "%s ran out of time - %s wins!" % (self.color(-self.human), self.color(self.human))
        elif t == "over":                  # a tournament match decided by the organizer
            if not self.result:
                self.result = str(msg.get("text") or "Match over")[:60]
        elif t == "rematch":
            self.rematch_them = True
            r = msg.get("rating")
            self.rematch_rating = r if isinstance(r, (int, float)) and not isinstance(r, bool) else None
        elif t == "chat":
            msg = clean_chat(msg.get("text", ""))
            if msg:
                self.chat_add(self.opp_name[:12], msg, OPP_COLOR)
        elif t == "_closed":
            if not self.result:
                self.result = "Opponent disconnected"
            self.rematch_them = False
            self.chat_add(None, "%s disconnected" % self.opp_name[:12], MUTED)

    def update(self):
        now = time.time()
        dt, self.tick = now - self.tick, now
        self.spec_pump()
        while True:
            if self.rematch_me and self.rematch_them and self.peer.alive:
                if self.next_game is None:
                    self.next_game = NetGame2P(self.g, self.variant, -self.human, self.peer, self.opp_name,
                                               self.back_to, self.rematch_rating if self.rated else None)
                    self.next_game.inherit_chat(self)
                break                            # later messages belong to the new game
            msg = self.peer.get()
            if msg is None:
                break
            self.handle(msg)
        if self.result or not self.blitz or self.animating():
            return
        turn = self.board.turn
        self.clock[turn] -= dt
        if turn == self.human and self.clock[turn] <= 0:          # we are the authority on our own clock
            self.clock[turn] = 0
            self.peer.send({"type": "timeout"})
            self.result = "%s ran out of time - %s wins!" % (self.color(turn), self.color(-turn))
        elif turn != self.human and self.clock[turn] <= 0:
            self.clock[turn] = 0
            self.flag_since = self.flag_since or now
            if now - self.flag_since > self.FLAG_GRACE:
                self.result = "%s ran out of time - %s wins!" % (self.color(turn), self.color(-turn))

    def buttons(self):
        if getattr(self, "tournament", False):
            return [("Menu", pygame.Rect(760, 650, 205, 40)), ("Flip board", pygame.Rect(760, 700, 205, 40)),
                    ("Resign", pygame.Rect(975, 700, 205, 40))] + self.review_buttons()
        return [("Menu", pygame.Rect(760, 650, 205, 40)), ("Rematch", pygame.Rect(975, 650, 205, 40)),
                ("Flip board", pygame.Rect(760, 700, 205, 40)), ("Resign", pygame.Rect(975, 700, 205, 40))] + \
            self.review_buttons()

    def press(self, label):
        if label == "Rematch":
            if self.result and not self.rematch_me and self.peer.alive:
                self.rematch_me = True
                note_finished(self)                  # the rating is updated before the new one is sent
                self.peer.send({"type": "rematch", "rating": rating_of(self.variant)})
            return label
        return super().press(label)


class NetGame4P(SpecHostMixin, ChatMixin, Game4P):
    """4 Player over the LAN.  The player who sent the challenges is the hub (any seat): it runs the bots,
    checks every move and relays it to everyone else, so all boards apply the same moves in the same order.
    Resignations take effect on the resigning player's own turn, so they can never race another move."""
    HINT = "The host can start a rematch, or go back"

    def __init__(self, glyphs, variant, teams, elo, seat, names, peers=None, host=None):
        super().__init__(glyphs, elo, "military" if variant in ("4pmil", "4pfull") else "standard",
                         variant in ("4parmy", "4pfull"), teams)
        self.variant = variant
        self.human = self.rot = seat
        self.names = list(names)              # player name per seat, None = bot
        self.peers = peers                    # hub: {seat: Peer}
        self.host = host                      # client: the hub's Peer
        self.is_hub = peers is not None
        self.back_to = "lan" if self.is_hub else "challenges"
        self.inq = deque()                    # client: messages from the hub, in order
        self.seat_q = {s: deque() for s in range(4)}   # hub: each remote seat's moves / resigns, in order
        self.pending_resign = set()
        self.resigning = False
        self.next_game = None
        self.title += " (LAN)"
        self.chat_init()
        self.events = []                      # every move / resignation in order (used to re-sync a player)
        self.spec_init()
        self.replaying = False
        self.resync_wait = False

    # chat: the hub relays everything; team messages only go to the sender's teammates
    def can_team_chat(self):
        return self.teams

    def send_chat(self, msg, team):
        if self.is_hub:
            self.relay_chat(self.human, msg, team)
        elif not self.host.alive:
            self.chat_add(None, "(not sent - the host left)", MUTED)
        else:
            self.host.send({"type": "chat", "text": msg, "team": team})
            self.chat_add("You", msg, PLAYER_COLORS[self.human], team)

    def relay_chat(self, p, msg, team):
        msg, team = clean_chat(msg), bool(team) and self.teams
        if not msg:
            return
        for seat, pr in list(self.peers.items()):
            if seat != p and (not team or seat % 2 == p % 2):
                pr.send({"type": "chat", "p": p, "text": msg, "team": team})
        if not team or self.human % 2 == p % 2:
            self.chat_add(self.player_name(p), msg, PLAYER_COLORS[p], team)

    # labels
    def subtitle(self):
        humans = sum(1 for n in self.names if n is not None)
        return "LAN - %d human%s%s%s" % (humans, "s" if humans != 1 else "",
                                         (", bots ~%d" % self.elo) if humans < 4 else "", self.watching_note())

    # spectators
    def spec_info(self):
        return {"kind": 4, "variant": self.variant, "teams": self.teams, "names": self.names, "elo": self.elo}

    def spec_log(self):
        return self.events

    def neutral_result(self):
        return getattr(self, "result_neutral", None) or self.result

    def player_name(self, p):
        if p == self.human:
            return "You"
        return self.names[p][:10] if self.names[p] else PLAYER_NAMES[p] + " bot"

    def input_locked(self):
        return self.resigning or bool(self.inq and not self.is_hub)

    # moves
    def broadcast(self, msg, skip=None):
        for s, pr in list(self.peers.items()):
            if s != skip:
                pr.send(msg)

    def play(self, m):
        mover = self.b.turn
        super().play(m)
        if self.replaying:
            return
        self.spec_ev(["m", mover, list(m)])
        if self.is_hub:
            self.broadcast({"type": "move", "p": mover, "m": list(m)}, skip=mover)
        elif mover == self.human:
            self.host.send({"type": "move", "m": list(m)})

    def resign_seat(self, p):
        if not self.result and self.b.alive[p]:
            super().resign_seat(p)
            self.spec_ev(["r", p])

    def legal_ok(self, mv):
        return move_ok(mv, self.legal, PROMO4, 1)

    def send_resync(self, s):
        if s in self.peers:
            self.peers[s].send({"type": "resync", "events": self.events, "names": self.names, "elo": self.elo})

    def rebuild(self, msg):
        """Client: replay the host's full history on a fresh board."""
        names, events = msg.get("names"), msg.get("events")
        if not (isinstance(names, list) and len(names) == 4 and isinstance(events, list)):
            return None
        g = NetGame4P(self.g, self.variant, self.teams, int(msg.get("elo", self.elo)), self.human, names,
                      host=self.host)
        g.replaying = True
        try:
            for ev in events:
                if ev[0] == "m":
                    mv = tuple(int(x) for x in ev[2])
                    if ev[1] != g.b.turn or not g.legal_ok(mv):
                        break
                    g.play(mv)
                elif ev[0] == "r":
                    g.resign_seat(int(ev[1]))
        except (IndexError, TypeError, ValueError):
            pass
        g.replaying = False
        g.anim, g.pause_until, g.banner = None, 0.0, None
        g.fade = {k: 0.0 for k in g.fade}
        g.resigning, g.fast = self.resigning, self.fast
        g.chat, g.tab, g.team_chat, g.unread = self.chat, self.tab, self.team_chat, self.unread
        g.chat_add(None, "Re-synced with the host", MUTED)
        return g

    def resign(self):
        if self.result or not self.b.alive[self.human] or self.resigning:
            return
        self.resigning = True
        self.log.append("You will resign on your turn" if self.b.turn != self.human else "Resigning...")
        if self.is_hub:
            self.pending_resign.add(self.human)
        else:
            self.host.send({"type": "resign"})

    def close(self):
        self.spec_close()
        if self.is_hub:
            for pr in self.peers.values():
                pr.close()
        else:
            self.resign()
            self.host.close()

    def update(self):
        self.animating()
        self.spec_pump()
        if self.is_hub:
            self.update_hub()
        else:
            self.update_client()

    def update_hub(self):
        now = time.time()
        for s, pr in list(self.peers.items()):
            while True:
                msg = pr.get()
                if msg is None:
                    break
                t = msg.get("type")
                if t in ("move", "resign"):
                    self.seat_q[s].append(msg)
                elif t == "chat":
                    self.relay_chat(s, msg.get("text", ""), msg.get("team"))
                elif t == "resync_req":
                    self.send_resync(s)
                elif t == "_closed":
                    del self.peers[s]
                    if self.names[s] is not None:
                        self.log.append("%s left - a bot takes over" % self.names[s][:12])
                        self.chat_add(None, "%s left the game" % self.names[s][:12], MUTED)
                    self.names[s] = None
                    self.broadcast({"type": "left", "p": s})
                    break
        if self.result or self.anim or now < self.pause_until:
            return
        b = self.b
        p = b.turn
        q = self.seat_q[p]
        while q:                                              # that seat's messages, in the order sent
            msg = q.popleft()
            if msg["type"] == "resign":
                self.pending_resign.add(p)
                break
            try:
                mv = tuple(int(x) for x in msg["m"])
            except (KeyError, TypeError, ValueError):
                continue
            if self.legal_ok(mv):
                self.play(mv)
                return
            q.clear()                                         # their board disagrees with ours: re-sync it
            self.send_resync(p)
            break
        if p in self.pending_resign:
            self.pending_resign.discard(p)
            self.resign_seat(p)
            self.broadcast({"type": "resign", "p": p})
            return
        if p == self.human or p in self.peers:
            return                                            # waiting for a human
        self.play(bot4_move(b, p, self.elo, self.legal))

    def update_client(self):
        now = time.time()
        while True:
            msg = self.host.get()
            if msg is None:
                break
            t = msg.get("type")
            if t == "_closed":
                if not self.result:
                    self.result = "The host left - game over"
                if self.host.alive is False and not getattr(self, "host_gone", False):
                    self.host_gone = True
                    self.chat_add(None, "The host left", MUTED)
            elif t == "chat":
                p, text_ = msg.get("p"), clean_chat(msg.get("text", ""))
                if p in (0, 1, 2, 3) and text_:
                    self.chat_add(self.player_name(p), text_, PLAYER_COLORS[p], bool(msg.get("team")) and self.teams)
            elif t == "left":
                p = msg.get("p")
                if p in (0, 1, 2, 3) and self.names[p] is not None:
                    self.log.append("%s left - a bot takes over" % self.names[p][:12])
                    self.chat_add(None, "%s left the game" % self.names[p][:12], MUTED)
                    self.names[p] = None
            elif t == "resync":
                g = self.rebuild(msg)
                if g:
                    self.next_game = g            # later messages are read by the rebuilt game
                    return
            else:
                self.inq.append(msg)
        if self.next_game or self.anim or now < self.pause_until or not self.inq:
            return
        msg = self.inq.popleft()
        t = msg.get("type")
        if t == "move":
            try:
                p, mv = msg["p"], tuple(int(x) for x in msg["m"])
            except (KeyError, TypeError, ValueError):
                return
            if self.result or self.resync_wait:
                return
            if p == self.b.turn and self.legal_ok(mv):
                self.play(mv)
            else:                                              # boards disagree: ask the host for its history
                self.resync_wait = True
                self.host.send({"type": "resync_req"})
                self.log.append("Re-syncing with the host...")
        elif t == "resign" and not self.resync_wait:
            p = msg.get("p")
            if p in (0, 1, 2, 3):
                self.resign_seat(p)
        elif t == "start":                                     # the host started a rematch
            names = msg.get("names")
            if isinstance(names, list) and len(names) == 4:
                self.next_game = NetGame4P(self.g, self.variant, self.teams, int(msg.get("elo", self.elo)),
                                           self.human, names, host=self.host)
                self.next_game.inherit_chat(self)

    # buttons
    def buttons(self):
        btns = [("Menu", pygame.Rect(760, 650, 205, 40)), ("Resign", pygame.Rect(760, 700, 205, 40)),
                ("Speed: 4x" if self.fast else "Speed: 1x", pygame.Rect(975, 700, 205, 40))]
        if self.is_hub:
            btns.insert(1, ("Rematch", pygame.Rect(975, 650, 205, 40)))
        return btns

    def press(self, label):
        if label == "Rematch":
            if self.result and self.is_hub:
                names = [self.names[s] if (s == self.human or s in self.peers) else None for s in range(4)]
                self.broadcast({"type": "start", "names": names, "elo": self.elo})
                self.next_game = NetGame4P(self.g, self.variant, self.teams, self.elo, self.human, names,
                                           peers=dict(self.peers))
                self.next_game.inherit_chat(self)
            return label
        return super().press(label)


class SpecViewMixin:
    """A read-only game fed by a player's spectator stream."""
    HINT = "You're spectating - go back to leave"
    back_to = "lan"
    chat_readonly = True

    def spec_view_init(self, peer):
        self.peer = peer
        self.squeue = deque()
        self.next_game = None
        self.chat_init()

    def replay(self, events, result):
        self.replaying = True
        for ev in events:
            if not self.apply_ev(ev):
                break
        self.replaying = False
        self.anim, self.choice = None, None
        if hasattr(self, "pause_until"):
            self.pause_until, self.banner = 0.0, None
            self.fade = {k: 0.0 for k in self.fade}
        if result and not self.result:
            self.result = result

    def click(self, pos):
        pass                                          # watching only (planning arrows still work)

    def send_chat(self, msg, team):
        self.chat_add(None, "Spectators can't send messages", MUTED)

    def close(self):
        self.peer.close()

    def spec_read(self):
        while True:
            msg = self.peer.get()
            if msg is None:
                return
            t = msg.get("type")
            if t == "spec":
                self.squeue.append(msg.get("ev"))
            elif t == "spec_chat":
                col = msg.get("color")
                col = tuple(col) if isinstance(col, list) and len(col) == 3 else TEXT
                who = msg.get("who")
                text_ = clean_chat(msg.get("text", ""))
                if text_:
                    self.chat_add(str(who)[:12] if who else None, text_, col)
            elif t == "spec_start":                   # the players started a rematch (or a re-sync)
                g = make_spectator(self.g, msg, self.peer)
                if g:
                    g.chat, g.tab, g.unread = self.chat, self.tab, self.unread
                    self.next_game = g
                    return
            elif t == "spec_end":
                self.chat_add(None, str(msg.get("text", "The game ended"))[:80], MUTED)
            elif t == "_closed":
                self.conn_lost = True             # shown once the moves already received have played out

    def spec_update(self):
        self.spec_read()
        if getattr(self, "conn_lost", False) and not self.squeue and not self.result and not self.anim:
            self.result = "Lost the connection to the game"
        if self.next_game or self.animating() or time.time() < getattr(self, "pause_until", 0) or not self.squeue:
            return
        if not self.apply_ev(self.squeue.popleft()) and not self.result:
            self.result = "Lost sync with the game"

    def buttons(self):
        return [("Menu", pygame.Rect(760, 650, 205, 40))] + self.extra_buttons() + \
            (self.review_buttons() if hasattr(self, "review_buttons") else [])


class SpecGame2P(SpecViewMixin, ChatMixin, Game2P):
    def __init__(self, glyphs, info, peer):
        super().__init__(glyphs, info["variant"], ELOS[0], 1)
        self.spec_view_init(peer)
        self.white, self.black = str(info.get("white", "?"))[:12], str(info.get("black", "?"))[:12]
        self.me_label, self.opp_label = "White", "Black"
        self.title += " (watching)"
        clock = info.get("clock") or {}
        for k, side in (("1", 1), ("-1", -1)):
            if isinstance(clock.get(k), (int, float)):
                self.clock[side] = float(clock[k])

    def subtitle(self):
        return "%s vs %s" % (self.white, self.black)

    def side_text(self):
        return "Spectating: %s is White" % self.white

    def status_text(self):
        if self.result:
            return "Game over"
        side = "White" if self.board.turn == 1 else "Black"
        return ("%s in check" if self.board.in_check() else "%s to move") % side

    def apply_ev(self, ev):
        try:
            if ev[0] == "m":
                mv = tuple(int(x) for x in ev[1])
                if self.result or not move_ok(mv, self.legal, PROMO_KIND, 4):
                    return bool(self.result)
                self.play(mv)
                clock = ev[2] if len(ev) > 2 else {}
                for k, side in (("1", 1), ("-1", -1)):
                    if isinstance(clock.get(k), (int, float)):
                        self.clock[side] = float(clock[k])
            elif ev[0] == "end":
                if not self.result:
                    self.result = str(ev[1])[:60]
            return True
        except (IndexError, TypeError, ValueError, AttributeError):
            return False

    def update(self):
        now = time.time()
        dt, self.tick = now - self.tick, now
        self.spec_update()
        if self.blitz and not self.result and not self.animating():
            t = self.board.turn
            self.clock[t] = max(0.0, self.clock[t] - dt)     # display only; the players' clocks decide

    def extra_buttons(self):
        return [("Flip board", pygame.Rect(975, 650, 205, 40))]


class SpecGame4P(SpecViewMixin, ChatMixin, Game4P):
    def __init__(self, glyphs, info, peer):
        v = info["variant"]
        super().__init__(glyphs, int(info.get("elo", 900)), "military" if v in ("4pmil", "4pfull") else "standard",
                         v in ("4parmy", "4pfull"), bool(info.get("teams")))
        self.spec_view_init(peer)
        self.variant = v
        self.human, self.rot = -1, 0
        names = info.get("names")
        self.names = [str(n)[:10] if n else None for n in names] if isinstance(names, list) and len(names) == 4 \
            else [None] * 4
        self.title += " (watching)"

    def subtitle(self):
        return "Spectating - " + ("Teams 2v2" if self.teams else "Free-for-all")

    def player_name(self, p):
        return self.names[p] or PLAYER_NAMES[p] + " bot"

    def seat_label(self, p):
        return self.player_name(p) + ("" if self.b.alive[p] else " (out)")

    def finish(self):
        super().finish()
        self.result = self.result_neutral

    def apply_ev(self, ev):
        try:
            if ev[0] == "m":
                p, mv = int(ev[1]), tuple(int(x) for x in ev[2])
                if self.result:
                    return True
                if p != self.b.turn or not move_ok(mv, self.legal, PROMO4, 1):
                    return False
                self.play(mv)
            elif ev[0] == "r":
                self.resign_seat(int(ev[1]))
            elif ev[0] == "end":
                if not self.result:
                    self.result = str(ev[1])[:60]
            return True
        except (IndexError, TypeError, ValueError):
            return False

    def update(self):
        self.spec_update()

    def extra_buttons(self):
        return [("Speed: 4x" if self.fast else "Speed: 1x", pygame.Rect(975, 650, 205, 40))]


def make_spectator(glyphs, msg, peer):
    """Build the spectator view from a player's spec_start snapshot."""
    try:
        info = msg["info"]
        if info.get("kind") == 2 and info.get("variant") in LAN_VARIANTS:
            g = SpecGame2P(glyphs, info, peer)
        elif info.get("kind") == 4 and info.get("variant") in LAN4_VARIANTS:
            g = SpecGame4P(glyphs, info, peer)
        else:
            return None
        events = msg.get("events")
        g.replay(events if isinstance(events, list) else [], msg.get("result"))
        return g
    except (KeyError, TypeError, ValueError, AttributeError):
        return None


def describe_challenge(msg):
    v = msg["variant"]
    label = dict(VARIANTS)[v]
    if is4(v):
        seat, host = msg["seat"], msg.get("host_seat", 0)
        ally = msg.get("teams") and seat == (host + 2) % 4
        return "%s%s - you'd be %s%s (host is %s)" % (label, " 2v2" if msg.get("teams") else "", PLAYER_NAMES[seat],
                                                      ", their ally" if ally else "", PLAYER_NAMES[host])
    rated = msg.get("rated") and isinstance(msg.get("rating"), (int, float))
    return "%s - you'd play %s%s" % (label, "White" if msg["host_side"] == 1 else "Black",
                                     "  -  rated (they're %d, you're %d)" % (msg["rating"], rating_of(v)) if rated
                                     else "  -  unrated")


def valid_challenge(msg):
    if msg.get("type") != "challenge" or msg.get("proto") != NET_PROTO:
        return False
    v = msg.get("variant")
    if v in LAN_VARIANTS:
        return msg.get("host_side") in (1, -1)
    return v in LAN4_VARIANTS and msg.get("seat") in (0, 1, 2, 3) and msg.get("host_seat") in (0, 1, 2, 3) \
        and msg["seat"] != msg["host_seat"]


NAME_MAX = 16
_player_name = None                       # loaded from chess_settings.json the first time it's needed


def clean_name(n):
    return "".join(ch for ch in str(n) if ch.isprintable()).strip()[:NAME_MAX]


def computer_name():
    try:
        return socket.gethostname()[:NAME_MAX] or "Player"
    except OSError:
        return "Player"


def my_name():
    """The name other players see: the one set on the main menu, else this computer's name."""
    global _player_name
    if _player_name is None:
        _player_name = clean_name(load_settings().get("player_name", ""))
    return _player_name or computer_name()


def set_player_name(n):
    global _player_name
    _player_name = clean_name(n)
    save_settings(player_name=_player_name)


ERR = (220, 120, 90)


class Slot:
    """One outgoing challenge (one opponent's IP address)."""

    def __init__(self):
        self.text = ""
        self.peer = None
        self.state = ""            # "" | connecting | waiting | accepted | declined | failed
        self.name = ""
        self.note = ""

    def reset(self, keep_peer=False):
        if self.peer and not keep_peer:
            self.peer.close()
        self.peer, self.state, self.name, self.note = None, "", "", ""


class Lobby:
    """The LAN Play screen: type up to 1 (2-player) or 3 (4 Player) IP addresses and send challenges."""
    name = property(lambda self: my_name())     # the name other players see
    INPUT_X, INPUT_W = 250, 380
    CHALLENGE = pygame.Rect(250, 470, 190, 50)
    CANCEL = pygame.Rect(460, 470, 170, 50)
    START_BOTS = pygame.Rect(650, 470, 250, 50)
    BACK = pygame.Rect(80, 680, 200, 50)
    INBOX = pygame.Rect(300, 680, 240, 50)
    WATCH_INPUT = pygame.Rect(250, 584, 380, 44)
    RANDOM = pygame.Rect(560, 680, 220, 50)
    NETS_BTN = pygame.Rect(W - 80 - 250, 102, 250, 40)
    RATED_BTN = pygame.Rect(W - 80 - 180, 154, 180, 36)
    WATCH_BTN = pygame.Rect(650, 584, 190, 44)

    def __init__(self, app):
        self.app = app
        self.slots = [Slot() for _ in range(3)]
        self.watch = Slot()         # "watch a game": the address of any player in that game
        self.focus = 0
        self.active = False         # challenges are out
        self.c_variant, self.c_teams, self.c_side, self.c_seat = None, False, 1, 0
        self.c_rated = False
        self.status, self.status_color = "", MUTED
        self.connect_q = queue.Queue()

    def say(self, msg, color=MUTED):
        self.status, self.status_color = msg, color

    def four(self):
        return is4(self.c_variant if self.active else self.app.variant)

    def n_slots(self):
        return 3 if self.four() else 1

    def input_rect(self, i):
        return pygame.Rect(self.INPUT_X, 262 + i * 62, self.INPUT_W, 48)

    def seat_of(self, i):
        """Slot i is the seat i+1 places after the host's own seat (so slot 1 is always the ally)."""
        return (self.c_seat + i + 1) % 4

    def slot_label(self, i):
        if not self.four():
            return "Opponent", TEXT
        teams = self.c_teams if self.active else self.app.teams
        ally = " (ally)" if teams and i == 1 else ""
        if not self.active and self.app.side4 == "random":
            return ("Ally" if ally else "Opponent") if teams else "Player %d" % (i + 2), DEAD_COLOR
        seat = self.seat_of(i) if self.active else i + 1
        return PLAYER_NAMES[seat] + ally, PLAYER_COLORS[seat]

    # sending
    def challenge(self):
        if self.active:
            return
        n = self.n_slots()
        used = [i for i in range(n) if self.slots[i].text.strip()]
        if not used:
            self.say("Type an IP address first." if n == 1 else "Type at least one IP address.", ERR)
            return
        addrs = {}
        for i in used:
            if is_browser_code(self.slots[i].text):
                if not (RELAY and RELAY.is_online()):
                    self.say("%s is a player's code - codes work through the online server. Set one in Settings."
                             % self.slots[i].text.strip(), ERR)
                    return
                addrs[i] = ("@" + self.slots[i].text.strip().lower(), 0)
                continue
            try:
                addrs[i] = parse_address(self.slots[i].text)
            except ValueError:
                self.say("Bad address: %s  (use an IP like 192.168.1.20, optionally :port)"
                         % self.slots[i].text.strip(), ERR)
                return
        self.active = True
        self.c_variant = self.app.variant
        self.c_teams = self.app.teams and is4(self.c_variant)
        side = self.app.side if self.app.side != "random" else random.choice(("white", "black"))
        self.c_side = 1 if side == "white" else -1
        self.c_seat = random.randrange(4) if self.app.side4 == "random" else 0
        self.c_rated = rated_wanted() and self.c_variant in RATED_VARIANTS
        for s in self.slots:
            s.reset()
        self.say("Sending challenge%s..." % ("s" if len(used) > 1 else ""))
        for i, (host, port) in addrs.items():
            self.slots[i].state, self.slots[i].note = "connecting", "Connecting..."
            threading.Thread(target=self._connect, args=(i, host, port), daemon=True).start()

    def _connect(self, i, host, port):
        try:
            self.connect_q.put((i, True, open_socket(host, port), (host, port)))
        except OSError as exc:
            self.connect_q.put((i, False, exc, (host, port)))

    def cancel(self, status="Challenge cancelled."):
        for s in self.slots:
            if s.peer:
                s.peer.send({"type": "cancel"})
            s.reset()
        self.active = False
        self.say(status if status else "")

    def challenge_msg(self, i):
        msg = {"type": "challenge", "proto": NET_PROTO, "name": self.name, "variant": self.c_variant}
        if is4(self.c_variant):
            msg.update(seat=self.seat_of(i), host_seat=self.c_seat, teams=self.c_teams)
        else:
            msg["host_side"] = -self.c_side
            if self.c_rated:
                msg.update(rated=True, rating=rating_of(self.c_variant))
        return msg

    # per-frame
    # watching
    def start_watch(self):
        w = self.watch
        if w.state:
            return
        if is_browser_code(w.text):
            if not (RELAY and RELAY.is_online()):
                self.say("That's a player's code - codes work through the online server. Set one in Settings.", ERR)
                return
            host, port = "@" + w.text.strip().lower(), 0
        else:
            try:
                host, port = parse_address(w.text)
            except ValueError:
                host = ""
        if not host:
            self.say("Type the address of a player in the game you want to watch.", ERR)
            return
        w.state = "connecting"
        self.say("Connecting to %s:%d to watch..." % (host, port))
        threading.Thread(target=self._connect, args=("w", host, port), daemon=True).start()

    def stop_watch(self, status=None, color=MUTED):
        self.watch.reset()
        if status is not None:
            self.say(status, color)

    def pump_watch(self):
        w = self.watch
        while w.peer:
            msg = w.peer.get()
            if msg is None:
                break
            t = msg.get("type")
            if t == "spec_start":
                g = make_spectator(self.app.glyphs, msg, w.peer)
                if g is None:
                    self.stop_watch("Couldn't read that game (different game version?)", ERR)
                    return
                w.reset(keep_peer=True)
                self.say("")
                self.app.inbox.decline_all()
                self.app.begin_net_game(g)
                return
            if t == "decline":
                self.stop_watch("Can't watch: %s." % (msg.get("reason") or "declined"), ERR)
            elif t == "_closed":
                self.stop_watch("Can't watch: the connection was closed.", ERR)

    def pump(self):
        while True:
            try:
                i, ok, res, (host, port) = self.connect_q.get_nowait()
            except queue.Empty:
                break
            if i == "w":
                if self.watch.state != "connecting":
                    if ok:
                        res.close()
                elif not ok:
                    short, why = connect_error(res)
                    self.stop_watch("%s: %s (%s)" % (host, short, why), ERR)
                else:
                    res.settimeout(None)
                    self.watch.peer, self.watch.state = Peer(res, (host, port)), "waiting"
                    self.watch.peer.send({"type": "spectate", "proto": NET_PROTO, "name": self.name})
                    self.say("Asking to watch %s's game..." % host)
                continue
            slot = self.slots[i]
            if not self.active or slot.state != "connecting":     # cancelled meanwhile
                if ok:
                    res.close()
                continue
            if not ok:
                short, why = connect_error(res)
                slot.state, slot.note = "failed", short
                self.say("%s: %s (%s)" % (host, short, why), ERR)
                continue
            res.settimeout(None)
            slot.peer, slot.state, slot.note = Peer(res, (host, port)), "waiting", "Waiting for answer..."
            slot.peer.send(self.challenge_msg(i))
        self.pump_watch()
        if not self.active:
            return
        for i, slot in enumerate(self.slots):
            while slot.peer:
                msg = slot.peer.get()
                if msg is None:
                    break
                t = msg.get("type")
                if t == "accept" and slot.state == "waiting":
                    slot.state, slot.name = "accepted", str(msg.get("name") or slot.peer.addr)[:20]
                    r = msg.get("rating")
                    slot.rating = r if isinstance(r, (int, float)) and not isinstance(r, bool) else None
                    slot.note = "Accepted - " + slot.name
                    if not self.four():
                        self.start2(slot)
                        return
                elif t == "decline":
                    reason = msg.get("reason") or "declined"
                    slot.reset()
                    slot.state, slot.note = "declined", "Busy" if reason == "busy" else \
                        ("Left" if reason == "left" else "Declined")
                    if not self.four():
                        self.cancel("Challenge declined (%s)." % ("they are busy" if reason == "busy" else reason))
                        self.status_color = ERR
                        return
                elif t == "_closed":
                    slot.reset()
                    slot.state, slot.note = "failed", "Hung up"
                    if not self.four():
                        self.cancel("The other player hung up.")
                        return
        n = self.n_slots()
        states = [self.slots[i].state for i in range(n) if self.slots[i].state]
        if not self.four():
            if states and all(st == "failed" for st in states):
                self.active = False
            return
        if any(st in ("connecting", "waiting") for st in states):
            return
        acc = states.count("accepted")
        if acc and acc == len(states):
            self.start4()
        elif acc:
            self.say("Not everyone accepted - start with bots in the empty seats, or cancel.")
        else:
            self.cancel("Nobody accepted the challenge.")
            self.status_color = ERR

    def start2(self, slot):
        game = NetGame2P(self.app.glyphs, self.c_variant, self.c_side, slot.peer, slot.name, back_to="lan",
                         opp_rating=getattr(slot, "rating", None) if self.c_rated else None)
        slot.reset(keep_peer=True)
        self.cancel("")
        self.app.begin_net_game(game)

    def start4(self):
        names, peers = [None] * 4, {}
        names[self.c_seat] = self.name
        for i, slot in enumerate(self.slots):
            if slot.state == "accepted" and slot.peer and slot.peer.alive:
                names[self.seat_of(i)], peers[self.seat_of(i)] = slot.name, slot.peer
        for pr in peers.values():
            pr.send({"type": "start", "names": names, "elo": self.app.elo})
        game = NetGame4P(self.app.glyphs, self.c_variant, self.c_teams, self.app.elo, self.c_seat, names, peers=peers)
        for slot in self.slots:
            slot.reset(keep_peer=slot.peer in peers.values())
        self.cancel("")
        self.app.begin_net_game(game)

    def ready_with_bots(self):
        if not (self.active and self.four()):
            return False
        st = [s.state for s in self.slots if s.state]
        return "accepted" in st and not any(x in ("connecting", "waiting") for x in st)

    # input
    def click(self, pos):
        if self.BACK.collidepoint(pos):
            self.cancel("")
            self.stop_watch()
            self.app.state = "online"
            return
        if self.INBOX.collidepoint(pos):
            self.app.state = "challenges"
            return
        if self.RANDOM.collidepoint(pos):
            self.app.state = "random"
            return
        if self.NETS_BTN.collidepoint(pos):
            self.app.internet.set(not self.app.internet.enabled)
            return
        if self.RATED_BTN.collidepoint(pos) and not self.active and not is4(self.app.variant):
            save_settings(rated=not rated_wanted())
            return
        if self.WATCH_INPUT.collidepoint(pos):
            self.focus = "w"
            return
        if self.WATCH_BTN.collidepoint(pos):
            if self.watch.state:
                self.stop_watch("Stopped.")
            else:
                self.focus = "w"
                self.start_watch()
            return
        if self.active:
            if self.CANCEL.collidepoint(pos):
                self.cancel()
            elif self.START_BOTS.collidepoint(pos) and self.ready_with_bots():
                self.start4()
            return
        for i in range(self.n_slots()):
            if self.input_rect(i).collidepoint(pos):
                self.focus = i
        if self.CHALLENGE.collidepoint(pos):
            self.challenge()

    def key(self, e):
        order = ([] if self.active else list(range(self.n_slots()))) + ["w"]
        if self.focus not in order:
            self.focus = order[0]
        if e.key == pygame.K_TAB:
            k = order.index(self.focus) + (-1 if e.mod & pygame.KMOD_SHIFT else 1)
            self.focus = order[k % len(order)]
            return
        watching = self.focus == "w"
        slot = self.watch if watching else self.slots[self.focus]
        if watching and self.watch.state:
            return
        if e.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
            self.start_watch() if watching else self.challenge()
        elif e.key == pygame.K_BACKSPACE:
            slot.text = slot.text[:-1]
        elif e.unicode and e.unicode.isprintable() and not e.unicode.isspace() and len(slot.text) < 40:
            slot.text += e.unicode

    # drawing
    def draw(self, s):
        s.fill(BG)
        text(s, "LAN PLAY", 72, (W // 2, 60), TEXT, center=True)
        inbox = self.app.inbox
        if inbox.listen_error:
            text(s, inbox.listen_error, 24, (80, 112), ERR)
        else:
            text(s, "Your address:  %s   (port %d)" % (inbox.myip, NET_PORT), 30, (80, 112), ACCENT)
        net = self.app.internet
        button(s, self.NETS_BTN, "Other networks: " + ("ON" if net.enabled else "OFF"), net.enabled)
        if net.enabled and net.status:
            text(s, net.status[:118], 18, (80, 140), ACCENT if net.status_ok else ERR)
        elif inbox.other_ips and not inbox.listen_error:
            text(s, "also: " + ", ".join(inbox.other_ips), 19, (80, 140), MUTED)
        v = self.c_variant if self.active else self.app.variant
        if is4(v):
            teams = self.c_teams if self.active else self.app.teams
            color = PLAYER_NAMES[self.c_seat] if self.active else \
                ("Red" if self.app.side4 == "red" else "a random color")
            what = "%s%s, you play %s" % (dict(VARIANTS)[v], " (Teams 2v2)" if teams else "", color)
        else:
            side = {1: "White", -1: "Black"}[self.c_side] if self.active else \
                {"white": "White", "black": "Black", "random": "a random color"}[self.app.side]
            what = "%s, you play %s" % (dict(VARIANTS)[v], side)
        text(s, "Your challenge:  " + what, 26, (80, 160), TEXT)
        if not is4(v):
            rated = self.c_rated if self.active else rated_wanted()
            button(s, self.RATED_BTN, "Rated (%d)" % rating_of(v) if rated else "Unrated", rated,
                   enabled=not self.active)
        text(s, "(change the variant%s in the main menu)" % (", color, teams and bot Elo" if is4(v) else " and side"), 20,
             (80, 188), MUTED)
        text(s, "Opponent's IP address" if not is4(v) else
             "IP addresses of the other players  (leave a seat empty for a bot)", 24, (80, 228), MUTED)
        n = self.n_slots()
        if self.focus != "w":
            self.focus = min(self.focus, n - 1)
        for i in range(n):
            slot, r = self.slots[i], self.input_rect(i)
            label, col = self.slot_label(i)
            if is4(v):
                pygame.draw.circle(s, col, (90, r.centery), 8)
            text(s, label, 26, (106 if is4(v) else 80, r.y + 14), TEXT)
            editing = not self.active and i == self.focus and self.focus != "w"
            pygame.draw.rect(s, (24, 22, 20), r, border_radius=8)
            pygame.draw.rect(s, ACCENT if editing else (68, 64, 60), r, 2, border_radius=8)
            caret = "|" if editing and int(time.time() * 2) % 2 else ""
            if slot.text or self.active:
                text(s, slot.text + caret, 30, (r.x + 12, r.y + 13))
            else:
                text(s, ("e.g. 192.168.1.20" if i == 0 else "(bot)" if is4(v) else "") + caret, 30,
                     (r.x + 12, r.y + 13), (100, 96, 90))
            if self.active and slot.note:
                col = ACCENT if slot.state == "accepted" else ERR if slot.state in ("declined", "failed") else MUTED
                text(s, slot.note, 22, (r.right + 16, r.y + 15), col)
            elif self.active and is4(v) and not slot.state:
                text(s, "Bot", 22, (r.right + 16, r.y + 15), MUTED)
        button(s, self.CHALLENGE, "Challenge", enabled=not self.active)
        if self.active:
            button(s, self.CANCEL, "Cancel")
        if self.ready_with_bots():
            button(s, self.START_BOTS, "Start with bots")
        if self.status:
            text(s, self.status, 24, (W // 2, 552), self.status_color, center=True)
        # watch a friend's game
        w, r = self.watch, self.WATCH_INPUT
        text(s, "Watch a game", 26, (80, r.y + 12), TEXT)
        editing = self.focus == "w" and not w.state
        pygame.draw.rect(s, (24, 22, 20), r, border_radius=8)
        pygame.draw.rect(s, ACCENT if editing else (68, 64, 60), r, 2, border_radius=8)
        caret = "|" if editing and int(time.time() * 2) % 2 else ""
        if w.text or editing:
            text(s, w.text + caret, 30, (r.x + 12, r.y + 11))
        else:
            text(s, "a player's address", 30, (r.x + 12, r.y + 11), (100, 96, 90))
        button(s, self.WATCH_BTN, "Stop" if w.state else "Watch")
        text(s, "Everyone needs this game, on the same network (or turn on Other networks). If nobody can reach "
             "you, allow Python / TCP port %d through your firewall." % NET_PORT, 18, (W // 2, 646), MUTED, center=True)
        button(s, self.BACK, "Back")
        inbox.draw_button(s, self.INBOX)
        button(s, self.RANDOM, "Random match", self.app.random.mode is not None)


class Inbox:
    """Listens for challenges all the time and collects them for the Challenges screen."""
    name = property(lambda self: my_name())     # the name other players see
    MAX = 6
    ROW_Y, ROW_H = 165, 74
    BACK = pygame.Rect(80, 680, 200, 50)
    LAN = pygame.Rect(300, 680, 200, 50)
    HANDSHAKE_TIMEOUT = 10.0

    def __init__(self, app):
        self.app = app
        self.listener, self.listen_error = None, None
        self.entries = []           # {"peer", "msg" (None until the challenge arrives), "since"}
        self.joined = None          # a 4 Player challenge we accepted: waiting for the host to start
        self.toast = None
        self.myip = local_ip()
        self.other_ips = []
        self.unseen = 0

    def open(self):
        self.myip = local_ip()
        self.other_ips = [ip for ip in all_local_ips() if ip != self.myip][:3]
        if self.listener is None:
            try:
                self.listener = Listener()
                self.listen_error = None
            except OSError as exc:
                self.listen_error = "Can't receive challenges: port %d is in use (%s)" % (NET_PORT,
                                                                                          exc.strerror or exc)

    def ready(self):
        return [e for e in self.entries if e["msg"]]

    def remove(self, e, send=None):
        if send:
            e["peer"].send(send)
        e["peer"].close()
        if e in self.entries:
            self.entries.remove(e)
        if e is self.joined:
            self.joined = None

    def decline_all(self, keep=None):
        for e in list(self.entries):
            if e is not keep:
                self.remove(e, {"type": "decline", "reason": "busy"})

    def busy(self):
        a = self.app
        if a.tclient or (a.td and a.td.phase != "setup"):
            return True
        return a.state == "game" and isinstance(a.game, (NetGame2P, NetGame4P, SpecGame2P, SpecGame4P))

    def spectate(self, e, msg):
        """Someone wants to watch the LAN game we are playing."""
        g = self.app.game if self.app.state == "game" else None
        who = str(msg.get("name") or e["peer"].addr)[:20]
        if msg.get("proto") != NET_PROTO:
            self.remove(e, {"type": "decline", "reason": "different game version"})
        elif not isinstance(g, (NetGame2P, NetGame4P)):
            self.remove(e, {"type": "decline", "reason": "they aren't playing a LAN game right now"})
        elif len(g.specs) >= g.MAX_SPECS:
            self.remove(e, {"type": "decline", "reason": "too many spectators"})
        else:
            self.entries.remove(e)                  # the game owns this connection now
            g.add_spectator(e["peer"], who)
            self.toast = ("%s is watching your game" % who, time.time() + 4)

    def t_join(self, e, msg):
        """A browser player wants a seat in the tournament we are organizing."""
        td = self.app.td
        if msg.get("proto") != NET_PROTO:
            self.remove(e, {"type": "decline", "reason": "different game version"})
        elif not td or td.phase != "inviting":
            self.remove(e, {"type": "decline", "reason": "no tournament there is waiting for players"})
        elif td.add_joiner(e["peer"], msg) is None:
            self.remove(e, {"type": "decline", "reason": "the tournament is full"})
        else:
            self.entries.remove(e)                  # the tournament owns this connection now
            self.toast = ("%s joined your tournament" % str(msg.get("name") or e["peer"].addr)[:20], time.time() + 4)

    def pump(self):
        if self.listener:
            while True:
                got = self.listener.get()
                if got is None:
                    break
                sock, addr = got
                if not self.app.internet.allows(addr[0]):     # "Other networks" is off: local network only
                    try:
                        sock.close()
                    except OSError:
                        pass
                    continue
                p = Peer(sock, addr)
                if len(self.entries) >= self.MAX + 4:
                    p.send({"type": "decline", "reason": "busy"})
                    p.close()
                else:
                    self.entries.append({"peer": p, "msg": None, "since": time.time()})
        while RELAY is not None:                             # players who reached us through the server
            try:
                chan, addr = RELAY.incoming.get_nowait()
            except queue.Empty:
                break
            p = Peer(chan, addr)
            if len(self.entries) >= self.MAX + 4:
                p.send({"type": "decline", "reason": "busy"})
                p.close()
            else:
                self.entries.append({"peer": p, "msg": None, "since": time.time()})
        for e in list(self.entries):
            while e in self.entries:
                msg = e["peer"].get()
                if msg is None:
                    break
                t = msg.get("type")
                if e["msg"] is None:
                    if t == "spectate":
                        self.spectate(e, msg)
                    elif t == "t_join":
                        self.t_join(e, msg)
                    elif t in ("challenge", "t_invite") and (self.busy() or len(self.ready()) >= self.MAX):
                        self.remove(e, {"type": "decline", "reason": "busy"})
                    elif t == "t_invite" and valid_tinvite(msg):
                        e["msg"] = msg
                        who = str(msg.get("name") or e["peer"].addr)[:20]
                        self.toast = ("Tournament invite from %s - see Challenges" % who, time.time() + 6)
                        self.unseen += 1
                    elif t == "t_invite":
                        self.remove(e, {"type": "decline", "reason": "different game version"})
                    elif t == "challenge" and valid_challenge(msg):
                        e["msg"] = msg
                        who = str(msg.get("name") or e["peer"].addr)[:20]
                        self.toast = ("Challenge from %s - see Challenges" % who, time.time() + 6)
                        self.unseen += 1
                    elif t == "challenge":
                        self.remove(e, {"type": "decline", "reason": "different game version"})
                    elif t == "_closed":
                        self.remove(e)
                elif t in ("_closed", "cancel", "t_end"):
                    if e is self.joined:
                        self.toast = ("The host cancelled the 4 Player game", time.time() + 5)
                    self.remove(e)
                elif t == "start" and e is self.joined:
                    self.start4(e, msg)
                    return
            if e in self.entries and e["msg"] is None and time.time() - e["since"] > self.HANDSHAKE_TIMEOUT:
                self.remove(e)

    def accept(self, e):
        m = e["msg"]
        if m.get("type") == "t_invite":
            e["peer"].send({"type": "t_accept", "name": self.name})
            self.entries.remove(e)
            self.decline_all()
            self.app.tclient = TournamentClient(self.app, e["peer"], m)
            self.app.state = "tournament"
            return
        r = m.get("rating")
        rated = not is4(m["variant"]) and m.get("rated") is True and isinstance(r, (int, float)) and \
            not isinstance(r, bool)
        e["peer"].send({"type": "accept", "name": self.name, "rating": rating_of(m["variant"])} if rated else
                       {"type": "accept", "name": self.name})
        who = str(m.get("name") or e["peer"].addr)[:20]
        if is4(m["variant"]):
            self.joined = e
            return
        self.entries.remove(e)
        self.decline_all()
        self.app.begin_net_game(NetGame2P(self.app.glyphs, m["variant"], m["host_side"], e["peer"], who,
                                          back_to="challenges", opp_rating=r if rated else None))

    def start4(self, e, msg):
        m, names = e["msg"], msg.get("names")
        if not (isinstance(names, list) and len(names) == 4):
            self.remove(e)
            return
        self.entries.remove(e)
        self.joined = None
        self.decline_all()
        self.app.begin_net_game(NetGame4P(self.app.glyphs, m["variant"], bool(m.get("teams")),
                                          int(msg.get("elo", 900)), m["seat"], names, host=e["peer"]))

    # screen
    def rows(self):
        out = []
        for n, e in enumerate(self.ready()):
            y = self.ROW_Y + n * self.ROW_H
            out.append((e, pygame.Rect(80, y, 840, self.ROW_H - 8),
                        pygame.Rect(630, y + 12, 130, 42), pygame.Rect(775, y + 12, 130, 42)))
        return out

    def click(self, pos):
        if self.BACK.collidepoint(pos):
            self.app.state = "online"
            return
        if self.LAN.collidepoint(pos):
            self.app.open_lobby()
            return
        for e, _, acc, dec in self.rows():
            if e is self.joined:
                if dec.collidepoint(pos):
                    self.remove(e, {"type": "decline", "reason": "left"})
            elif acc.collidepoint(pos) and not self.joined:
                self.accept(e)
                return
            elif dec.collidepoint(pos):
                self.remove(e, {"type": "decline", "reason": "declined"})

    def draw(self, s):
        s.fill(BG)
        text(s, "CHALLENGES", 72, (W // 2, 60), TEXT, center=True)
        if self.listen_error:
            text(s, self.listen_error, 24, (80, 112), ERR)
        else:
            text(s, "Others can challenge you at  %s   (port %d)" % (self.myip, NET_PORT), 28, (80, 112), ACCENT)
            net = self.app.internet
            if net.enabled and net.status:
                text(s, net.status[:118], 18, (80, 140), ACCENT if net.status_ok else ERR)
            elif self.other_ips:
                text(s, "If that doesn't work, try: " + ", ".join(self.other_ips), 20, (80, 140), MUTED)
        self.unseen = 0
        rows = self.rows()
        if not rows:
            text(s, "No challenges yet.", 34, (W // 2, 300), MUTED, center=True)
            text(s, "Challenges sent to you will show up here, even while you play a bot.", 24, (W // 2, 340),
                 MUTED, center=True)
        for e, r, acc, dec in rows:
            m = e["msg"]
            joined = e is self.joined
            pygame.draw.rect(s, (24, 22, 20), r, border_radius=10)
            pygame.draw.rect(s, ACCENT if joined else (68, 64, 60), r, 2, border_radius=10)
            text(s, "%s  (%s)" % (str(m.get("name") or "Someone")[:20], e["peer"].addr), 28, (r.x + 16, r.y + 10))
            text(s, describe_tinvite(m) if m.get("type") == "t_invite" else describe_challenge(m), 22,
                 (r.x + 16, r.y + 40), MUTED)
            if joined:
                text(s, "Joined - waiting for the host...", 22, (acc.right - 6, acc.y + 12), ACCENT, right=True)
                button(s, dec, "Leave")
            else:
                button(s, acc, "Accept", enabled=not self.joined)
                button(s, dec, "Decline")
        button(s, self.BACK, "Back")
        button(s, self.LAN, "LAN Play")

    def draw_button(self, s, rect):
        n = len(self.ready())
        button(s, rect, "Challenges (%d)" % n if n else "Challenges", selected=n > 0)

    def draw_toast(self, s, cx=WIN_W // 2):
        if not self.toast or time.time() > self.toast[1]:
            n = len(self.ready())
            if self.unseen and n:              # stays in the top margin until the Challenges screen is opened
                text(s, "%d new challenge%s - open Challenges from the menu" % (n, "s" if n > 1 else ""), 18,
                     (22, 3), ACCENT)
            return
        img = font(26).render(self.toast[0], True, TEXT)
        box = img.get_rect(midtop=(cx, 8)).inflate(32, 18)
        pygame.draw.rect(s, (24, 22, 20), box, border_radius=10)
        pygame.draw.rect(s, ACCENT, box, 2, border_radius=10)
        s.blit(img, img.get_rect(center=box.center))


# ----------------------------------------------------------------------------
# Tournaments: single elimination, up to 4 rounds, run entirely on the organizer's computer
# ----------------------------------------------------------------------------
# Every player keeps ONE connection to the organizer.  Matches are played on the organizer's machine
# (Relay2P for 2-player games, a screen-less NetGame4P hub for 4 Player), and each player's game or
# spectator view talks to it through a numbered "channel" on that connection:
#   {"type": "g", "c": channel, "d": <normal LAN game message>}    {"type": "g_close", "c": channel}
# Control messages: t_invite / t_accept / t_state / t_match / t_watch / t_watching / t_end.
T_MAX_ROUNDS = 4
T_SWITCH_DELAY = 5.0        # seconds between the last result of a round and the next round starting


def t_layout(variant, teams):
    """(players per match, players who advance from each match, max rounds)."""
    if not is4(variant):
        return 2, 1, 4
    if teams:
        return 4, 2, 4                  # the winning pair moves on together
    return 4, 1, 2                      # free-for-all: 3 rounds would need 64 players


def t_round_sizes(variant, teams, rounds):
    """Number of players in each round."""
    k, adv, _ = t_layout(variant, teams)
    sizes = [k]
    for _ in range(rounds - 1):
        sizes.insert(0, sizes[0] * k // adv)
    return sizes


def _copy(msg):
    return json.loads(json.dumps(msg))


class PipeEnd:
    """In-process stand-in for a Peer (the organizer's own game talking to a match on the same computer)."""
    addr = "this computer"

    def __init__(self):
        self.q, self.other, self.closed = deque(), None, False

    @property
    def alive(self):
        return not self.closed

    def send(self, msg):
        if not self.closed and self.other and not self.other.closed:
            self.other.q.append(_copy(msg))

    def get(self):
        return self.q.popleft() if self.q else None

    def close(self):
        if not self.closed:
            self.closed = True
            if self.other and not self.other.closed:
                self.other.closed = True
                self.other.q.append({"type": "_closed"})


def pipe_pair():
    a, b = PipeEnd(), PipeEnd()
    a.other, b.other = b, a
    return a, b


class VirtualPeer:
    """One channel multiplexed over a real Peer connection; looks like a Peer to the games."""

    def __init__(self, conn, cid):
        self.conn, self.cid, self.addr = conn, cid, conn.addr
        self.q, self.closed = deque(), False

    @property
    def alive(self):
        return not self.closed and self.conn.alive

    def send(self, msg):
        if self.alive:
            self.conn.send({"type": "g", "c": self.cid, "d": msg})

    def get(self):
        return self.q.popleft() if self.q else None

    def feed(self, msg):
        if msg.get("type") == "_closed":
            if self.closed:
                return
            self.closed = True
        self.q.append(msg)

    def close(self):
        if not self.closed:
            self.closed = True
            if self.conn.alive:
                self.conn.send({"type": "g_close", "c": self.cid})


def route_channel_msg(routes, msg):
    """Deliver a g / g_close message to its channel.  Returns True if it was one."""
    t = msg.get("type")
    if t == "g":
        vp = routes.get(msg.get("c"))
        if vp and isinstance(msg.get("d"), dict):
            vp.feed(msg["d"])
        return True
    if t == "g_close":
        vp = routes.get(msg.get("c"))
        if vp:
            vp.feed({"type": "_closed"})
        return True
    return False


def build_client_game(glyphs, info, peer):
    """The game screen for a tournament match (used by remote players and by the organizer)."""
    if info["kind"] == 2:
        g = NetGame2P(glyphs, info["variant"], int(info["side"]), peer, str(info.get("opp") or "?")[:20],
                      back_to="tournament")
    else:
        g = NetGame4P(glyphs, info["variant"], bool(info.get("teams")), int(info.get("elo", 900)), int(info["seat"]),
                      list(info["names"]), host=peer)
        g.back_to = "tournament"
    g.tournament = True
    g.HINT = "Tournament match over - Menu goes back to the bracket"
    return g


class Relay2P:
    """A 2-player tournament match run by the organizer.  Humans connect to it exactly as they would to a LAN
    opponent (it forwards each side's moves to the other); bot sides are played here."""
    MAX_PLIES = 400
    MAX_REPLAYS = 3                        # drawn games replayed (colors swapped) before a coin toss decides
    REPLAY_DELAY = 3.0                     # seconds to show the draw before the replay starts
    BOT_DELAY, BOT_DELAY_ALL_BOTS = 0.3, 0.75      # seconds; all-bot games are paced so spectators can follow

    def __init__(self, td, match, white, black):
        self.td, self.match, self.variant = td, match, td.v
        self.board = Board({"military": "military", "army": "army", "fullarmy": "fullarmy"}.get(td.v, "normal"))
        self.legal = self.board.legal()
        self.players = {1: white, -1: black}
        self.ends = {1: None, -1: None}
        self.blitz = td.v == "blitz"
        self.clock = {1: 180.0, -1: 180.0}
        self.tick = time.time()
        self.events, self.specs = [], []
        self.result, self.winner, self.bot = None, None, None
        self.replays, self.replay_at = 0, None

    def name(self, s):
        return self.players[s].label()

    def color(self, s):
        return "White" if s == 1 else "Black"

    def start(self):
        for s in (1, -1):
            if self.players[s].is_human():
                self.ends[s] = self.td.join(self.players[s], {"kind": 2, "variant": self.variant, "side": s,
                                                              "opp": self.name(-s)})

    def forward(self, s, msg):
        if self.ends[s]:
            self.ends[s].send(msg)

    # spectators
    def spec_info(self):
        return {"kind": 2, "variant": self.variant, "white": self.name(1), "black": self.name(-1),
                "clock": {"1": round(self.clock[1], 2), "-1": round(self.clock[-1], 2)}}

    def add_spectator(self, end, name):
        end.send({"type": "spec_start", "info": self.spec_info(), "events": self.events, "result": self.result})
        self.specs.append(end)

    def spec_send(self, msg):
        for e in self.specs:
            e.send(msg)

    def spec_pump(self):
        for e in list(self.specs):
            while True:
                m = e.get()
                if m is None or m.get("type") == "_closed":
                    break
            if not e.alive:
                self.specs.remove(e)

    # game
    def apply(self, mv):
        b = self.board
        mover = b.turn
        b.make(mv)
        b.history.append(b.key())
        self.legal = b.legal()
        ev = ["m", list(mv), {"1": round(self.clock[1], 2), "-1": round(self.clock[-1], 2)}]
        self.events.append(ev)
        self.spec_send({"type": "spec", "ev": ev})
        if not self.legal:
            if b.in_check():
                self.finish(mover, "Checkmate")
            else:
                self.draw("stalemate")
        elif b.halfmove >= 100:
            self.draw("50-move rule")
        elif b.history.count(b.key()) >= 3:
            self.draw("repetition")
        elif not b.military and b.insufficient():
            self.draw("insufficient material")
        elif len(self.events) >= self.MAX_PLIES:              # very long game: decide on material
            sc = b.evaluate()
            if sc == 0:
                self.draw("move limit")
            else:
                self.finish(1 if sc > 0 else -1, "On material")

    def draw(self, why):
        """Any draw (stalemate, repetition, 50-move rule, insufficient material, even at the move limit) is
        replayed with colors swapped, so nobody goes through on a draw; a coin toss after MAX_REPLAYS."""
        if self.replays >= self.MAX_REPLAYS:
            self.finish(random.choice((1, -1)), "Drawn %d times, coin toss" % (self.replays + 1))
            return
        self.result = "Draw (%s) - replaying with colors swapped" % why
        self.replay_at = time.time() + self.REPLAY_DELAY
        self.spec_send({"type": "spec", "ev": ["end", self.result]})
        for s in (1, -1):                  # e.g. the move limit: the players' boards can't tell on their own
            self.forward(s, {"type": "over", "text": self.result})
        self.td.replay_pending(self.match, "%s vs %s: draw (%s) - replaying with colors swapped" %
                               (self.name(1), self.name(-1), why))

    def replay(self):
        """The rematch after a draw: same match, colors swapped; watchers follow along."""
        new = Relay2P(self.td, self.match, self.players[-1], self.players[1])
        new.replays = self.replays + 1
        new.start()
        for e in self.specs:
            if e.alive:
                new.add_spectator(e, "")
        self.specs = []
        return new

    def finish(self, winner, why):
        if self.result:
            return
        self.winner = winner
        self.result = "%s - %s wins" % (why, self.color(winner))
        self.spec_send({"type": "spec", "ev": ["end", self.result]})
        for s in (1, -1):                  # the players' own boards may not know (move limit, a silent clock...)
            self.forward(s, {"type": "over", "text": self.result})
        self.td.match_done(self.match, [self.players[winner].slot], self.result)

    def on_msg(self, s, msg):
        t = msg.get("type")
        if t == "move":
            if self.result or self.board.turn != s:
                return
            try:
                mv = tuple(int(x) for x in msg["m"])
            except (KeyError, TypeError, ValueError):
                return
            if not move_ok(mv, self.legal, PROMO_KIND, 4):
                return
            if isinstance(msg.get("clock"), (int, float)):
                self.clock[s] = float(msg["clock"])
            self.forward(-s, msg)
            self.apply(mv)
        elif t in ("resign", "timeout", "_closed"):
            if not self.result:
                self.forward(-s, {"type": "timeout" if t == "timeout" else "resign"})
                self.finish(-s, "%s %s" % (self.color(s), {"resign": "resigned", "timeout": "ran out of time",
                                                           "_closed": "left"}[t]))
        elif t == "chat":
            text_ = clean_chat(msg.get("text", ""))
            if text_:
                self.forward(-s, {"type": "chat", "text": text_})
                self.spec_send({"type": "spec_chat", "who": self.name(s)[:12], "text": text_, "color": list(OPP_COLOR)})

    def pump(self):
        now = time.time()
        dt, self.tick = now - self.tick, now
        for s in (1, -1):
            e = self.ends[s]
            while e:
                msg = e.get()
                if msg is None:
                    break
                self.on_msg(s, msg)
        self.spec_pump()
        if self.result:
            return
        turn = self.board.turn
        if self.blitz:
            self.clock[turn] -= dt
            if self.clock[turn] < -(NetGame2P.FLAG_GRACE + 1):      # that player's client never reported it
                self.forward(-turn, {"type": "timeout"})
                self.finish(-turn, "%s ran out of time" % self.color(turn))
                return
        if self.ends[turn] is not None or self.players[turn].is_human():
            return                                            # waiting for a human
        if self.bot is None:
            b, elo = self.board.copy(), self.td.elo
            both_bots = self.ends[-turn] is None
            tl = min(level(LEVELS, elo)[3], 0.4) if both_bots else level(LEVELS, elo)[3]
            job = {"done": False, "move": None, "t0": now, "delay": self.BOT_DELAY_ALL_BOTS if both_bots else self.BOT_DELAY}

            def work():
                try:
                    job["move"] = choose_move(b, elo, tl)
                except Exception:
                    job["move"] = None
                job["done"] = True
            threading.Thread(target=work, daemon=True).start()
            self.bot = job
        elif self.bot["done"] and now - self.bot["t0"] > self.bot["delay"]:
            mv, self.bot = self.bot["move"], None
            if mv not in self.legal:
                mv = random.choice(self.legal)
            if self.blitz:
                self.clock[turn] += 2
            self.forward(-turn, {"type": "move", "m": list(mv), "clock": round(self.clock[turn], 2)})
            self.apply(mv)


def hub_winners(hub):
    """Who advances from a finished 4 Player match (seats).  Ties are settled by a coin toss."""
    b = hub.b
    if hub.teams:
        a, c = b.score[0] + b.score[2], b.score[1] + b.score[3]
        out0, out1 = not (b.alive[0] or b.alive[2]), not (b.alive[1] or b.alive[3])
        if out1 != out0:
            t = 0 if out1 else 1
        elif a != c:
            t = 0 if a > c else 1
        else:
            t = random.choice((0, 1))
        return [t, t + 2]
    top = max(b.score)
    return [random.choice([i for i in range(4) if b.score[i] == top])]


class TPlayer:
    def __init__(self, slot, kind, name, conn=None):
        self.slot, self.kind, self.name, self.conn = slot, kind, name, conn    # kind: you | remote | bot
        self.routes = {}                  # remote: channel id -> VirtualPeer
        self.watch_end = None             # the spectator channel this player is using, if any
        self.gone = False

    def is_human(self):
        return self.kind == "you" or (self.kind == "remote" and not self.gone)

    def label(self):
        if self.kind == "bot":
            return self.name
        return self.name + (" (left)" if self.gone else "")


class TMatch:
    def __init__(self, mid, rnd, slots):
        self.id, self.round, self.slots = mid, rnd, slots
        self.status, self.winners, self.note, self.server = "live", [], "", None
        self.seat_slot = None             # 4 Player: seat -> bracket slot


class TournamentDirector:
    """The organizer's side: invites players, builds the bracket, runs every match, streams spectators."""
    COLS, ROWS = 4, 8
    SLOT_W, SLOT_H = 200, 34

    def __init__(self, app):
        self.app = app
        self.phase = "setup"              # setup | inviting | running | done
        self.rounds = 2
        self.texts = [""] * 32
        self.me_playing = True
        self.focus = 1
        self.status, self.status_color = "", MUTED
        self.invites = {}                 # slot -> {"state", "peer", "name", "note"}
        self.connect_q = queue.Queue()
        self.players, self.matches = [], []
        self.me = TPlayer(None, "you", my_name())
        self.cid = 0
        self.round_done_at = None
        self.champions = None
        self.cur_round = -1
        self.dirty = False
        self.chat = TournamentChat(lambda msg: self.post_chat(self.me, msg))

    # ---- setup -------------------------------------------------------------
    def teams(self):
        return self.app.teams and is4(self.app.variant)

    def max_rounds(self):
        return t_layout(self.app.variant, self.teams())[2]

    def n_players(self):
        self.rounds = max(1, min(self.rounds, self.max_rounds()))
        return t_round_sizes(self.app.variant, self.teams(), self.rounds)[0]

    def say(self, msg, color=MUTED):
        self.status, self.status_color = msg, color

    def slot_rect(self, i):
        return pygame.Rect(80 + (i // self.ROWS) * 215, 220 + (i % self.ROWS) * 40, self.SLOT_W, self.SLOT_H)

    ROUND_BTNS = [pygame.Rect(200 + n * 70, 128, 60, 36) for n in range(4)]
    ME_BTN = pygame.Rect(520, 128, 190, 36)
    SHUFFLE = pygame.Rect(730, 128, 170, 36)
    INVITE = pygame.Rect(250, 560, 230, 50)
    START = pygame.Rect(500, 560, 250, 50)
    CANCEL = pygame.Rect(770, 560, 130, 50)
    BACK = pygame.Rect(80, 680, 200, 50)

    def begin_invites(self):
        self.me.name = my_name()
        n = self.n_players()
        self.v, self.tm, self.elo = self.app.variant, self.teams(), self.app.elo
        self.invites = {}
        for i in range(n):
            if self.me_playing and i == 0:
                continue
            txt = self.texts[i].strip()
            if not txt:
                continue
            if is_browser_code(txt):
                if not (RELAY and RELAY.is_online()):
                    self.say("Slot %d: '%s' is a player's code - codes work through the online server (Settings)"
                             % (i + 1, txt), ERR)
                    return
                host, port = "@" + txt.lower(), 0
            else:
                try:
                    host, port = parse_address(txt)
                except ValueError:
                    self.say("Slot %d: bad address '%s'" % (i + 1, txt), ERR)
                    return
            self.invites[i] = {"state": "connecting", "peer": None, "name": "", "note": "Connecting..."}
            threading.Thread(target=self._connect, args=(i, host, port), daemon=True).start()
        self.phase = "inviting"
        self.say("Sending invitations..." if self.invites else self.open_note())

    def _connect(self, i, host, port):
        try:
            self.connect_q.put((i, True, open_socket(host, port)))
        except OSError as exc:
            self.connect_q.put((i, False, exc))

    def cancel_invites(self):
        for inv in self.invites.values():
            if inv["peer"]:
                inv["peer"].send({"type": "t_end", "reason": "The organizer cancelled the tournament"})
                inv["peer"].close()
        self.invites = {}
        self.phase = "setup"
        self.say("Cancelled.")

    def pending(self):
        return any(inv["state"] in ("connecting", "waiting") for inv in self.invites.values())

    def pump_invites(self):
        while True:
            try:
                i, ok, res = self.connect_q.get_nowait()
            except queue.Empty:
                break
            inv = self.invites.get(i)
            if not inv or inv["state"] != "connecting":
                if ok:
                    res.close()
                continue
            if not ok:
                inv["state"], inv["note"] = "failed", connect_error(res)[0]
                continue
            res.settimeout(None)
            inv["peer"], inv["state"], inv["note"] = Peer(res, res.getpeername()), "waiting", "Waiting..."
            inv["peer"].send({"type": "t_invite", "proto": NET_PROTO, "name": self.me.name, "variant": self.v,
                              "teams": self.tm, "rounds": self.rounds, "slot": i, "players": self.n_players()})
        for i, inv in self.invites.items():
            p = inv["peer"]
            while p and inv["state"] in ("waiting", "accepted"):
                msg = p.get()
                if msg is None:
                    break
                t = msg.get("type")
                if t == "t_chat" and inv["state"] == "accepted":
                    self.post_chat(i, msg.get("text", ""), name=inv["name"])
                    continue
                if t == "t_accept" and inv["state"] == "waiting":
                    inv["state"], inv["name"] = "accepted", str(msg.get("name") or p.addr)[:16]
                    inv["note"] = "Joined - " + inv["name"]
                    self.push_preview()
                elif t in ("decline", "_closed"):
                    inv["state"], inv["note"] = "declined", "Left" if t == "_closed" else \
                        ("Busy" if msg.get("reason") == "busy" else "Declined")
                    p.close()
                    inv["peer"] = None
        if self.phase == "inviting" and not self.pending():
            if all(inv["state"] == "accepted" for inv in self.invites.values()) and not self.free_slots():
                self.start()
            elif self.invites and self.status.startswith("Sending"):
                self.say(self.open_note())

    def open_note(self):
        return "Empty seats can be joined from the browser version (Join a tournament, your address) - " \
               "or press Start and bots fill them." if self.free_slots() else ""

    def free_slots(self):
        """Seats nobody was invited to: a browser player can take one with t_join."""
        return [i for i in range(self.n_players()) if not (self.me_playing and i == 0) and i not in self.invites]

    def push_preview(self):
        st = self.preview_state()
        for inv in self.invites.values():
            if inv["state"] == "accepted" and inv["peer"]:
                inv["peer"].send({"type": "t_state", "state": st})

    def add_joiner(self, peer, msg):
        """A browser player asked to join: give them the first empty seat.  Returns the seat or None."""
        free = self.free_slots()
        if self.phase != "inviting" or not free:
            return None
        i, name = free[0], clean_name(str(msg.get("name") or peer.addr)) or peer.addr
        self.invites[i] = {"state": "accepted", "peer": peer, "name": name[:16], "note": "Joined - " + name[:16]}
        peer.send({"type": "t_joined", "proto": NET_PROTO, "name": self.me.name, "variant": self.v, "teams": self.tm,
                   "rounds": self.rounds, "slot": i, "players": self.n_players()})
        self.push_preview()
        self.note("%s joined" % name[:16])
        if not self.pending() and not self.free_slots():
            self.start()
        else:
            self.say(self.open_note())
        return i

    def preview_state(self):
        names = []
        for i in range(self.n_players()):
            inv = self.invites.get(i)
            if self.me_playing and i == 0:
                names.append(self.me.name)
            elif inv and inv["state"] == "accepted":
                names.append(inv["name"])
            elif inv and inv["state"] in ("connecting", "waiting"):
                names.append("(invited)")
            else:
                names.append("Bot %d" % (i + 1))
        return {"variant": self.v, "teams": self.tm, "rounds": self.rounds, "names": names, "matches": [],
                "champions": None, "phase": "waiting"}

    # ---- running -----------------------------------------------------------
    def start(self):
        self.players = []
        for i in range(self.n_players()):
            inv = self.invites.get(i)
            if self.me_playing and i == 0:
                self.me.slot = 0
                self.players.append(self.me)
            elif inv and inv["state"] == "accepted" and inv["peer"] and inv["peer"].alive:
                self.players.append(TPlayer(i, "remote", inv["name"], inv["peer"]))
            else:
                if inv and inv["peer"]:
                    inv["peer"].close()
                self.players.append(TPlayer(i, "bot", "Bot %d" % (i + 1)))
        if not self.me_playing:
            self.me.slot = None
        self.invites = {}
        self.phase = "running"
        self.say("")
        self.app.state = "tournament"         # (the organizer's own match, if any, takes over the screen)
        self.start_round(0)

    def remotes(self):
        return [p for p in self.players if p.kind == "remote" and not p.gone]

    def chat_peers(self):
        """(sender key, connection) for everyone who should get tournament chat right now."""
        if self.phase == "inviting":
            return [(i, inv["peer"]) for i, inv in self.invites.items() if inv["state"] == "accepted" and inv["peer"]]
        return [(p, p.conn) for p in self.remotes()]

    def post_chat(self, sender, msg, name=None):
        """sender: self.me (the organizer typed it), a TPlayer / invite slot (relayed), or None (system note)."""
        msg = clean_chat(msg)
        if not msg:
            return
        if name is None and sender is not None and sender is not self.me:
            name = sender.label() if isinstance(sender, TPlayer) else str(sender)
        if sender is self.me:
            name = self.me.name
        elif sender is not None or name is None:
            self.chat.receive(name, msg, self.app.state == "tournament")
        for key, conn in self.chat_peers():
            if key is not sender and key != sender:
                conn.send({"type": "t_chat", "who": name, "text": msg})

    def note(self, msg):
        self.post_chat(None, msg)

    def next_cid(self):
        self.cid += 1
        return self.cid

    def stop_watch(self, p):
        if p.watch_end:
            p.watch_end.close()
            p.watch_end = None

    def join(self, p, info):
        """Put player p into a match: returns the match server's end of their channel."""
        self.stop_watch(p)
        if p.kind == "you":
            a, b = pipe_pair()
            self.app.switch_game(build_client_game(self.app.glyphs, info, b))
            return a
        cid = self.next_cid()
        vp = VirtualPeer(p.conn, cid)
        p.routes[cid] = vp
        msg = dict(info)
        msg.update(type="t_match", c=cid)
        p.conn.send(msg)
        return vp

    def watch(self, p, mid):
        m = self.matches[mid] if isinstance(mid, int) and 0 <= mid < len(self.matches) else None
        if not m or m.status != "live":
            return
        if p.is_human() and p.slot is not None and any(x.status == "live" and p.slot in x.slots for x in self.matches):
            return                           # you're playing right now

        self.stop_watch(p)
        if p.kind == "you":
            a, b = pipe_pair()
            m.server.add_spectator(a, p.name)
            g = make_spectator(self.app.glyphs, b.get(), b)
            if g:
                g.back_to = "tournament"
                p.watch_end = a
                self.app.switch_game(g)
            return
        cid = self.next_cid()
        vp = VirtualPeer(p.conn, cid)
        p.routes[cid] = vp
        p.conn.send({"type": "t_watching", "c": cid})
        m.server.add_spectator(vp, p.label())
        p.watch_end = vp

    def start_round(self, r):
        k, adv, _ = t_layout(self.v, self.tm)
        if r == 0:
            entrants = list(range(len(self.players)))
        else:
            entrants = [s for m in self.matches if m.round == r - 1 for s in m.winners]
        self.cur_round, self.round_done_at = r, None
        self.note("Final started" if r == self.rounds - 1 else "Round %d started" % (r + 1))
        for j in range(0, len(entrants), k):
            m = TMatch(len(self.matches), r, entrants[j:j + k])
            self.matches.append(m)
            self.start_match(m)
        self.dirty = True

    def start_match(self, m):
        ps = [self.players[s] for s in m.slots]
        if len(ps) == 2:
            if random.random() < 0.5:
                ps.reverse()
            m.server = Relay2P(self, m, ps[0], ps[1])
            m.server.start()
            return
        if self.tm:                        # slots [a1, a2, b1, b2]: pair a = Red + Yellow, pair b = Blue + Green
            pairs = [ps[:2], ps[2:]]
            random.shuffle(pairs)
            seats = [pairs[0][0], pairs[1][0], pairs[0][1], pairs[1][1]]
        else:
            seats = ps[:]
            random.shuffle(seats)
        m.seat_slot = [p.slot for p in seats]
        names = [p.label() for p in seats]
        peers = {}
        hub = NetGame4P(self.app.glyphs, self.v, self.tm, self.elo, -1, names, peers=peers)
        hub.tournament = True
        m.server = hub
        for seat, p in enumerate(seats):
            if p.is_human():
                peers[seat] = self.join(p, {"kind": 4, "variant": self.v, "teams": self.tm, "seat": seat,
                                            "names": names, "elo": self.elo})

    def replay_pending(self, m, msg):
        m.note = "Draw - replaying"
        self.dirty = True
        self.note(msg)

    def match_record(self, mid):
        """A finished match as a saved-game record."""
        m = self.matches[mid] if isinstance(mid, int) and 0 <= mid < len(self.matches) else None
        if not m or m.status != "done" or m.server is None:
            return None
        base = {"version": 2, "date": time.strftime("%Y-%m-%d %H:%M"), "variant": self.v, "tournament": True,
                "round": m.round + 1}
        srv = m.server
        if isinstance(srv, Relay2P):
            base.update(kind=2, white=srv.name(1), black=srv.name(-1), result=srv.result or m.note,
                        moves=[ev[1] for ev in srv.events if ev[0] == "m"], analysis=None)
        else:
            base.update(kind=4, teams=self.tm, elo=self.elo, events=list(srv.events),
                        names=[n or PLAYER_NAMES[p] + " bot" for p, n in enumerate(srv.names)],
                        result=getattr(srv, "result_neutral", None) or srv.result or m.note)
        return base

    def record_action(self, mid, action):
        """The organizer replays or saves a finished match."""
        rec = self.match_record(mid)
        if rec:
            self.app.tournament_record(rec, action)

    def match_done(self, m, winner_slots, note):
        if m.status == "done":
            return
        m.status, m.winners, m.note = "done", winner_slots, note
        self.dirty = True
        out = [self.players[s].label() for s in m.slots if s not in winner_slots]
        self.note("%s advance%s (%s)" % (" & ".join(self.players[s].label() for s in winner_slots),
                                        "" if len(winner_slots) > 1 else "s", ", ".join(out) + " out"))

    def pump(self):
        if self.phase in ("setup", "inviting"):
            self.pump_invites()
            return
        for p in self.remotes():
            while True:
                msg = p.conn.get()
                if msg is None:
                    break
                if route_channel_msg(p.routes, msg):
                    continue
                t = msg.get("type")
                if t == "t_watch":
                    self.watch(p, msg.get("match"))
                elif t == "t_record":
                    rec = self.match_record(msg.get("match"))
                    if rec:
                        p.conn.send({"type": "t_record", "match": msg.get("match"), "record": rec})
                elif t == "t_chat":
                    self.post_chat(p, msg.get("text", ""))
                elif t == "_closed":
                    p.gone = True
                    self.note("%s left the tournament" % p.name)
                    for vp in p.routes.values():
                        vp.feed({"type": "_closed"})
                    self.dirty = True
                    break
        for m in self.matches:
            if m.server is None:
                continue
            if isinstance(m.server, Relay2P):
                if m.server.replay_at and time.time() >= m.server.replay_at and m.status == "live":
                    m.server.replay_at = None
                    m.server = m.server.replay()
                    m.note = "Replay %d (after a draw)" % m.server.replays
                    self.dirty = True
                m.server.pump()
            else:
                m.server.update()
                if m.server.result and m.status == "live":
                    self.match_done(m, [m.seat_slot[s] for s in hub_winners(m.server)],
                                    getattr(m.server, "result_neutral", None) or m.server.result)
        if self.phase == "running":
            live = [m for m in self.matches if m.round == self.cur_round and m.status == "live"]
            if not live:
                if self.cur_round == self.rounds - 1:
                    final = [m for m in self.matches if m.round == self.cur_round]
                    self.champions = [s for m in final for s in m.winners]
                    self.phase = "done"
                    self.dirty = True
                    self.note("Champion: " + " & ".join(self.players[s].label() for s in self.champions))
                elif self.round_done_at is None:
                    self.round_done_at = time.time()
                    self.dirty = True                         # tell everyone: the countdown has started
                elif time.time() - self.round_done_at > T_SWITCH_DELAY:
                    self.start_round(self.cur_round + 1)
        if self.dirty:
            self.dirty = False
            st = self.state()
            for p in self.remotes():
                p.conn.send({"type": "t_state", "state": st})

    def state(self):
        if self.phase in ("setup", "inviting"):
            return self.preview_state() if self.phase == "inviting" else None
        return {"variant": self.v, "teams": self.tm, "rounds": self.rounds,
                "names": [p.label() for p in self.players],
                "matches": [{"id": m.id, "round": m.round, "slots": m.slots, "status": m.status,
                             "winners": m.winners, "note": m.note} for m in self.matches],
                "champions": self.champions, "phase": "done" if self.phase == "done" else "running",
                "next_in": self.next_in(), "next_round": self.cur_round + 1}

    def next_in(self):
        """Seconds until the next round starts, or None."""
        if self.phase != "running" or self.round_done_at is None:
            return None
        return max(0.0, T_SWITCH_DELAY - (time.time() - self.round_done_at))

    def shutdown(self, reason="The organizer ended the tournament"):
        if self.phase == "inviting":
            self.cancel_invites()
        for p in self.players:
            if p.kind == "remote" and not p.gone:
                p.conn.send({"type": "t_end", "reason": reason})
                p.conn.close()
        for m in self.matches:
            if isinstance(m.server, NetGame4P):
                m.server.spec_close()
        self.phase = "setup"

    # ---- setup screen --------------------------------------------------------
    def click(self, pos):
        app = self.app
        if self.BACK.collidepoint(pos):
            app.state = "online"
            return
        if self.phase == "inviting":
            if self.CANCEL.collidepoint(pos):
                self.cancel_invites()
            elif self.START.collidepoint(pos) and not self.pending():
                self.start()
            return
        for n, r in enumerate(self.ROUND_BTNS):
            if r.collidepoint(pos) and n + 1 <= self.max_rounds():
                self.rounds = n + 1
        if self.ME_BTN.collidepoint(pos):
            self.me_playing = not self.me_playing
        if self.SHUFFLE.collidepoint(pos):
            n = self.n_players()
            start = 1 if self.me_playing else 0
            part = self.texts[start:n]
            random.shuffle(part)
            self.texts[start:n] = part
        for i in range(self.n_players()):
            if self.slot_rect(i).collidepoint(pos) and not (self.me_playing and i == 0):
                self.focus = i
        if self.INVITE.collidepoint(pos):
            self.begin_invites()

    def key(self, e):
        if self.phase != "setup":
            return
        n = self.n_players()
        order = [i for i in range(n) if not (self.me_playing and i == 0)]
        if self.focus not in order:
            self.focus = order[0]
        if e.key == pygame.K_TAB:
            k = order.index(self.focus) + (-1 if e.mod & pygame.KMOD_SHIFT else 1)
            self.focus = order[k % len(order)]
        elif e.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
            self.begin_invites()
        elif e.key == pygame.K_BACKSPACE:
            self.texts[self.focus] = self.texts[self.focus][:-1]
        elif e.unicode and e.unicode.isprintable() and not e.unicode.isspace() and len(self.texts[self.focus]) < 30:
            self.texts[self.focus] += e.unicode

    def draw(self, s):
        s.fill(BG)
        text(s, "TOURNAMENT", 64, (W // 2, 46), TEXT, center=True)
        v = self.v if self.phase == "inviting" else self.app.variant
        tm = self.tm if self.phase == "inviting" else self.teams()
        label = dict(VARIANTS)[v] + (" - Teams 2v2" if tm else "")
        rule = {2: "draws are replayed",
                4: "winning pair advances" if tm else "top score advances"}[
            4 if is4(v) else 2]
        text(s, "Game: %s  (bots Elo %d; %s) - set in the main menu" % (label, self.app.elo, rule), 20,
             (80, 92), MUTED)
        n = self.n_players()
        text(s, "Rounds", 26, (80, 136), TEXT)
        setup = self.phase == "setup"
        for k, r in enumerate(self.ROUND_BTNS):
            button(s, r, str(k + 1), self.rounds == k + 1, enabled=setup and k + 1 <= self.max_rounds())
        button(s, self.ME_BTN, "I'm playing" if self.me_playing else "Just organizing", self.me_playing, enabled=setup)
        button(s, self.SHUFFLE, "Shuffle", enabled=setup)
        k = t_layout(v, tm)[0]
        text(s, "%d players - leave a box empty for a bot.  Boxes in the same color group play each other first%s."
             % (n, " (pairs = teams)" if tm else ""), 20, (80, 188), MUTED)
        for i in range(n):
            r = self.slot_rect(i)
            group = i // k
            tint = PLAYER_COLORS[group % 4]
            pygame.draw.rect(s, (24, 22, 20), r, border_radius=6)
            inv = self.invites.get(i)
            if inv:
                edge = ACCENT if inv["state"] == "accepted" else ERR if inv["state"] in ("failed", "declined") \
                    else MUTED
            else:
                edge = ACCENT if (setup and i == self.focus) else tuple(c // 2 for c in tint)
            pygame.draw.rect(s, edge, r, 2, border_radius=6)
            pygame.draw.rect(s, tint, (r.x - 6, r.y + 4, 3, r.h - 8))
            if tm and i % 2 == 0:
                pygame.draw.line(s, tint, (r.x - 6, r.y + 4), (r.x - 6, r.y + 2 * 40 - 10), 3)
            if self.me_playing and i == 0:
                text(s, "You (%s)" % self.me.name[:12], 20, (r.x + 8, r.y + 9), ACCENT)
                continue
            shown = inv["note"] if inv else self.texts[i]
            caret = "|" if setup and i == self.focus and int(time.time() * 2) % 2 else ""
            if shown or caret:
                text(s, (shown + caret)[-24:], 20, (r.x + 8, r.y + 9), TEXT if not inv else edge)
            else:
                text(s, "%d: bot" % (i + 1), 20, (r.x + 8, r.y + 9), (100, 96, 90))
        if setup:
            button(s, self.INVITE, "Send invites & start")
        else:
            if not self.pending():
                button(s, self.START, "Start (bots fill gaps)")
            button(s, self.CANCEL, "Cancel")
        if self.status:
            text(s, self.status, 22, (W // 2, 630), self.status_color, center=True)
        button(s, self.BACK, "Back")


class TournamentClient:
    """A player in someone else's tournament."""

    def __init__(self, app, conn, invite):
        self.app, self.conn = app, conn
        self.slot = int(invite.get("slot", 0))
        self.host_name = str(invite.get("name") or conn.addr)[:16]
        self.state = None
        self.routes = {}
        self.pending_spec = None
        self.ended = None
        self.chat = TournamentChat(lambda msg: self.conn.send({"type": "t_chat", "text": msg}))
        self.next_at = None
        self.records, self.wanted = {}, {}         # match id -> record; what to do when it arrives

    def watch(self, mid):
        if not self.ended:
            self.conn.send({"type": "t_watch", "match": mid})

    def record_action(self, mid, action):
        """Replay or save a finished match (its moves come from the organizer, once)."""
        if mid in self.records:
            self.app.tournament_record(self.records[mid], action)
        elif not self.ended:
            self.wanted[mid] = action
            self.conn.send({"type": "t_record", "match": mid})

    def leave(self):
        self.app.drop_parked()
        self.conn.close()
        g = self.app.game
        if self.app.state == "game" and getattr(g, "back_to", "") == "tournament":
            g.dead = True
            g.close()
        self.app.tclient = None
        self.app.state = "online"

    def pump(self):
        while True:
            msg = self.conn.get()
            if msg is None:
                break
            if route_channel_msg(self.routes, msg):
                continue
            t = msg.get("type")
            if t == "t_state" and isinstance(msg.get("state"), dict):
                self.state = msg["state"]
                nxt = self.state.get("next_in")
                self.next_at = time.time() + nxt if isinstance(nxt, (int, float)) else None
            elif t == "t_match":
                vp = VirtualPeer(self.conn, msg.get("c"))
                self.routes[msg.get("c")] = vp
                self.pending_spec = None
                try:
                    self.app.switch_game(build_client_game(self.app.glyphs, msg, vp))
                except (KeyError, TypeError, ValueError):
                    vp.close()
            elif t == "t_watching":
                vp = VirtualPeer(self.conn, msg.get("c"))
                self.routes[msg.get("c")] = vp
                self.pending_spec = vp
            elif t == "t_chat":
                self.chat.receive(msg.get("who"), msg.get("text", ""), self.app.state == "tournament")
            elif t == "t_record" and isinstance(msg.get("record"), dict):
                mid = msg.get("match")
                self.records[mid] = msg["record"]
                if mid in self.wanted:
                    self.app.tournament_record(msg["record"], self.wanted.pop(mid))
            elif t == "t_end":
                self.ended = str(msg.get("reason") or "The tournament ended")[:80]
            elif t == "_closed":
                if not self.ended:
                    self.ended = "Lost the connection to the organizer"
                for vp in self.routes.values():
                    vp.feed({"type": "_closed"})
        vp = self.pending_spec
        if vp and vp.q:
            msg = vp.get()
            self.pending_spec = None
            if msg.get("type") == "spec_start":
                g = make_spectator(self.app.glyphs, msg, vp)
                if g:
                    g.back_to = "tournament"
                    self.app.switch_game(g)
                    return
            vp.close()


def describe_tinvite(m):
    v = m["variant"]
    return "Tournament: %s%s - %d players, %d round%s" % (dict(VARIANTS)[v], " 2v2" if m.get("teams") else "",
                                                         m.get("players", 0), m["rounds"],
                                                         "s" if m["rounds"] > 1 else "")


def valid_tinvite(m):
    return m.get("proto") == NET_PROTO and (m.get("variant") in LAN_VARIANTS or m.get("variant") in LAN4_VARIANTS) \
        and m.get("rounds") in (1, 2, 3, 4) and isinstance(m.get("slot"), int)


class TournamentChat(ChatMixin):
    """The chat panel on the bracket screen: everyone in the tournament, relayed by the organizer."""
    CHAT_W = 230
    INPUT_Y = 640
    CHAT_TOP_PAD = 0
    PANEL = pygame.Rect(750, 108, 244, 574)

    def __init__(self, send):
        self.chat_init()
        self.tab = "chat"
        self.send = send
        self.away = 0                      # messages that arrived while you weren't on the bracket screen

    def chat_rects(self):
        off = pygame.Rect(-500, -500, 1, 1)
        return off, off, None, pygame.Rect(760, self.INPUT_Y, 230, 36)

    def send_chat(self, msg, team):
        self.send(msg)
        self.chat_add("You", msg, ME_COLOR)

    def receive(self, who, msg, on_screen):
        msg = clean_chat(msg)
        if not msg:
            return
        self.chat_add(str(who)[:12] if who else None, msg, OPP_COLOR if who else MUTED)
        if not on_screen and who:
            self.away += 1

    def draw_panel(self, s):
        pygame.draw.rect(s, PANEL, self.PANEL, border_radius=10)
        text(s, "Tournament chat", 26, (760, 118), TEXT)
        self.away = 0
        self.draw_log(s, 760, 150)


class TournamentView:
    """The bracket screen (organizer and players).  Click a LIVE match to watch it."""
    BACK = pygame.Rect(80, 690, 200, 46)
    END = pygame.Rect(300, 690, 230, 46)
    RETURN = pygame.Rect(550, 690, 190, 46)
    REPLAY_SEL = pygame.Rect(550, 690, 92, 46)       # for a selected finished match
    SAVE_SEL = pygame.Rect(648, 690, 92, 46)
    BRACKET_W = 700                        # the chat panel sits to the right
    TOP, BOTTOM = 150, 670

    def __init__(self, app):
        self.app = app
        self.selected = None                 # a finished match picked on the bracket (Replay / Save)

    def source(self):
        a = self.app
        if a.td and a.td.phase != "setup":
            return a.td.state(), a.td.me.slot, a.td.me.name, True
        if a.tclient:
            return a.tclient.state, a.tclient.slot, None, False
        return None, None, None, False

    def countdown(self):
        """'Round 2 starts in 4' while the break between rounds runs, else None."""
        a = self.app
        if a.td and a.td.phase == "running":
            n, rnd, rounds = a.td.next_in(), a.td.cur_round + 1, a.td.rounds
        elif a.tclient and a.tclient.next_at and a.tclient.state and not a.tclient.ended:
            n, rnd, rounds = a.tclient.next_at - time.time(), a.tclient.state.get("next_round", 0), \
                a.tclient.state.get("rounds", 0)
        else:
            return None
        if n is None or n <= 0:
            return None
        return "%s starts in %d" % ("Final" if rnd == rounds - 1 else "Round %d" % (rnd + 1), int(n) + 1)

    def chat(self):
        a = self.app
        if a.td and a.td.phase != "setup":
            return a.td.chat
        return a.tclient.chat if a.tclient else None

    def boxes(self, st):
        """(match id or None, rect, slots or None) for every bracket position."""
        sizes = t_round_sizes(st["variant"], st["teams"], st["rounds"])
        k = t_layout(st["variant"], st["teams"])[0]
        colw = self.BRACKET_W // st["rounds"]
        out = []
        for r, size in enumerate(sizes):
            count = size // k
            ms = [m for m in st["matches"] if m["round"] == r]
            span = (self.BOTTOM - self.TOP) / count
            rh = min(18, int((span - 24) / k))
            h = rh * k + 8 + max(12, rh - 2)          # names + the result line
            for i in range(count):
                y = self.TOP + span * i + (span - h) / 2
                rect = pygame.Rect(40 + r * colw + 6, int(y), colw - 24, h)
                m = ms[i] if i < len(ms) else None
                out.append((m, rect, rh))
        return out

    def my_status(self, st, me):
        if st is None:
            return "Waiting for the organizer..."
        if st.get("champions"):
            names = " & ".join(st["names"][s] for s in st["champions"])
            if me is not None and me in st["champions"]:
                return "You won the tournament!"
            return "Champion: " + names
        if st.get("phase") == "waiting":
            return "Waiting for the organizer to start..."
        if me is None:
            return "Organizing - click a LIVE match to watch it"
        mine = [m for m in st["matches"] if me in m["slots"]]
        if mine and mine[-1]["status"] == "live":
            return "Your match is still going - press Return to match" if self.app.parked else \
                "Your match is being played"
        if mine and me not in mine[-1]["winners"]:
            return "You're out - click a LIVE match to watch"
        return "You advance! Waiting for the next round - click a LIVE match to watch"

    def click(self, pos):
        a = self.app
        ch = self.chat()
        if ch and ch.chat_click(pos):
            return
        st, me, _, director = self.source()
        if self.BACK.collidepoint(pos):
            a.state = "online"
            return
        if self.RETURN.collidepoint(pos) and a.parked:
            a.return_to_match()
            return
        if self.END.collidepoint(pos):
            if director:
                a.drop_parked()
                a.td.shutdown()
                a.td = None
            elif a.tclient:
                a.tclient.leave()
            a.state = "online"
            return
        if not st:
            return
        if a.parked and not a.parked.result:
            return                           # finish (or return to) your own match first
        src = a.td if director else a.tclient
        if self.selected is not None and src:
            if self.REPLAY_SEL.collidepoint(pos):
                src.record_action(self.selected, "replay")
                return
            if self.SAVE_SEL.collidepoint(pos):
                src.record_action(self.selected, "save")
                return
        for m, rect, _ in self.boxes(st):
            if m and m["status"] == "done" and rect.collidepoint(pos):
                self.selected = None if self.selected == m["id"] else m["id"]
                return
            if m and m["status"] == "live" and rect.collidepoint(pos):
                if director:
                    a.td.watch(a.td.me, m["id"])
                elif a.tclient:
                    a.tclient.watch(m["id"])

    def draw(self, s):
        s.fill(BG)
        a = self.app
        st, me, _, director = self.source()
        title = "TOURNAMENT"
        if st:
            title += " - " + dict(VARIANTS)[st["variant"]] + (" 2v2" if st["teams"] else "")
        text(s, title, 46, (40 + self.BRACKET_W // 2, 40), TEXT, center=True)
        ended = a.tclient.ended if (a.tclient and not director) else None
        cd = None if ended else self.countdown()
        text(s, ended or cd or self.my_status(st, me), 26, (40 + self.BRACKET_W // 2, 84),
             ERR if ended else (TEXT if cd else ACCENT), center=True)
        if st:
            colw = self.BRACKET_W // st["rounds"]
            for r in range(st["rounds"]):
                name = "Final" if r == st["rounds"] - 1 else "Semifinals" if r == st["rounds"] - 2 \
                    else "Round %d" % (r + 1)
                text(s, name, 22, (40 + r * colw + colw // 2 - 9, 122), MUTED, center=True)
            mouse = mouse_pos()
            boxes = self.boxes(st)
            k, adv, _ = t_layout(st["variant"], st["teams"])
            feed = k // adv                            # matches that feed one match of the next round
            sizes = t_round_sizes(st["variant"], st["teams"], st["rounds"])
            starts = [sum(sz // k for sz in sizes[:r]) for r in range(len(sizes))]
            for r in range(len(sizes) - 1):            # bracket lines
                for i in range(sizes[r] // k):
                    a_ = boxes[starts[r] + i][1]
                    b_ = boxes[starts[r + 1] + i // feed][1]
                    xm = (a_.right + b_.x) // 2
                    pygame.draw.lines(s, (78, 74, 70), False, [a_.midright, (xm, a_.centery), (xm, b_.centery),
                                                               b_.midleft], 2)
            for m, rect, rh in boxes:
                live = m and m["status"] == "live"
                hover = m and m["status"] in ("live", "done") and rect.collidepoint(mouse) and \
                    not (a.parked and not a.parked.result)
                pygame.draw.rect(s, (44, 42, 39) if hover else (28, 26, 24), rect, border_radius=6)
                pygame.draw.rect(s, ACCENT if live else (68, 64, 60), rect, 2, border_radius=6)
                if not m:
                    text(s, "TBD", max(14, rh), (rect.x + 8, rect.y + 4), (100, 96, 90))
                    continue
                for j, slot in enumerate(m["slots"]):
                    nm = st["names"][slot][:18]
                    won = slot in m["winners"]
                    col = ACCENT if won else (MUTED if m["status"] == "done" else TEXT)
                    if slot == me:
                        nm = "> " + nm
                    text(s, nm, max(14, rh), (rect.x + 8, rect.y + 4 + j * rh), col)
                if st["teams"] and len(m["slots"]) == 4:      # pairs are teams
                    yy = rect.y + 4 + 2 * rh - 1
                    pygame.draw.line(s, (68, 64, 60), (rect.x + 6, yy), (rect.right - 6, yy), 1)
                note = ("Click to select" if hover and self.selected != m["id"] else m["note"]) \
                    if m["status"] == "done" else ("LIVE - click to watch" if hover else m["note"])
                if m["status"] == "done" and self.selected == m["id"]:
                    pygame.draw.rect(s, (240, 200, 80), rect, 3, border_radius=6)
                if note:
                    text(s, note[:int(rect.w / 6.5)], max(12, rh - 3), (rect.x + 8, rect.y + 5 + len(m["slots"]) * rh),
                         ACCENT if live else MUTED)
                if live:
                    text(s, "LIVE", max(13, rh - 2), (rect.right - 6, rect.y + 4), ACCENT, right=True)
        if self.chat():
            self.chat().draw_panel(s)
        button(s, self.BACK, "Menu")
        if a.parked:
            button(s, self.RETURN, "Return to match", selected=not a.parked.result)
        elif self.selected is not None and st and any(m["id"] == self.selected for m in st["matches"]):
            button(s, self.REPLAY_SEL, "Replay")
            button(s, self.SAVE_SEL, "Save")
        button(s, self.END, ("End tournament" if director else "Leave tournament") if not
               (st and st.get("champions")) else "Close tournament")


# ----------------------------------------------------------------------------
# Saved games: every reviewed 2-player game is saved, then can be replayed move by move
# ----------------------------------------------------------------------------
SAVE_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "saved_games")
SAVE_KEEP = 200                     # oldest saved games are removed beyond this many


def save_game(record):
    """Write one game (moves + analysis) to saved_games/.  Returns the file path, or None.
    The same game saved twice (e.g. your own tournament match, then its replay) keeps one file:
    the existing file is updated (new name, plus the analysis if this copy has it)."""
    try:
        path = find_saved(record)
        if path:
            old = load_record(path) or {}
            old["title"] = record.get("title") or old.get("title")
            if record.get("analysis") and not old.get("analysis"):
                old["analysis"] = record["analysis"]
            write_record(path, old)
            return path
        os.makedirs(SAVE_DIR, exist_ok=True)
        stamp = time.strftime("%Y-%m-%d_%H-%M-%S")
        who = "%s-vs-%s" % (record["white"], record["black"]) if "white" in record else \
            "4P-" + "-".join(str(n) for n in record.get("names", []))
        tag = re.sub(r"[^A-Za-z0-9]+", "-", who).strip("-")[:40]
        path = os.path.join(SAVE_DIR, "%s_%s.json" % (stamp, tag or "game"))
        n = 2
        while os.path.exists(path):
            path = os.path.join(SAVE_DIR, "%s_%s_%d.json" % (stamp, tag or "game", n))
            n += 1
        with open(path, "w", encoding="utf-8") as f:
            json.dump(record, f)
        old = sorted(saved_game_files(), key=os.path.getmtime)
        for extra in old[:max(0, len(old) - SAVE_KEEP)]:
            os.remove(extra)
        return path
    except (OSError, TypeError, ValueError) as exc:
        print("couldn't save the game:", exc)
        return None


def saved_game_files():
    try:
        return [os.path.join(SAVE_DIR, n) for n in os.listdir(SAVE_DIR) if n.endswith(".json")]
    except OSError:
        return []


def find_saved(record):
    """The saved file holding this same game (same mode and moves), if any."""
    key = (record.get("variant"), record.get("moves"), record.get("events"))
    for path in sorted(saved_game_files(), key=os.path.getmtime, reverse=True)[:40]:
        old = load_record(path)
        if old and (old.get("variant"), old.get("moves"), old.get("events")) == key:
            return path
    return None


def load_record(path):
    try:
        with open(path, encoding="utf-8") as f:
            rec = json.load(f)
        return rec if isinstance(rec, dict) else None
    except (OSError, TypeError, ValueError):
        return None


def load_saved_games():
    """Newest first: [(path, record)].  Unreadable files are skipped."""
    out = []
    for path in sorted(saved_game_files(), key=os.path.getmtime, reverse=True):
        try:
            with open(path, encoding="utf-8") as f:
                rec = json.load(f)
            if not isinstance(rec, dict):
                continue
            if rec.get("variant") in LAN_VARIANTS and isinstance(rec.get("moves"), list):
                out.append((path, rec))
            elif rec.get("variant") in LAN4_VARIANTS and isinstance(rec.get("events"), list):
                out.append((path, rec))
        except (OSError, ValueError):
            continue
    return out


def draw_badge(s, cat, center, r):
    """The little rating icon chess.com-style: a colored disc with a symbol."""
    col = REVIEW_COLOR[cat]
    x, y = center
    pygame.draw.circle(s, (20, 20, 20), (x, y), r + 2)
    pygame.draw.circle(s, col, (x, y), r)
    w = max(2, r // 4)
    if cat == "Best":                                     # a star
        pts = []
        for k in range(10):
            a = -math.pi / 2 + k * math.pi / 5
            rr = r * (0.72 if k % 2 == 0 else 0.3)
            pts.append((x + rr * math.cos(a), y + rr * math.sin(a)))
        pygame.draw.polygon(s, (255, 255, 255), pts)
    elif cat == "Good":                                   # a check mark
        pygame.draw.lines(s, (255, 255, 255), False, [(x - r * .45, y), (x - r * .1, y + r * .4),
                                                      (x + r * .5, y - r * .4)], w)
    elif cat == "Book":                                   # an open book
        pw, ph = r * 0.5, r * 0.7
        pygame.draw.rect(s, (255, 255, 255), (x - pw - 1, y - ph / 2, pw, ph))
        pygame.draw.rect(s, (255, 255, 255), (x + 1, y - ph / 2, pw, ph))
    elif cat == "Forced":                                 # an arrow: no choice
        pygame.draw.polygon(s, (255, 255, 255), [(x - r * .5, y - r * .2), (x, y - r * .2), (x, y - r * .5),
                                                 (x + r * .55, y), (x, y + r * .5), (x, y + r * .2),
                                                 (x - r * .5, y + r * .2)])
    elif cat == "Excellent":                              # a thumbs-up: a fist and a raised thumb
        pygame.draw.rect(s, (255, 255, 255), (x - r * .45, y - r * .05, r * .75, r * .55), border_radius=max(1, int(r * .15)))
        pygame.draw.rect(s, (255, 255, 255), (x - r * .2, y - r * .55, r * .28, r * .55), border_radius=max(1, int(r * .12)))
    elif cat == "Miss":                                   # a cross
        pygame.draw.line(s, (255, 255, 255), (x - r * .4, y - r * .4), (x + r * .4, y + r * .4), w)
        pygame.draw.line(s, (255, 255, 255), (x - r * .4, y + r * .4), (x + r * .4, y - r * .4), w)
    else:
        sym = {"Brilliant": "!!", "Great": "!", "Tricky": "!?", "Inaccuracy": "?!", "Mistake": "?", "Blunder": "??"}[cat]
        text(s, sym, int(r * 1.5), (x, y + 1), (255, 255, 255), center=True)


class ReplayView(Game2P):
    """Step through a saved game: every move with its rating, the better move as an arrow, an eval bar."""
    back_to = "saved"
    ARROW_COL = (80, 140, 230, 175)
    NAV = [("|<", pygame.Rect(760, 596, 100, 40)), ("<", pygame.Rect(867, 596, 100, 40)),
           (">", pygame.Rect(974, 596, 100, 40)), (">|", pygame.Rect(1081, 596, 99, 40))]
    # two columns: game info + ratings table on the left, the move list on the right
    LIST_X, LIST_TOP, LIST_BOTTOM, ROW = 1000, 48, 586, 24
    ARROWS_TGL = pygame.Rect(760, 240, 108, 26)
    ICONS_TGL = pygame.Rect(874, 240, 108, 26)
    TABLE_Y, TABLE_ROW = 300, 24

    is_replay = True

    def __init__(self, glyphs, record, path=None):
        super().__init__(glyphs, record["variant"], ELOS[0], 1)
        self.rec, self.path = record, path
        self.saved_path = path
        self.all_moves = [tuple(m) for m in record["moves"]]
        self.texts = record.get("texts") or self.notation()
        self.title = record.get("title") or "Replay - " + dict(VARIANTS).get(record["variant"], "")
        self.idx = 0
        self.scroll = 0
        self.analyzer = None
        st = load_settings()                                   # remembered between replays
        self.show_arrows = st.get("replay_arrows", True)
        self.show_icons = st.get("replay_icons", True)
        saved = record.get("analysis")
        if saved and len(saved) == len(self.all_moves):
            self.done_analysis = saved
        else:                              # not analysed yet: do it now, in the background
            self.done_analysis = None
            if self.all_moves:
                self.analyzer = GameReview(object(), record["variant"], self.all_moves, self.texts,
                                           (record.get("white", "?"), record.get("black", "?")), path)
        self.goto(0)

    @property
    def analysis(self):
        if self.done_analysis is not None:
            return self.done_analysis
        return self.analyzer.results if self.analyzer else [None] * len(self.all_moves)

    def notation(self):
        b = self.board_at(0)
        out = []
        for m in self.all_moves:
            out.append(fmt_move(b, m))
            b.make(m)
        return out

    def board_at(self, k):
        b = Board({"military": "military", "army": "army", "fullarmy": "fullarmy"}.get(self.rec["variant"], "normal"))
        for m in self.all_moves[:k]:
            b.make(m)
            b.history.append(b.key())
        return b

    def goto(self, k):
        self.idx = max(0, min(len(self.all_moves), k))
        self.board = self.board_at(self.idx)
        self.legal, self.sel, self.sel_moves, self.anim = [], None, [], None
        self.last = self.all_moves[self.idx - 1][:2] if self.idx else None
        self.arrows = frozenset()
        # keep the current move visible in the list
        row = (self.idx - 1) // 2
        rows_fit = (self.LIST_BOTTOM - self.LIST_TOP) // self.ROW
        if row < self.scroll:
            self.scroll = max(0, row)
        elif row >= self.scroll + rows_fit:
            self.scroll = row - rows_fit + 1

    def current(self):
        return self.analysis[self.idx - 1] if 0 < self.idx <= len(self.analysis) else None

    # input
    def replay_key(self, e):
        k = {pygame.K_LEFT: -1, pygame.K_RIGHT: 1, pygame.K_UP: -2, pygame.K_DOWN: 2}.get(e.key)
        if k:
            self.goto(self.idx + k)
            return True
        if e.key == pygame.K_HOME:
            self.goto(0)
            return True
        if e.key == pygame.K_END:
            self.goto(len(self.all_moves))
            return True
        return False

    def click(self, pos):
        if self.ARROWS_TGL.collidepoint(pos):
            self.show_arrows = not self.show_arrows
            save_settings(replay_arrows=self.show_arrows)
            return
        if self.ICONS_TGL.collidepoint(pos):
            self.show_icons = not self.show_icons
            save_settings(replay_icons=self.show_icons)
            return
        for i, (rect_w, rect_b) in self.list_rects():
            for k, r in ((2 * i + 1, rect_w), (2 * i + 2, rect_b)):
                if r and r.collidepoint(pos):
                    self.goto(k)
                    return

    def wheel(self, dy):
        n_rows = (len(self.all_moves) + 1) // 2
        rows_fit = (self.LIST_BOTTOM - self.LIST_TOP) // self.ROW
        self.scroll = max(0, min(max(0, n_rows - rows_fit), self.scroll - dy))

    def buttons(self):
        return [("Menu", pygame.Rect(760, 650, 205, 40)), ("Flip board", pygame.Rect(975, 650, 205, 40)),
                ("Rename" if self.saved_path else "Save", pygame.Rect(760, 700, 205, 40)),
                ("Analyze", pygame.Rect(975, 700, 205, 40))] + self.NAV

    def press(self, label):
        jumps = {"|<": 0, "<": self.idx - 1, ">": self.idx + 1, ">|": len(self.all_moves)}
        if label in jumps:
            self.goto(jumps[label])
            return label
        return super().press(label)

    def update(self):
        pass

    # drawing
    def draw(self, s):
        a = self.current()
        mine = self.arrows
        if self.show_arrows and a and a[0] not in GOOD_CATS and len(a) > 3 and a[3]:
            self.arrows = mine | {tuple(a[3][:2])}           # the better move, as a blue arrow
        super().draw(s)
        self.arrows = mine
        if a and self.idx and self.show_icons:                 # rating badge on the square the piece went to
            x, y = self.sq_to_xy(self.all_moves[self.idx - 1][1])
            draw_badge(s, a[0], (x + self.cell - self.cell // 6, y + self.cell // 6), max(9, self.cell // 6))

    def list_rects(self):
        out = []
        rows_fit = (self.LIST_BOTTOM - self.LIST_TOP) // self.ROW
        n = len(self.all_moves)
        for i in range(self.scroll, min((n + 1) // 2, self.scroll + rows_fit)):
            y = self.LIST_TOP + (i - self.scroll) * self.ROW
            w = pygame.Rect(self.LIST_X + 30, y, 78, self.ROW)
            b = pygame.Rect(self.LIST_X + 110, y, 80, self.ROW) if 2 * i + 1 < n else None
            out.append((i, (w, b)))
        return out

    def draw_panel(self, s):
        px, right = 760, 982                                  # left column of the panel
        pygame.draw.rect(s, PANEL, (px - 10, 0, WIN_W - px + 10, H))
        pygame.draw.line(s, (70, 66, 62), (990, 12), (990, 584), 1)
        rec = self.rec
        t = self.title if len(self.title) <= 20 else self.title[:19] + "."
        text(s, t, 28 if len(t) < 17 else 24, (px, 14))
        text(s, "White: " + rec.get("white", "?")[:NAME_MAX], 20, (px, 44), TEXT)
        text(s, "Black: " + rec.get("black", "?")[:NAME_MAX], 20, (px, 64), TEXT)
        text(s, rec.get("result", "")[:28], 18, (px, 86), MUTED)
        an = self.analyzer
        if an and not an.finished:
            text(s, "Analyzing %d/%d" % (an.done, len(self.all_moves)), 18, (px, 104), ACCENT)
        else:
            text(s, rec.get("date", ""), 18, (px, 104), MUTED)
        # evaluation bar (White's view), from the score after the current move
        a = self.current()
        ev = 0
        if a and len(a) > 4:
            ev = a[4] if (self.idx - 1) % 2 == 0 else -a[4]
        frac = 0.5 + max(-1000, min(1000, ev)) / 2000
        bar = pygame.Rect(px, 128, 170, 14)
        pygame.draw.rect(s, (30, 30, 30), bar, border_radius=4)
        pygame.draw.rect(s, (240, 240, 235), (bar.x, bar.y, int(bar.w * frac), bar.h), border_radius=4)
        label = (("+M" if ev > 0 else "-M") if abs(ev) >= CLAMP else "%+.1f" % (ev / 100)) if self.idx else "0.0"
        text(s, label, 18, (right, bar.y - 1), MUTED, right=True)
        # the current move and its rating
        y = 152
        if not self.idx:
            text(s, "Start - press > or Right", 20, (px, y), MUTED)
        else:
            mv = self.texts[self.idx - 1] if self.idx - 1 < len(self.texts) else ""
            num = "%d%s %s" % ((self.idx + 1) // 2, "." if self.idx % 2 else "...", mv)
            text(s, num, 24, (px, y), TEXT)
            if a and a[0] in REVIEW_COLOR:
                draw_badge(s, a[0], (px + 11, y + 37), 11)
                text(s, a[0], 26, (px + 28, y + 27), REVIEW_COLOR[a[0]])
                if a[0] not in GOOD_CATS:
                    text(s, "best was %s (-%.1f)" % (a[2], a[1] / 100), 18, (px, y + 56), MUTED)
        for r, lab, on in ((self.ARROWS_TGL, "Arrows", self.show_arrows), (self.ICONS_TGL, "Icons", self.show_icons)):
            pygame.draw.rect(s, ACCENT if on else (68, 64, 60), r, border_radius=6)
            text(s, "%s: %s" % (lab, "on" if on else "off"), 20, r.center, TEXT, center=True)
        # ratings table: every category, big, with both players' counts
        y = self.TABLE_Y - 26
        text(s, "White", 20, (912, y), MUTED, center=False, right=True)
        text(s, "Black", 20, (right, y), MUTED, right=True)
        for k, (name, col) in enumerate(REVIEW_CATS):
            ry = self.TABLE_Y + k * self.TABLE_ROW
            cw = sum(1 for i in range(0, len(self.analysis), 2) if self.analysis[i] and self.analysis[i][0] == name)
            cb = sum(1 for i in range(1, len(self.analysis), 2) if self.analysis[i] and self.analysis[i][0] == name)
            draw_badge(s, name, (px + 11, ry + 10), 10)
            text(s, name, 22, (px + 28, ry + 1), TEXT)
            text(s, str(cw), 24, (900, ry), col if cw else MUTED, right=True)
            text(s, str(cb), 24, (right - 8, ry), col if cb else MUTED, right=True)
        # move list (right column) with rating dots
        text(s, "Moves", 24, (self.LIST_X, 16), TEXT)
        for i, (rw, rb) in self.list_rects():
            text(s, "%d." % (i + 1), 20, (self.LIST_X, rw.y + 3), MUTED)
            for k, r in ((2 * i + 1, rw), (2 * i + 2, rb)):
                if not r:
                    continue
                if k == self.idx:
                    pygame.draw.rect(s, (70, 66, 60), r, border_radius=4)
                a2 = self.analysis[k - 1] if k - 1 < len(self.analysis) else None
                if a2 and self.show_icons and a2[0] in REVIEW_COLOR:
                    pygame.draw.circle(s, REVIEW_COLOR[a2[0]], (r.x + 7, r.centery), 6)
                mv = self.texts[k - 1] if k - 1 < len(self.texts) else ""
                text(s, mv[:9], 20, (r.x + 16, r.y + 3), TEXT)
        for lab, rect in self.buttons():
            button(s, rect, lab)


class AnalysisView(Game2P):
    """Analysis board: set up any position (or start from a replay), play moves for both sides, and see the
    engine's evaluation, best moves and a best-move arrow update live."""
    back_to = "home"
    ARROW_COL = (80, 140, 230, 175)
    MAX_DEPTH, TIME_LIMIT = 4, 6.0         # the evaluation keeps searching deeper for up to TIME_LIMIT seconds
    PALETTE = [KING, QUEEN, ROOK, BISHOP, KNIGHT, PAWN]
    CELL = 58

    def __init__(self, glyphs, variant="normal", board=None, back_to="home", return_game=None):
        if variant not in LAN_VARIANTS:
            variant = "normal"
        super().__init__(glyphs, variant, ELOS[0], 1)
        self.back_to, self.return_game = back_to, return_game
        self.title = "Analysis board"
        self.edit, self.tool, self.edit_side, self.message = False, None, 1, ""
        self.undo_stack, self.redo_stack = [], []
        self.show_arrow = True
        self.over = None
        self.eval, self.eval_gen = None, 0
        if board is not None:
            b = board.copy()
            b.history = [b.key()]
            self.board = b
        self.after_change()

    # ---- position bookkeeping
    def after_change(self):
        b = self.board
        self.legal = b.legal()
        self.sel, self.sel_moves, self.choice, self.anim = None, [], None, None
        self.result = None
        self.over = None if self.legal else ("Checkmate - %s wins" % ("Black" if b.turn == 1 else "White")
                                             if b.in_check() else "Stalemate")
        self.start_eval()

    def snapshot(self):
        b = self.board.copy()
        b.history = list(self.board.history)
        return b, list(self.log), self.last, list(self.moves)

    def restore(self, snap):
        b, log, last, moves = snap
        self.board, self.log, self.last, self.moves = b, log, last, moves
        self.after_change()

    def play(self, m):
        self.undo_stack.append(self.snapshot())
        self.redo_stack = []
        super().play(m)
        self.over, self.result = self.result, None          # shown in the panel, not as a game-over overlay
        self.legal = self.board.legal()
        self.start_eval()

    def undo(self):
        if self.undo_stack:
            self.redo_stack.append(self.snapshot())
            self.restore(self.undo_stack.pop())

    def redo(self):
        if self.redo_stack:
            self.undo_stack.append(self.snapshot())
            self.restore(self.redo_stack.pop())

    def review_buttons(self):
        return []

    def update(self):
        self.animating()                     # no bot: you move both sides

    def replay_key(self, e):                 # Left / Right = undo / redo
        if e.key == pygame.K_LEFT:
            self.undo()
        elif e.key == pygame.K_RIGHT:
            self.redo()
        else:
            return False
        return True

    # ---- evaluation (background thread, deeper and deeper)
    def start_eval(self):
        self.eval_gen += 1
        gen, b = self.eval_gen, self.board.copy()
        self.eval = {"depth": 0, "lines": [], "turn": b.turn}
        if not self.legal or self.edit:
            return

        def work():
            end = time.time() + self.TIME_LIMIT
            mate = mate_in_one(b)
            for depth in range(1, self.MAX_DEPTH + 1):
                if gen != self.eval_gen or self.dead:
                    return
                try:
                    sc = root_scores(b, depth, end)
                except Timeout:
                    return
                if mate is not None:
                    sc[mate] = MATE - 1
                lines = sorted(sc.items(), key=lambda kv: -kv[1])[:3]
                if gen == self.eval_gen:
                    self.eval = {"depth": depth, "turn": b.turn,
                                 "lines": [(m, s, fmt_move(b, m)) for m, s in lines]}
                if time.time() > end or abs(lines[0][1]) > MATE - 100:
                    return
        threading.Thread(target=work, daemon=True).start()

    @staticmethod
    def score_text(s):
        """Score for the side to move -> '+1.4' / 'M3' / '-M2'."""
        if abs(s) > MATE - 1000:
            n = (MATE - abs(s) + 1) // 2
            return ("M%d" if s > 0 else "-M%d") % max(1, n)
        return "%+.1f" % (s / 100)

    def white_score(self):
        e = self.eval
        if self.over:
            if self.over.startswith("Checkmate"):
                return MATE if "White wins" in self.over else -MATE
            return 0
        if not e or not e["lines"]:
            return None
        return e["lines"][0][1] * e["turn"]

    # ---- editing
    def palette_rects(self):
        out = []
        for row, color in enumerate((1, -1)):
            for k, kind in enumerate(self.PALETTE):
                out.append((color * kind, pygame.Rect(760 + k * (self.CELL + 4), 250 + row * (self.CELL + 6),
                                                      self.CELL, self.CELL)))
        out.append((0, pygame.Rect(760 + 6 * (self.CELL + 4), 250, 50, 2 * self.CELL + 6)))   # eraser
        return out

    def start_edit(self):
        self.edit, self.tool, self.message = True, None, "Pick a piece, then click squares. Right-click: planning."
        self.edit_side = self.board.turn
        self.sel, self.sel_moves, self.choice = None, [], None
        self.eval = None
        self.eval_gen += 1

    def finish_edit(self):
        b = self.board
        sq = b.sq
        kings = {c: [i for i, p in enumerate(sq) if p == c * KING] for c in (1, -1)}
        if len(kings[1]) != 1 or len(kings[-1]) != 1:
            self.message = "Each side needs exactly one king."
            return
        if any(abs(sq[i]) == PAWN and i // b.cols in (0, b.rows - 1) for i in range(len(sq))):
            self.message = "Pawns can't stand on the first or last rank."
            return
        b.kings = {1: kings[1][0], -1: kings[-1][0]}
        b.turn = self.edit_side
        if b.attacked(b.kings[-b.turn], b.turn):
            self.message = "The side that isn't moving is in check - that can't happen."
            return
        castle = ""
        if not b.military:                     # castling allowed when king and rook are on their home squares
            for color, home, (kr, qr), (kc, qc) in ((1, 4, (7, 0), ("K", "Q")), (-1, 60, (63, 56), ("k", "q"))):
                if sq[home] == color * KING:
                    castle += (kc if sq[kr] == color * ROOK else "") + (qc if sq[qr] == color * ROOK else "")
        b.castle, b.ep, b.halfmove, b.cd = frozenset(castle), -1, 0, {}
        b.history = [b.key()]
        self.edit, self.message = False, ""
        self.undo_stack, self.redo_stack, self.log, self.moves, self.last = [], [], [], [], None
        self.after_change()

    def set_board(self, empty):
        self.board = Board({"military": "military", "army": "army", "fullarmy": "fullarmy"}.get(self.variant, "normal"))
        if empty:
            self.board.sq = [0] * len(self.board.sq)
        self.edit_side = 1
        self.last = None

    def click(self, pos):
        if self.edit:
            for val, r in self.palette_rects():
                if r.collidepoint(pos):
                    self.tool = val
                    return
            i = self.pos_to_sq(pos)
            if i is not None and self.tool is not None:
                if abs(self.tool) == KING:          # only one king per side
                    for j, p in enumerate(self.board.sq):
                        if p == self.tool:
                            self.board.sq[j] = 0
                self.board.sq[i] = self.tool
            return
        if self.over:
            return
        self.human = self.board.turn          # you move whichever side is to move
        super().click(pos)

    # ---- buttons
    def buttons(self):
        if self.edit:
            return [("Start position", pygame.Rect(760, 400, 205, 40)), ("Empty board", pygame.Rect(975, 400, 205, 40)),
                    ("White to move" if self.edit_side == 1 else "Black to move", pygame.Rect(760, 450, 205, 40)),
                    ("Done", pygame.Rect(975, 450, 205, 40)),
                    ("Menu", pygame.Rect(760, 700, 205, 40)), ("Flip board", pygame.Rect(975, 700, 205, 40))]
        return [("Undo", pygame.Rect(760, 596, 205, 40)), ("Redo", pygame.Rect(975, 596, 205, 40)),
                ("Edit position", pygame.Rect(760, 650, 205, 40)), ("Flip board", pygame.Rect(975, 650, 205, 40)),
                ("Menu", pygame.Rect(760, 700, 205, 40)),
                ("Arrow: on" if self.show_arrow else "Arrow: off", pygame.Rect(975, 700, 205, 40))]

    def press(self, label):
        if label == "Undo":
            self.undo()
        elif label == "Redo":
            self.redo()
        elif label == "Edit position":
            self.start_edit()
        elif label in ("Start position", "Empty board"):
            self.set_board(label == "Empty board")
        elif label in ("White to move", "Black to move"):
            self.edit_side = -self.edit_side
        elif label == "Done":
            self.finish_edit()
        elif label.startswith("Arrow"):
            self.show_arrow = not self.show_arrow
        else:
            return super().press(label)
        return label

    # ---- drawing
    def draw(self, s):
        mine = self.arrows
        e = self.eval
        if self.show_arrow and not self.edit and not self.over and e and e["lines"]:
            m = e["lines"][0][0]
            self.arrows = mine | {(m[0], m[1])}              # the engine's best move, as a blue arrow
        super().draw(s)
        self.arrows = mine
        if self.edit and self.tool is not None:              # the piece you're placing follows the mouse
            mx, my = mouse_pos()
            if self.pos_to_sq((mx, my)) is not None:
                if self.tool:
                    img = self.piece_img(self.tool)
                    img.set_alpha(150)
                    s.blit(img, img.get_rect(center=(mx, my)))
                    img.set_alpha(255)
                else:
                    pygame.draw.line(s, ERR, (mx - 12, my - 12), (mx + 12, my + 12), 4)
                    pygame.draw.line(s, ERR, (mx - 12, my + 12), (mx + 12, my - 12), 4)

    def draw_panel(self, s):
        px = 760
        pygame.draw.rect(s, PANEL, (px - 10, 0, WIN_W - px + 10, H))
        text(s, self.title, 32, (px, 14))
        text(s, dict(VARIANTS).get(self.variant, "") + ("  -  editing" if self.edit else ""), 22, (px, 50), MUTED)
        # evaluation bar (White's view)
        ws = self.white_score()
        bar = pygame.Rect(px, 80, 420, 26)
        pygame.draw.rect(s, (30, 30, 30), bar, border_radius=6)
        if ws is not None:
            frac = 0.5 + max(-1000, min(1000, ws if abs(ws) < MATE - 1000 else (1000 if ws > 0 else -1000))) / 2000
            pygame.draw.rect(s, (240, 240, 235), (bar.x, bar.y, int(bar.w * frac), bar.h), border_radius=6)
            label = self.score_text(ws)
            text(s, label, 22, (bar.x + 8, bar.y + 4) if ws >= 0 else (bar.right - 8, bar.y + 4),
                 (30, 30, 30) if ws >= 0 else (235, 235, 230), right=ws < 0)
        pygame.draw.line(s, ACCENT, (bar.centerx, bar.y - 3), (bar.centerx, bar.bottom + 3), 1)
        b = self.board
        if self.edit:
            text(s, self.message, 18, (px, 120), ERR if "n't" in self.message or "needs" in self.message else MUTED)
            text(s, "Pieces", 22, (px, 222), MUTED)
            for val, r in self.palette_rects():
                pygame.draw.rect(s, ACCENT if self.tool == val else (60, 57, 54), r, border_radius=8)
                if val:
                    img = pygame.transform.smoothscale(self.piece_img(val), (r.w - 6, r.w - 6))
                    s.blit(img, img.get_rect(center=r.center))
                else:
                    text(s, "Erase", 18, r.center, TEXT, center=True)
        else:
            status = self.over or ("%s to move%s" % ("White" if b.turn == 1 else "Black", " - check!" if b.in_check()
                                                     else ""))
            text(s, status, 26, (px, 118), ACCENT)
            e = self.eval
            if e and e["lines"]:
                text(s, "Best moves (depth %d)" % e["depth"], 20, (px, 152), MUTED)
                for k, (m, sc, txt) in enumerate(e["lines"]):
                    y = 176 + k * 28
                    text(s, "%d. %s" % (k + 1, txt), 24, (px, y), TEXT)
                    text(s, self.score_text(sc * e["turn"]), 24, (px + 300, y), TEXT if k == 0 else MUTED)
            elif not self.over:
                text(s, "Thinking...", 20, (px, 152), MUTED)
            text(s, "Moves", 20, (px, 268), MUTED)
            rows = [self.log[i:i + 2] for i in range(0, len(self.log), 2)]
            y = 292
            n_show = max(1, (586 - y) // 22)
            for n, pair in enumerate(rows[-n_show:], max(1, len(rows) - n_show + 1)):
                text(s, "%d." % n, 22, (px, y), MUTED)
                text(s, pair[0], 22, (px + 50, y))
                if len(pair) > 1:
                    text(s, pair[1], 22, (px + 200, y))
                y += 22
            if not self.log:
                text(s, "Make moves for either side, or press Edit position.", 18, (px, y), MUTED)
        for label, r in self.buttons():
            button(s, r, label, label.startswith("Arrow") and self.show_arrow)


class Replay4View(SpecGame4P):
    """Step through a saved 4 Player game (no ratings: there is no 4 Player engine strong enough)."""
    is_replay = True
    back_to = "saved"
    NAV = ReplayView.NAV

    def __init__(self, glyphs, record, path=None):
        self.rec, self.path, self.glyphs = record, path, glyphs
        self.saved_path = path
        self.saved_events = [e for e in record["events"] if isinstance(e, list) and e]   # never modified
        self.idx = 0
        self.setup(0)

    def setup(self, k):
        """Rebuild the position after the first k events (a fresh board, replayed without animation)."""
        rec = self.rec
        info = {"variant": rec["variant"], "teams": rec.get("teams", False), "names": rec.get("names"),
                "elo": rec.get("elo", 900)}
        events = self.saved_events
        SpecGame4P.__init__(self, self.glyphs, info, pipe_pair()[0])     # a fresh board (and a fresh self.events)
        self.title = (rec.get("title") or "Replay - " + dict(VARIANTS).get(rec["variant"], ""))[:22]
        self.idx = max(0, min(len(events), k))
        self.replay(events[:self.idx], None)

    def goto(self, k):
        self.setup(k)

    def subtitle(self):
        return "Move %d of %d  -  %s" % (self.idx, len(self.saved_events), self.rec.get("date", ""))

    def update(self):
        pass

    def replay_key(self, e):
        k = {pygame.K_LEFT: -1, pygame.K_RIGHT: 1, pygame.K_UP: -4, pygame.K_DOWN: 4}.get(e.key)
        if k:
            self.goto(self.idx + k)
        elif e.key == pygame.K_HOME:
            self.goto(0)
        elif e.key == pygame.K_END:
            self.goto(len(self.saved_events))
        else:
            return False
        return True

    def buttons(self):
        return [("Menu", pygame.Rect(760, 650, 205, 40)),
                ("Rename" if self.saved_path else "Save", pygame.Rect(975, 650, 205, 40))] + self.NAV

    def press(self, label):
        jumps = {"|<": 0, "<": self.idx - 1, ">": self.idx + 1, ">|": len(self.saved_events)}
        if label in jumps:
            self.goto(jumps[label])
        return label

    def draw_log(self, s, px, y):
        self.draw_moves(s, px, y, 590)


# ----------------------------------------------------------------------------
# Ratings (Elo, one per 2-player mode, for rated LAN games) and the game history
# ----------------------------------------------------------------------------
RATED_VARIANTS = ("normal", "blitz", "military", "army", "fullarmy")
START_RATING = 1200
HISTORY_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "chess_history.json")
HISTORY_KEEP = 100


def rating_rec(v):
    r = (load_settings().get("ratings") or {}).get(v)
    return r if isinstance(r, dict) and isinstance(r.get("r"), int) else {"r": START_RATING, "n": 0}


def rating_of(v):
    return rating_rec(v)["r"]


def rated_wanted():
    return load_settings().get("rated", True) is not False


def elo_delta(my, opp, score, games):
    k = 40 if games < 10 else 24
    return int(round(k * (score - 1 / (1 + 10 ** ((opp - my) / 400)))))


def apply_rating(v, opp, score):
    cur = dict(rating_rec(v))
    d = elo_delta(cur["r"], opp, score, cur["n"])
    cur["r"], cur["n"] = max(100, cur["r"] + d), cur["n"] + 1
    ratings = dict(load_settings().get("ratings") or {})
    ratings[v] = cur
    save_settings(ratings=ratings)
    return d


def rated_started(g):
    """A rated game counts as a loss until it ends normally, so quitting mid-game can't dodge a loss."""
    save_settings(rated_pending={"variant": g.variant, "opp": g.opp_rating, "name": g.opp_name,
                                 "date": time.strftime("%Y-%m-%d %H:%M"), "pid": os.getpid()})


def pid_running(pid):
    """Is that program still running?  (So a second copy of the game doesn't count your live game as left.)"""
    if not isinstance(pid, int) or pid == os.getpid():
        return False
    if os.name == "nt":
        try:
            import ctypes
            h = ctypes.windll.kernel32.OpenProcess(0x1000, False, pid)      # PROCESS_QUERY_LIMITED_INFORMATION
            if not h:
                return False
            code = ctypes.c_ulong()
            ctypes.windll.kernel32.GetExitCodeProcess(h, ctypes.byref(code))
            ctypes.windll.kernel32.CloseHandle(h)
            return code.value == 259                                          # STILL_ACTIVE
        except Exception:
            return False
    try:
        os.kill(pid, 0)
    except PermissionError:
        return True
    except OSError:
        return False
    try:                                   # Linux: a finished program its parent hasn't cleaned up yet ("zombie")
        with open("/proc/%d/stat" % pid) as f:
            return f.read().rsplit(")", 1)[1].split()[0] != "Z"
    except (OSError, IndexError):
        return True


def clear_pending():
    d = load_settings()
    if d.pop("rated_pending", None) is not None:
        try:
            with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
                json.dump(d, f, indent=2)
        except OSError:
            pass


def settle_pending():
    p = load_settings().get("rated_pending")
    if not isinstance(p, dict) or p.get("variant") not in RATED_VARIANTS or pid_running(p.get("pid")):
        return
    clear_pending()
    try:
        opp = int(p.get("opp"))
    except (TypeError, ValueError):
        opp = START_RATING
    d = apply_rating(p["variant"], opp, 0)
    add_history({"date": p.get("date") or time.strftime("%Y-%m-%d %H:%M"), "variant": p["variant"], "kind": 2,
                 "mode": "lan", "opp": str(p.get("name") or "?")[:20], "result": "Left a rated game",
                 "outcome": "loss", "rated": True, "delta": d, "rating": rating_of(p["variant"]), "rec": None})


def load_history():
    try:
        with open(HISTORY_FILE, encoding="utf-8") as f:
            h = json.load(f)
        return [x for x in h if isinstance(x, dict)] if isinstance(h, list) else []
    except (OSError, ValueError):
        return []


def add_history(entry):
    h = load_history()
    h.append(entry)
    try:
        write_record(HISTORY_FILE, h[-HISTORY_KEEP:])
    except (OSError, TypeError, ValueError) as exc:
        print("couldn't write the game history:", exc)


def clear_history():
    try:
        write_record(HISTORY_FILE, [])
    except OSError:
        pass


def outcome2(result, me):
    """win / loss / draw for the player on this computer ("" if unknown)."""
    r = str(result or "")
    if re.search(r"draw|stalemate", r, re.I):
        return "draw"
    if re.search(r"you win|opponent resigned|opponent disconnected|opponent ran out", r, re.I):
        return "win"
    if re.search(r"you resigned|you lost", r, re.I):
        return "loss"
    m = re.search(r"(White|Black) wins", r)
    if m and me in (1, -1):
        return "win" if (m.group(1) == "White") == (me == 1) else "loss"
    return ""


def outcome4(g):
    r = str(g.result or "")
    if re.search(r"your team wins|you win", r, re.I):
        return "win"
    if re.search(r"draw|tie", r, re.I):
        return "draw"
    me = PLAYER_NAMES[g.human] if 0 <= getattr(g, "human", -1) <= 3 else None
    if me and re.search(r"\b%s\b[^-]*\bwin" % me, r):
        return "win"
    return "loss" if r else ""


def note_finished(g):
    """Called every frame for the game on screen (and a set-aside tournament match): adds each finished game to
    the history once, and updates the rating after a rated game."""
    if g is None or not getattr(g, "result", None) or getattr(g, "hist_done", False) or getattr(g, "dead", False):
        return
    if getattr(g, "is_replay", False) or getattr(g, "no_history", False) or \
            isinstance(g, (AnalysisView, SpecGame2P, SpecGame4P)):
        return
    g.hist_done = True
    try:
        rec = game_record(g)
    except Exception as exc:                     # never let the history break a game
        print("couldn't record the game:", exc)
        return
    four = rec["kind"] == 4
    n_moves = len([e for e in rec.get("events", []) if e and e[0] == "m"]) if four else len(rec.get("moves", []))
    rated = getattr(g, "rated", False)
    if not n_moves and not rated:
        return
    net = isinstance(g, (NetGame2P, NetGame4P))
    mode = ("tournament" if getattr(g, "tournament", False) else "lan") if net else "bot"
    h = {"date": time.strftime("%Y-%m-%d %H:%M"), "variant": rec["variant"], "kind": rec["kind"], "mode": mode,
         "result": str(g.result)[:70], "rated": False, "rec": rec}
    if four:
        h["opp"] = ", ".join(str(n) for i, n in enumerate(rec.get("names", [])) if i != g.human) if net \
            else "bots %d" % g.elo
        h["outcome"] = outcome4(g)
    else:
        h["opp"] = g.opp_name if net else "Bot %d" % g.elo
        h["outcome"] = outcome2(g.result, g.human)
    if rated:
        clear_pending()
        if n_moves < 2 or not h["outcome"]:
            h["result"] += "  (aborted - unrated)"
        else:
            before = rating_of(g.variant)
            d = apply_rating(g.variant, g.opp_rating, {"win": 1, "draw": 0.5, "loss": 0}[h["outcome"]])
            h.update(rated=True, delta=d, rating=rating_of(g.variant))
            g.rating_note = "Rating %d -> %d (%+d)" % (before, h["rating"], d)
            if hasattr(g, "chat_add"):
                g.chat_add(None, "%s rating: %s" % (dict(VARIANTS)[g.variant], g.rating_note), MUTED)
    add_history(h)


def open_replay(glyphs, rec, path=None):
    if rec.get("kind") == 4 or rec.get("variant") in LAN4_VARIANTS:
        return Replay4View(glyphs, rec, path)
    return ReplayView(glyphs, rec, path)


class TextPrompt:
    """A small modal box for typing a name (saving / renaming a game)."""
    BOX = pygame.Rect(WIN_W // 2 - 280, H // 2 - 95, 560, 190)
    OK = pygame.Rect(WIN_W // 2 + 30, H // 2 + 40, 130, 40)
    CANCEL = pygame.Rect(WIN_W // 2 + 170, H // 2 + 40, 100, 40)
    MAX = 50

    def __init__(self, title, value, on_ok, ok_label="Save"):
        self.title, self.value, self.on_ok, self.done = title, value[:self.MAX], on_ok, False
        self.ok_label = ok_label

    def finish(self, ok):
        self.done = True
        if ok:
            self.on_ok("".join(ch for ch in self.value if ch.isprintable()).strip())

    def key(self, e):
        if e.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
            self.finish(True)
        elif e.key == pygame.K_ESCAPE:
            self.finish(False)
        elif e.key == pygame.K_BACKSPACE:
            self.value = self.value[:-1]
        elif e.unicode and e.unicode.isprintable() and len(self.value) < self.MAX:
            self.value += e.unicode

    def click(self, pos):
        if self.OK.collidepoint(pos):
            self.finish(True)
        elif self.CANCEL.collidepoint(pos):
            self.finish(False)

    def draw(self, s):
        shade = pygame.Surface((WIN_W, H), pygame.SRCALPHA)
        shade.fill((0, 0, 0, 140))
        s.blit(shade, (0, 0))
        b = self.BOX
        pygame.draw.rect(s, (30, 28, 26), b, border_radius=14)
        pygame.draw.rect(s, ACCENT, b, 2, border_radius=14)
        text(s, self.title, 30 if len(self.title) < 34 else 24, (b.x + 22, b.y + 18), TEXT)
        r = pygame.Rect(b.x + 22, b.y + 62, b.w - 44, 46)
        pygame.draw.rect(s, (20, 18, 16), r, border_radius=8)
        pygame.draw.rect(s, ACCENT, r, 2, border_radius=8)
        caret = "|" if int(time.time() * 2) % 2 else ""
        shown = self.value
        while shown and font(28).size(shown + "|")[0] > r.w - 20:
            shown = shown[1:]
        text(s, shown + caret, 28, (r.x + 10, r.y + 12))
        text(s, "Enter = %s   Esc = cancel" % self.ok_label.lower(), 18, (b.x + 22, b.bottom - 40), MUTED)
        button(s, self.OK, self.ok_label)
        button(s, self.CANCEL, "Cancel")


def collections():
    c = load_settings().get("collections")
    return [x for x in c if isinstance(x, str) and x] if isinstance(c, list) else []


def add_collection(name):
    c = collections()
    if name and name not in c:
        save_settings(collections=c + [name])


def clean_collection(n):
    return "".join(ch for ch in str(n or "") if ch.isprintable()).strip()[:24]


class SavedGamesScreen:
    """The saved games (main menu > Saved games), sorted into collections: All / Unsorted / your own."""
    ROW_Y, ROW_H, PER_PAGE = 168, 54, 9
    BACK = pygame.Rect(80, 680, 200, 50)
    PREV = pygame.Rect(560, 680, 160, 50)
    NEXT = pygame.Rect(740, 680, 160, 50)
    COLL_RENAME = pygame.Rect(690, 128, 100, 30)
    COLL_DELETE = pygame.Rect(800, 128, 100, 30)

    def __init__(self, app):
        self.app = app
        self.all, self.games, self.page, self.confirm = [], [], 0, None
        self.coll = None                       # None = All, "" = Unsorted, else a collection's name
        self.colls, self.tab_off, self.confirm_coll = [], 0, False

    def open(self):
        self.page, self.confirm, self.confirm_coll = 0, None, False
        self.refresh(reload=True)
        self.app.state = "saved"

    def refresh(self, reload=False):
        if reload:
            self.all = load_saved_games()
        for _, rec in self.all:
            if rec.get("collection"):
                add_collection(rec["collection"])
        self.colls = collections()
        if self.coll and self.coll not in self.colls:
            self.coll = None
        self.games = self.all if self.coll is None else \
            [(p, r) for p, r in self.all if (r.get("collection") or "") == self.coll]
        self.page = min(self.page, max(0, (len(self.games) - 1) // self.PER_PAGE))

    def tabs(self):
        """[(value, label, rect)]: All, Unsorted, up to 4 collections, > (more), + New."""
        items = [(None, "All"), ("", "Unsorted")] + [(c, c) for c in self.colls[self.tab_off:self.tab_off + 4]]
        out = [(v, l, pygame.Rect(80 + i * 122, 84, 114, 36)) for i, (v, l) in enumerate(items)]
        x = 80 + len(out) * 122
        if len(self.colls) > 4:
            out.append(("\x00more", ">", pygame.Rect(x, 84, 40, 36)))
            x += 48
        out.append(("\x00new", "+ New", pygame.Rect(x, 84, 100, 36)))
        return out

    def rows(self):
        start = self.page * self.PER_PAGE
        out = []
        for k, (path, rec) in enumerate(self.games[start:start + self.PER_PAGE]):
            y = self.ROW_Y + k * self.ROW_H
            out.append((path, rec, pygame.Rect(80, y, 480, self.ROW_H - 8), pygame.Rect(570, y + 6, 105, 34),
                        pygame.Rect(685, y + 6, 105, 34), pygame.Rect(800, y + 6, 100, 34)))
        return out

    def write(self, path, rec):
        try:
            write_record(path, rec)
        except OSError as exc:
            print("couldn't update the saved game:", exc)

    def move_to(self, path, rec):
        def ok(name):
            c = clean_collection(name)
            add_collection(c)
            rec["collection"] = c
            self.write(path, rec)
            self.refresh()
        self.app.prompt = TextPrompt("Move to collection (empty = Unsorted)", rec.get("collection") or "", ok, "Move")

    def new_collection(self):
        def ok(name):
            c = clean_collection(name)
            if c:
                add_collection(c)
                self.coll, self.page = c, 0
                self.refresh()
        self.app.prompt = TextPrompt("New collection name", "", ok, "Create")

    def rename_collection(self):
        old = self.coll

        def ok(name):
            c = clean_collection(name)
            if not c or c == old:
                return
            for path, rec in self.all:
                if rec.get("collection") == old:
                    rec["collection"] = c
                    self.write(path, rec)
            names = []
            for x in collections():
                x = c if x == old else x
                if x not in names:
                    names.append(x)
            save_settings(collections=names)
            self.coll = c
            self.refresh()
        self.app.prompt = TextPrompt("Rename collection", old, ok, "Rename")

    def delete_collection(self):
        old = self.coll
        for path, rec in self.all:
            if rec.get("collection") == old:
                rec["collection"] = ""
                self.write(path, rec)
        save_settings(collections=[x for x in collections() if x != old])
        self.coll, self.confirm_coll = None, False
        self.refresh()

    def click(self, pos):
        if self.BACK.collidepoint(pos):
            self.app.state = "home"
            return
        for v, _, r in self.tabs():
            if r.collidepoint(pos):
                self.confirm, self.confirm_coll = None, False
                if v == "\x00more":
                    self.tab_off = 0 if self.tab_off + 4 >= len(self.colls) else self.tab_off + 4
                elif v == "\x00new":
                    self.new_collection()
                else:
                    self.coll, self.page = v, 0
                    self.refresh()
                return
        if self.coll:
            if self.COLL_RENAME.collidepoint(pos):
                self.confirm_coll = False
                self.rename_collection()
                return
            if self.COLL_DELETE.collidepoint(pos):
                if self.confirm_coll:
                    self.delete_collection()
                else:
                    self.confirm_coll = True
                return
        self.confirm_coll = False
        pages = max(1, (len(self.games) + self.PER_PAGE - 1) // self.PER_PAGE)
        if self.PREV.collidepoint(pos) and self.page > 0:
            self.page -= 1
        elif self.NEXT.collidepoint(pos) and self.page < pages - 1:
            self.page += 1
        for path, rec, row, move, rename, delete in self.rows():
            if move.collidepoint(pos):
                self.confirm = None
                self.move_to(path, rec)
                return
            if rename.collidepoint(pos):
                self.confirm = None
                self.app.prompt = TextPrompt("Rename saved game", rec.get("title") or auto_title(rec),
                                             lambda name, path=path, rec=rec: self.rename(path, rec, name))
                return
            if delete.collidepoint(pos):
                if self.confirm == path:                       # second click deletes
                    try:
                        os.remove(path)
                    except OSError:
                        pass
                    self.all = [g for g in self.all if g[0] != path]
                    self.confirm = None
                    self.refresh()
                else:
                    self.confirm = path
                return
            if row.collidepoint(pos):
                self.confirm = None
                try:
                    self.app.begin_net_game(open_replay(self.app.glyphs, rec, path))
                except (KeyError, TypeError, ValueError, IndexError) as exc:
                    print("couldn't open that game:", exc)
                return
        self.confirm = None

    def rename(self, path, rec, name):
        rec["title"] = name or auto_title(rec)
        self.write(path, rec)

    def draw(self, s):
        s.fill(BG)
        text(s, "SAVED GAMES", 56, (W // 2, 40), TEXT, center=True)
        for v, label, r in self.tabs():
            button(s, r, label if len(label) <= 11 else label[:10] + ".", v == self.coll)
        if not self.games:
            text(s, "No saved games yet." if self.coll is None else "Nothing in %s yet." % (self.coll or "Unsorted"),
                 34, (W // 2, 330), MUTED, center=True)
            text(s, "Press Save when a game ends (or in Game history) to keep it here." if self.coll is None else
                 "Use Move on a game to put it in this collection.", 22, (W // 2, 370), MUTED, center=True)
        else:
            where = "" if self.coll is None else (self.coll or "Unsorted") + ": "
            text(s, "%s%d games - click one to replay it" % (where, len(self.games)), 20, (80, 136), MUTED)
        if self.coll:
            button(s, self.COLL_RENAME, "Rename")
            button(s, self.COLL_DELETE, "Delete?" if self.confirm_coll else "Delete", self.confirm_coll)
        mouse = mouse_pos()
        for path, rec, row, move, rename, delete in self.rows():
            pygame.draw.rect(s, (44, 42, 39) if row.collidepoint(mouse) else (28, 26, 24), row, border_radius=8)
            text(s, (rec.get("title") or auto_title(rec))[:30], 24, (row.x + 12, row.y + 4))
            n_moves = len(rec.get("moves") or [e for e in rec.get("events", []) if e and e[0] == "m"])
            sub = "%s   %s   %s   %d moves%s" % (rec.get("date", ""), dict(VARIANTS).get(rec["variant"], ""),
                                                rec.get("result", ""), n_moves,
                                                "" if rec.get("analysis") or rec.get("kind") == 4 else
                                                "  (not analyzed)")
            text(s, sub[:62], 17, (row.x + 12, row.y + 27), MUTED)
            if self.coll is None and rec.get("collection"):
                text(s, rec["collection"][:14], 18, (row.right - 10, row.y + 6), ACCENT, right=True)
            else:
                an = rec.get("analysis") or []
                x = row.right - 12
                for name, col in reversed(REVIEW_CATS):            # blunders / mistakes at a glance
                    if name not in ("Blunder", "Miss", "Mistake", "Inaccuracy", "Brilliant"):
                        continue
                    c = sum(1 for a in an if a and a[0] == name)
                    if c:
                        r = text(s, str(c), 20, (x, row.y + 6), col, right=True)
                        x = r.x - 22
                        draw_badge(s, name, (x + 10, row.y + 15), 8)
                        x -= 8
            button(s, move, "Move")
            button(s, rename, "Rename")
            button(s, delete, "Delete?" if self.confirm == path else "Delete", self.confirm == path)
        pages = max(1, (len(self.games) + self.PER_PAGE - 1) // self.PER_PAGE)
        if pages > 1:
            text(s, "Page %d of %d" % (self.page + 1, pages), 22, (540, 696), MUTED, right=True)
            button(s, self.PREV, "Previous", enabled=self.page > 0)
            button(s, self.NEXT, "Next", enabled=self.page < pages - 1)
        button(s, self.BACK, "Back")


OUT_COL = {"win": (130, 200, 110), "loss": (220, 120, 90), "draw": (200, 190, 120)}
MODE_LABEL = {"bot": "vs bot", "lan": "LAN", "tournament": "tournament", "online": "online"}


class HistoryScreen:
    """Main menu > History: every finished game (the last 100), with the result and rating change."""
    ROW_Y, ROW_H, PER_PAGE = 160, 54, 9
    BACK = pygame.Rect(80, 680, 200, 50)
    CLEAR = pygame.Rect(300, 680, 200, 50)
    PREV = pygame.Rect(560, 680, 160, 50)
    NEXT = pygame.Rect(740, 680, 160, 50)

    def __init__(self, app):
        self.app = app
        self.items, self.page, self.confirm_clear = [], 0, False

    def open(self):
        self.items, self.page, self.confirm_clear = list(reversed(load_history())), 0, False
        self.app.state = "history"

    def rows(self):
        start = self.page * self.PER_PAGE
        return [(h, pygame.Rect(80, self.ROW_Y + k * self.ROW_H, 700, self.ROW_H - 8),
                 pygame.Rect(790, self.ROW_Y + k * self.ROW_H + 6, 110, 34))
                for k, h in enumerate(self.items[start:start + self.PER_PAGE])]

    def click(self, pos):
        if self.BACK.collidepoint(pos):
            self.app.state = "home"
            return
        if self.CLEAR.collidepoint(pos) and self.items:
            if self.confirm_clear:
                clear_history()
                self.items, self.page, self.confirm_clear = [], 0, False
            else:
                self.confirm_clear = True
            return
        self.confirm_clear = False
        pages = max(1, (len(self.items) + self.PER_PAGE - 1) // self.PER_PAGE)
        if self.PREV.collidepoint(pos) and self.page > 0:
            self.page -= 1
        elif self.NEXT.collidepoint(pos) and self.page < pages - 1:
            self.page += 1
        for h, row, save in self.rows():
            rec = h.get("rec")
            if not isinstance(rec, dict):
                continue
            if save.collidepoint(pos):
                self.app.save_record_prompt(dict(rec))
                return
            if row.collidepoint(pos):
                self.app.open_record(dict(rec), None, "history")
                return

    def draw(self, s):
        s.fill(BG)
        text(s, "GAME HISTORY", 64, (W // 2, 50), TEXT, center=True)
        tally = {"win": 0, "loss": 0, "draw": 0}
        for h in self.items:
            if h.get("outcome") in tally:
                tally[h["outcome"]] += 1
        rated = ["%s %d (%d)" % (dict(VARIANTS)[v], rating_of(v), rating_rec(v)["n"]) for v in RATED_VARIANTS
                 if rating_rec(v)["n"]]
        text(s, "Ratings:  " + ("   ".join(rated) if rated else
                               "none yet - play a rated LAN game (everyone starts at %d)" % START_RATING),
             21, (80, 92), TEXT)
        if self.items:
            text(s, "%d recent games   -   %d won, %d lost, %d drawn   -   click one to replay it"
                 % (len(self.items), tally["win"], tally["loss"], tally["draw"]), 20, (80, 122), MUTED)
        else:
            text(s, "No games yet.", 34, (W // 2, 330), MUTED, center=True)
            text(s, "Every game you finish shows up here (the last %d)." % HISTORY_KEEP, 22, (W // 2, 370), MUTED,
                 center=True)
        mouse = mouse_pos()
        for h, row, save in self.rows():
            has_rec = isinstance(h.get("rec"), dict)
            pygame.draw.rect(s, (44, 42, 39) if has_rec and row.collidepoint(mouse) else (28, 26, 24), row,
                             border_radius=8)
            res = {"win": "Won", "loss": "Lost", "draw": "Draw"}.get(h.get("outcome"), "")
            if res:
                text(s, res, 24, (row.x + 12, row.y + 4), OUT_COL[h["outcome"]])
            text(s, ("vs " + str(h.get("opp", "?")))[:34], 24, (row.x + (86 if res else 12), row.y + 4))
            if h.get("rated"):
                d = int(h.get("delta", 0))
                text(s, "%+d  (%s)" % (d, h.get("rating", "")), 22, (row.right - 12, row.y + 5),
                     OUT_COL["win" if d >= 0 else "loss"], right=True)
            elif h.get("mode") == "lan":
                text(s, "unrated", 19, (row.right - 12, row.y + 7), MUTED, right=True)
            sub = "%s   %s   %s   %s" % (h.get("date", ""), dict(VARIANTS).get(h.get("variant"), ""),
                                         MODE_LABEL.get(h.get("mode"), ""), h.get("result", ""))
            text(s, sub[:86], 18, (row.x + 12, row.y + 27), MUTED)
            if has_rec:
                button(s, save, "Save")
        pages = max(1, (len(self.items) + self.PER_PAGE - 1) // self.PER_PAGE)
        if pages > 1:
            text(s, "Page %d of %d" % (self.page + 1, pages), 22, (540, 696), MUTED, right=True)
            button(s, self.PREV, "Previous", enabled=self.page > 0)
            button(s, self.NEXT, "Next", enabled=self.page < pages - 1)
        button(s, self.BACK, "Back")
        if self.items:
            button(s, self.CLEAR, "Clear all?" if self.confirm_clear else "Clear history", self.confirm_clear)


# ----------------------------------------------------------------------------
# Random LAN match: find another searcher by checking which devices on the network have port 5556 open
# ----------------------------------------------------------------------------
RANDOM_PORT = 5556              # open only while you are searching for a random match
SCAN_TIMEOUT = 0.4              # seconds to wait for each device during a scan
SCAN_EVERY = 4.0                # seconds between scans while nobody has been found


def lan_scan_targets(port):
    """Every other address on this computer's local networks (each treated as a /24)."""
    mine = set([local_ip()] + all_local_ips())
    out = []
    for ip in sorted(mine):
        if not is_local_address(ip) or ip.startswith("127."):
            continue
        base = ip.rsplit(".", 1)[0]
        out += [("%s.%d" % (base, n), port) for n in range(1, 255) if "%s.%d" % (base, n) not in mine]
    return list(dict.fromkeys(out))


def scan_open(targets, timeout=SCAN_TIMEOUT, workers=64):
    """The targets that accept a TCP connection (checked in parallel)."""
    from concurrent.futures import ThreadPoolExecutor

    def probe(t):
        try:
            socket.create_connection(t, timeout=timeout).close()
            return t
        except OSError:
            return None
    with ThreadPoolExecutor(max_workers=workers) as pool:
        return [t for t in pool.map(probe, targets) if t]


class RandomMatch:
    """LAN Play > Random match.  While searching, the game listens on port 5556 and checks every device on the
    local network for that port; two searchers that find each other play straight away over that connection."""
    LAN_BTN = pygame.Rect(600, 196, 300, 50)
    RATED_BTN = pygame.Rect(W // 2 - 150, 430, 300, 40)
    BACK = pygame.Rect(80, 680, 200, 50)
    HELLO_TIMEOUT = 4.0
    port = RANDOM_PORT
    scan_hosts = None                 # tests set a fixed list of (ip, port) to check

    def __init__(self, app):
        self.app = app
        self.mode = None              # None | "lan"
        self.status, self.status_ok = "", True
        self.uid = random.getrandbits(48)
        self.listener = None
        self.incoming = []            # [(Peer, since)] searchers who connected to us, waiting for their hello
        self.out = None               # our attempt: "connecting" | (Peer, since)
        self.found, self.tried = [], {}
        self.scanning, self.next_scan, self.scanned = False, 0.0, 0
        self.results = queue.Queue()

    def variant(self):
        return self.app.variant

    def ok_variant(self):
        return self.app.variant in LAN_VARIANTS

    def say(self, msg, ok=True):
        self.status, self.status_ok = msg, ok

    def hello(self):
        m = {"type": "rq_hello", "proto": NET_PROTO, "id": self.uid, "name": my_name(), "variant": self.variant(),
             "rated": rated_wanted()}
        if rated_wanted():
            m["rating"] = rating_of(self.variant())
        return m

    # ---- start / stop
    def start_lan(self):
        if not self.ok_variant():
            return self.say("Random matches are 2-player only - pick a 2-player mode in the menu.", False)
        try:
            self.listener = Listener(self.port)
        except OSError as exc:
            return self.say("Can't search: port %d is in use (%s)" % (self.port, exc.strerror or exc), False)
        self.mode, self.found, self.tried, self.next_scan = "lan", [], {}, 0.0
        self.say("Searching your network...")

    def stop(self, msg=""):
        if self.listener:
            self.listener.stop()
        for p, _ in self.incoming:
            p.close()
        if isinstance(self.out, tuple):
            self.out[0].close()
        self.listener, self.incoming, self.out, self.mode = None, [], None, None
        self.say(msg)

    def begin(self, peer, side, opp, opp_rating=None):
        if isinstance(self.out, tuple) and self.out[0] is peer:
            self.out = None           # the game owns this connection now
        self.incoming = [(p, t) for p, t in self.incoming if p is not peer]
        self.stop("")
        ok = rated_wanted() and isinstance(opp_rating, (int, float)) and not isinstance(opp_rating, bool)
        game = NetGame2P(self.app.glyphs, self.variant(), side, peer, opp, back_to="random",
                         opp_rating=opp_rating if ok else None)
        self.app.inbox.decline_all()
        self.app.begin_net_game(game)

    # ---- background work
    def _scan(self):
        targets = self.scan_hosts if self.scan_hosts is not None else lan_scan_targets(self.port)
        self.results.put(("scan", len(targets), scan_open(targets)))

    def _connect(self, target):
        try:
            self.results.put(("conn", target, socket.create_connection(target, timeout=4)))
        except OSError:
            self.results.put(("conn", target, None))

    def valid_hello(self, m):
        return m.get("type") == "rq_hello" and m.get("proto") == NET_PROTO and isinstance(m.get("id"), int) and \
            m["id"] != self.uid                  # (a scan can reach our own port: never play ourselves)

    # ---- per frame
    def pump(self):
        if self.mode != "lan":
            return
        now = time.time()
        while True:
            try:
                kind, a, b = self.results.get_nowait()
            except queue.Empty:
                break
            if kind == "scan":
                self.scanning, self.scanned = False, a
                self.found = [t for t in b if now - self.tried.get(t, 0) > SCAN_EVERY]
                self.next_scan = now + SCAN_EVERY
            elif self.out == "connecting":
                if b is None:
                    self.out = None
                else:
                    b.settimeout(None)
                    p = Peer(b, a)
                    p.send(self.hello())
                    self.out = (p, now)
            elif b is not None:
                b.close()
        # searchers connecting to us
        while self.listener:
            got = self.listener.get()
            if got is None:
                break
            sock, addr = got
            if not self.app.internet.allows(addr[0]):
                sock.close()
                continue
            self.incoming.append((Peer(sock, addr), now))
        for item in list(self.incoming):
            p, since = item
            m = p.get()
            if m is None:
                if now - since > self.HELLO_TIMEOUT:
                    p.close()
                    self.incoming.remove(item)
                continue
            self.incoming.remove(item)
            if not self.valid_hello(m) or m.get("variant") != self.variant() or \
                    (m.get("rated") is True) != rated_wanted():
                p.send({"type": "rq_no", "reason": "different game or mode"})
                p.close()
                continue
            if isinstance(self.out, tuple) or self.out == "connecting":
                if m["id"] > self.uid:           # both found each other: the lower id's connection wins
                    p.send({"type": "rq_no", "reason": "busy"})
                    p.close()
                    continue
                if isinstance(self.out, tuple):
                    self.out[0].close()
                self.out = None
            side = random.choice((1, -1))
            ok = {"type": "rq_ok", "side": -side, "name": my_name()}
            if rated_wanted():
                ok["rating"] = rating_of(self.variant())
            p.send(ok)
            return self.begin(p, side, clean_name(m.get("name", "")) or p.addr, m.get("rating"))
        # our own attempt
        if isinstance(self.out, tuple):
            p, since = self.out
            m = p.get()
            if m is not None:
                if m.get("type") == "rq_ok" and m.get("side") in (1, -1):
                    return self.begin(p, m["side"], clean_name(m.get("name", "")) or p.addr, m.get("rating"))
                p.close()
                self.out = None                  # busy, different mode, or not a chess game: keep looking
            elif now - since > self.HELLO_TIMEOUT:
                p.close()
                self.out = None
        if self.out is None and self.found:
            target = self.found.pop(0)
            self.tried[target] = now
            self.out = "connecting"
            threading.Thread(target=self._connect, args=(target,), daemon=True).start()
        if not self.scanning and self.out is None and not self.found and now >= self.next_scan:
            self.scanning = True
            threading.Thread(target=self._scan, daemon=True).start()
        if self.out is not None:
            self.say("Checking a device on your network that has port %d open..." % self.port)
        elif self.scanning:
            self.say("Searching your network...")
        else:
            self.say("Searching your network... nobody else is searching yet (checked %d devices)" % self.scanned)

    # ---- screen
    def click(self, pos):
        if self.BACK.collidepoint(pos):
            self.stop()
            self.app.state = "online"
        elif self.RATED_BTN.collidepoint(pos) and self.mode is None:
            save_settings(rated=not rated_wanted())
        elif self.LAN_BTN.collidepoint(pos):
            if self.mode == "lan":
                self.stop("Stopped searching.")
            else:
                self.start_lan()

    def key(self, e):
        pass

    def draw(self, s):
        s.fill(BG)
        text(s, "RANDOM MATCH", 64, (W // 2, 50), TEXT, center=True)
        label = dict(VARIANTS)[self.app.variant]
        if self.ok_variant():
            text(s, "Game: %s, random color  (change the mode in the main menu)" % label, 24, (80, 100), MUTED)
        else:
            text(s, "%s is a 4 Player mode - random matches are 2-player only. Pick another mode in the menu."
                 % label, 22, (80, 100), ERR)
        card = pygame.Rect(60, 140, W - 120, 190)
        pygame.draw.rect(s, (30, 28, 26), card, border_radius=12)
        text(s, "On your network", 32, (80, 158), TEXT)
        text(s, "Plays the next person on this network", 22, (80, 196), MUTED)
        text(s, "who is also searching for a random match.", 22, (80, 220), MUTED)
        text(s, "Searching opens port %d and checks the other devices on your network for it." % self.port, 20,
             (80, 270), MUTED)
        text(s, "If nobody finds you, allow Python / TCP port %d through your firewall." % self.port, 20,
             (80, 294), MUTED)
        button(s, self.LAN_BTN, "Stop searching" if self.mode == "lan" else "Find an opponent",
               self.mode == "lan", enabled=self.ok_variant())
        if self.ok_variant():
            button(s, self.RATED_BTN, "Rated (your rating %d)" % rating_of(self.app.variant) if rated_wanted()
                   else "Unrated", rated_wanted(), enabled=self.mode is None)
        if self.status:
            text(s, self.status[:100], 24, (W // 2, 380), ACCENT if self.status_ok else ERR, center=True)
        button(s, self.BACK, "Back")


# ----------------------------------------------------------------------------
# App / menu
# ----------------------------------------------------------------------------
# Display names.  The internal keys stay as they were (they are part of the LAN protocol):
#   "military" = the 9x10 / 17x17 layout, shown as "Army";  "army" = the modern units, shown as "Military".
# ----------------------------------------------------------------------------
# Central server (server/chess_server.py): codes, matchmaking, players online, the daily puzzle.
# Everyone connects OUT to it, so no firewall or router changes are needed.
# ----------------------------------------------------------------------------
DEFAULT_SERVER = ""          # e.g. "203.0.113.5" - the Lightsail server; players can change it in Settings
SERVER_PORT = 8764         # used when the address has no :port
SERVER_PING = 20             # seconds between keep-alive messages


def server_address():
    s = load_settings().get("server")
    return (s if isinstance(s, str) else DEFAULT_SERVER).strip()


def split_server(addr):
    """'host', 'host:port' or 'http://host:port/' -> (host, port)."""
    a = addr.strip()
    for pre in ("ws://", "http://", "wss://", "https://"):
        if a.lower().startswith(pre):
            a = a[len(pre):]
    a = a.split("/")[0]
    if a.startswith("["):                          # [IPv6]:port
        host, _, rest = a[1:].partition("]")
        return host, int(rest[1:]) if rest.startswith(":") and rest[1:].isdigit() else SERVER_PORT
    host, _, port = a.rpartition(":") if a.count(":") == 1 else (a, "", "")
    if not host:
        host, port = a, ""
    return host, int(port) if port.isdigit() else SERVER_PORT


def client_id():
    """A random id that lets the server give you the same code every time."""
    s = load_settings()
    cid = s.get("client_id")
    if not (isinstance(cid, str) and len(cid) >= 16):
        cid = "py-" + "".join(random.choice("abcdefghijklmnopqrstuvwxyz0123456789") for _ in range(24))
        save_settings(client_id=cid)
    return cid


class WSClient:
    """A minimal WebSocket client (frames we send are masked, as the protocol requires)."""

    def __init__(self, host, port, timeout=8):
        self.sock = socket.create_connection((host, port), timeout=timeout)
        key = base64.b64encode(os.urandom(16)).decode("ascii")
        hosthdr = "%s:%d" % ("[%s]" % host if ":" in host else host, port)
        self.sock.sendall(("GET /ws HTTP/1.1\r\nHost: %s\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
                           "Sec-WebSocket-Key: %s\r\nSec-WebSocket-Version: 13\r\n\r\n" % (hosthdr, key)).encode())
        self.buf = b""
        while b"\r\n\r\n" not in self.buf:
            chunk = self.sock.recv(4096)
            if not chunk or len(self.buf) > 16384:
                raise OSError("the server didn't answer")
            self.buf += chunk
        head, self.buf = self.buf.split(b"\r\n\r\n", 1)
        if b" 101 " not in head.split(b"\r\n")[0]:
            raise OSError("that address isn't a Pygame Chess server")
        self.sock.settimeout(None)
        self.lock = threading.Lock()

    def _recv(self, n):
        while len(self.buf) < n:
            chunk = self.sock.recv(65536)
            if not chunk:
                raise OSError("closed")
            self.buf += chunk
        out, self.buf = self.buf[:n], self.buf[n:]
        return out

    def recv(self):
        parts = []
        while True:
            b1, b2 = self._recv(2)
            op, n = b1 & 0x0F, b2 & 0x7F
            if n == 126:
                n = struct.unpack("!H", self._recv(2))[0]
            elif n == 127:
                n = struct.unpack("!Q", self._recv(8))[0]
            data = self._recv(n)
            if op == 0x8:
                raise OSError("closed by the server")
            if op == 0x9:
                self._send(0xA, data)
                continue
            if op in (0x0, 0x1):
                parts.append(data)
                if b1 & 0x80:
                    return b"".join(parts).decode("utf-8", "replace")

    def _send(self, op, payload):
        n = len(payload)
        if n < 126:
            head = struct.pack("!BB", 0x80 | op, 0x80 | n)
        elif n < 65536:
            head = struct.pack("!BBH", 0x80 | op, 0x80 | 126, n)
        else:
            head = struct.pack("!BBQ", 0x80 | op, 0x80 | 127, n)
        mask = os.urandom(4)
        body = bytes(c ^ mask[i % 4] for i, c in enumerate(payload))
        with self.lock:
            self.sock.sendall(head + mask + body)

    def send(self, msg):
        self._send(0x1, json.dumps(msg, separators=(",", ":")).encode("utf-8"))

    def close(self):
        try:
            self.sock.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass
        try:
            self.sock.close()
        except OSError:
            pass


class RelayChannel:
    """A connection to another player through the server.  Looks like a socket to Peer: one JSON message per line."""

    def __init__(self, relay, ch, code):
        self.relay, self.ch, self.code = relay, ch, code
        self.q = queue.Queue()
        self.closed = False

    def setsockopt(self, *args):
        pass

    def settimeout(self, t):
        pass

    def getpeername(self):
        return (self.code, 0)

    def sendall(self, data):
        if self.closed:
            raise OSError("closed")
        for line in data.decode("utf-8").splitlines():
            if line.strip():
                try:
                    msg = json.loads(line)
                except ValueError:
                    continue
                if not self.relay.send({"op": "data", "ch": self.ch, "msg": msg}):
                    raise OSError("lost the server")

    def makefile(self, *args, **kwargs):
        return self._lines()

    def _lines(self):
        while True:
            m = self.q.get()
            if m is None:
                return
            yield json.dumps(m) + "\n"

    def remote_closed(self):
        self.closed = True
        self.q.put(None)

    def shutdown(self, how):
        self.close()

    def close(self):
        if not self.closed:
            self.closed = True
            self.relay.send({"op": "close", "ch": self.ch})
            self.relay.channels.pop(self.ch, None)
            self.q.put(None)


class RelayClient:
    """Stays connected to the server (reconnecting when it drops) and carries every online connection."""

    def __init__(self):
        self.addr = ""
        self.ws = None
        self.state, self.error = "off", ""            # off / connecting / online / error
        self.code, self.online = None, 0
        self.channels = {}                            # channel id -> RelayChannel
        self.next_ch = 1
        self.pending = {}                             # channel id -> [Event, result]
        self.incoming = queue.Queue()                 # (RelayChannel, address) from players connecting to us
        self.events = queue.Queue()                   # ("matched", RelayChannel, message)
        self.players, self.players_at = [], 0
        self.searching = None                         # matchmaking request while we wait
        self.lock = threading.Lock()
        self.wake = threading.Event()
        self.gen = 0
        threading.Thread(target=self._run, daemon=True).start()
        threading.Thread(target=self._keepalive, daemon=True).start()

    def configure(self, addr):
        addr = (addr or "").strip()
        if addr != self.addr:
            self.addr = addr
            self.gen += 1
            self._drop("")
            self.state = "connecting" if addr else "off"
            self.wake.set()

    def is_online(self):
        return self.state == "online"

    def status_text(self):
        if self.state == "off":
            return "No server set - add one in Settings to play online"
        if self.state == "connecting":
            return "Connecting to the server..."
        if self.state == "error":
            return "Can't reach the server (%s) - retrying" % self.error
        return "Online as %s  -  your code: %s  -  %d online" % (my_name(), self.code, self.online)

    def send(self, msg):
        ws = self.ws
        if ws is None:
            return False
        try:
            ws.send(msg)
            return True
        except OSError:
            return False

    def _drop(self, why):
        ws, self.ws = self.ws, None
        if ws:
            ws.close()
        for chan in list(self.channels.values()):
            chan.remote_closed()
        self.channels.clear()
        for ch, p in list(self.pending.items()):
            p[1] = OSError(why or "lost the server")
            p[0].set()
        self.pending.clear()
        self.code = None

    def _run(self):
        backoff = 1
        while True:
            gen, addr = self.gen, self.addr
            if not addr:
                self.wake.wait(5)
                self.wake.clear()
                continue
            try:
                host, port = split_server(addr)
                self.state = "connecting"
                ws = WSClient(host, port)
                ws.send({"op": "hello", "id": client_id(), "name": my_name(), "client": "py", "proto": NET_PROTO})
                self.ws = ws
                while gen == self.gen:
                    m = json.loads(ws.recv())
                    if isinstance(m, dict):
                        self._handle(m)
                    backoff = 1
            except (OSError, ValueError) as exc:
                if gen == self.gen:
                    self.state, self.error = "error", (str(exc) or exc.__class__.__name__)[:60]
                    if isinstance(exc, socket.gaierror):
                        self.error = "unknown address"
                    elif isinstance(exc, ConnectionRefusedError):
                        self.error = "nothing is running there"
                    elif isinstance(exc, socket.timeout):
                        self.error = "no answer"
            if gen == self.gen:
                self._drop("lost the server")
                self.wake.wait(backoff)
                self.wake.clear()
                backoff = min(30, backoff * 2)

    def _keepalive(self):
        while True:
            time.sleep(SERVER_PING)
            if self.ws is not None:
                self.send({"op": "ping"})

    def _handle(self, m):
        op = m.get("op")
        if op == "welcome":
            self.code, self.online, self.state = m.get("code"), int(m.get("online", 1) or 1), "online"
            if self.searching:                        # back after a drop: search again
                self.send(dict(self.searching, op="queue"))
        elif op == "data":
            chan = self.channels.get(m.get("ch"))
            if chan and isinstance(m.get("msg"), dict):
                chan.q.put(m["msg"])
        elif op == "incoming":
            chan = RelayChannel(self, m["ch"], str(m.get("from", "?")))
            self.channels[chan.ch] = chan
            self.incoming.put((chan, ("@" + chan.code, 0)))
        elif op in ("opened", "fail"):
            p = self.pending.pop(m.get("ch"), None)
            if p:
                p[1] = m
                p[0].set()
        elif op == "close":
            chan = self.channels.pop(m.get("ch"), None)
            if chan:
                chan.remote_closed()
        elif op == "players":
            self.players, self.players_at = [p for p in m.get("list", []) if isinstance(p, dict)], time.time()
            self.online = int(m.get("online", self.online) or self.online)
        elif op == "matched":
            self.searching = None
            chan = RelayChannel(self, m["ch"], str(m.get("opp_code", "?")))
            self.channels[chan.ch] = chan
            self.events.put(("matched", chan, m))
        elif op == "error":
            self.error = str(m.get("why", ""))[:80]

    def open(self, code, timeout=10):
        """Connect to the player with that code (blocking; call from a worker thread)."""
        if not self.is_online():
            raise OSError("not connected to the server - check Settings")
        with self.lock:
            ch = self.next_ch
            self.next_ch += 1
        ev = threading.Event()
        p = [ev, None]
        self.pending[ch] = p
        chan = RelayChannel(self, ch, code)
        self.channels[ch] = chan
        if not self.send({"op": "open", "ch": ch, "to": code}):
            self.channels.pop(ch, None)
            raise OSError("lost the server")
        if not ev.wait(timeout):
            self.pending.pop(ch, None)
            self.channels.pop(ch, None)
            raise OSError("the server didn't answer")
        res = p[1]
        if isinstance(res, Exception) or not isinstance(res, dict) or res.get("op") != "opened":
            self.channels.pop(ch, None)
            raise res if isinstance(res, Exception) else OSError(str((res or {}).get("why") or "couldn't connect"))
        return chan

    def who(self):
        self.send({"op": "who"})

    def find_match(self, variant, rated):
        self.searching = {"variant": variant, "rated": bool(rated), "rating": rating_of(variant)}
        self.send(dict(self.searching, op="queue"))

    def cancel_match(self):
        if self.searching:
            self.searching = None
            self.send({"op": "unqueue"})

    def set_status(self, status):
        self.send({"op": "status", "status": status})

    def set_name(self, name):
        self.send({"op": "name", "name": name})


RELAY = None                 # the RelayClient (made by App)


def open_socket(host, port, timeout=8):
    """A connection for Peer: '@code' goes through the server, anything else is a direct TCP connection."""
    if host.startswith("@"):
        if RELAY is None:
            raise OSError("not connected to the server")
        return RELAY.open(host[1:].strip().lower())
    return socket.create_connection((host, port), timeout=timeout)


# ----------------------------------------------------------------------------
# Themes (Settings)
# ----------------------------------------------------------------------------
BOARD_THEMES = [("wood", "Wood", (238, 216, 180), (172, 128, 92)), ("green", "Green", (235, 236, 208), (119, 149, 86)),
                ("blue", "Blue", (222, 230, 236), (120, 150, 178)), ("gray", "Slate", (214, 214, 210), (128, 130, 134)),
                ("purple", "Purple", (232, 222, 242), (146, 116, 178)), ("coral", "Coral", (246, 226, 214),
                                                                         (206, 118, 98))]
# (white fill, white outline, black fill, black outline)
PIECE_THEMES = [("classic", "Classic", ((246, 246, 240), (40, 40, 40), (28, 28, 30), (210, 210, 205))),
                ("ivory", "Ivory & Ebony", ((255, 240, 208), (96, 66, 34), (70, 44, 26), (236, 210, 168))),
                ("ocean", "Ocean", ((228, 244, 255), (24, 66, 118), (26, 64, 126), (196, 224, 255))),
                ("royal", "Gold & Purple", ((246, 206, 84), (92, 62, 6), (88, 44, 132), (238, 210, 120))),
                ("neon", "Neon", ((120, 255, 226), (0, 70, 64), (255, 92, 200), (80, 0, 56))),
                ("mono", "Outline", ((255, 255, 255), (0, 0, 0), (110, 110, 110), (255, 255, 255)))]
PIECE_COLORS = PIECE_THEMES[0][2]


def apply_theme():
    """Use the board and piece colors chosen in Settings (LIGHT / DARK / PIECE_COLORS are read when drawing)."""
    global LIGHT, DARK, PIECE_COLORS
    s = load_settings()
    b = {k: (l, d) for k, _, l, d in BOARD_THEMES}.get(s.get("board_theme"), BOARD_THEMES[0][2:])
    LIGHT, DARK = b
    PIECE_COLORS = {k: c for k, _, c in PIECE_THEMES}.get(s.get("piece_theme"), PIECE_THEMES[0][2])


def piece_colors(white):
    wf, wo, bf, bo = PIECE_COLORS
    return (wf, wo) if white else (bf, bo)


class TextField:
    """A one-line text box (Settings)."""

    def __init__(self, rect, value="", limit=40, hint=""):
        self.rect, self.value, self.limit, self.hint = rect, value, limit, hint
        self.focus = False

    def key(self, e):
        if e.key == pygame.K_BACKSPACE:
            self.value = self.value[:-1]
        elif e.unicode and e.unicode.isprintable() and len(self.value) < self.limit:
            self.value += e.unicode

    def draw(self, s):
        r = self.rect
        pygame.draw.rect(s, (24, 22, 20), r, border_radius=8)
        pygame.draw.rect(s, ACCENT if self.focus else (88, 84, 80), r, 2, border_radius=8)
        caret = "|" if self.focus and int(time.time() * 2) % 2 else ""
        if self.value or self.focus:
            text(s, self.value + caret, 26, (r.x + 10, r.y + (r.h - 18) // 2))
        else:
            text(s, self.hint, 24, (r.x + 10, r.y + (r.h - 16) // 2), MUTED)


class SettingsScreen:
    BACK = pygame.Rect(80, 680, 200, 50)
    NAME = pygame.Rect(80, 120, 360, 46)
    SERVER = pygame.Rect(80, 560, 420, 46)
    SERVER_SAVE = pygame.Rect(512, 560, 150, 46)

    def __init__(self, app):
        self.app = app
        self.name = TextField(self.NAME, "", NAME_MAX, "Your name")
        self.server = TextField(self.SERVER, "", 80, "e.g. 203.0.113.5  (empty = no server)")
        self.note = ""

    def open(self):
        my_name()
        self.name.value = _player_name or ""
        self.server.value = server_address()
        self.name.focus = self.server.focus = False
        self.note = ""
        self.app.state = "settings"

    def board_rects(self):
        return [(k, label, pygame.Rect(80 + n * 140, 236, 130, 46)) for n, (k, label, _, _) in enumerate(BOARD_THEMES)]

    def piece_rects(self):
        return [(k, label, pygame.Rect(80 + (n % 3) * 280, 350 + (n // 3) * 56, 270, 48))
                for n, (k, label, _) in enumerate(PIECE_THEMES)]

    def save_fields(self):
        if self.name.value.strip() != (_player_name or ""):
            set_player_name(self.name.value)
            if RELAY:
                RELAY.set_name(my_name())
        self.name.focus = False

    def save_server(self):
        addr = self.server.value.strip()
        save_settings(server=addr)
        RELAY.configure(addr)
        self.server.focus = False
        self.note = "Saved - connecting..." if addr else "Server removed"

    def leave(self):
        self.save_fields()
        if self.server.value.strip() != server_address():
            self.save_server()
        self.app.state = "home"

    def click(self, pos):
        if self.BACK.collidepoint(pos):
            self.leave()
            return
        for f in (self.name, self.server):
            was = f.focus
            f.focus = f.rect.collidepoint(pos)
            if was and not f.focus and f is self.name:
                self.save_fields()
        if self.SERVER_SAVE.collidepoint(pos):
            self.save_server()
            return
        for k, _, r in self.board_rects():
            if r.collidepoint(pos):
                save_settings(board_theme=k)
                apply_theme()
        for k, _, r in self.piece_rects():
            if r.collidepoint(pos):
                save_settings(piece_theme=k)
                apply_theme()

    def key(self, e):
        f = self.name if self.name.focus else self.server if self.server.focus else None
        if e.key == pygame.K_ESCAPE:
            self.leave()
        elif f is None:
            return
        elif e.key in (pygame.K_RETURN, pygame.K_KP_ENTER, pygame.K_TAB):
            if f is self.name:
                self.save_fields()
            else:
                self.save_server()
        else:
            f.key(e)

    def draw(self, s):
        s.fill(BG)
        text(s, "SETTINGS", 64, (W // 2, 50), TEXT, center=True)
        text(s, "Your name (other players see it)", 24, (80, 96), MUTED)
        self.name.draw(s)
        text(s, "Enter or click elsewhere to save", 18, (452, 134), MUTED)
        st = load_settings()
        text(s, "Board", 28, (80, 204), MUTED)
        for k, label, r in self.board_rects():
            sel = st.get("board_theme", "wood") == k
            button(s, r, "", sel)
            light, dark = {t[0]: t[2:] for t in BOARD_THEMES}[k]
            for i in range(4):
                pygame.draw.rect(s, light if i % 2 == 0 else dark, (r.x + 8 + i * 13, r.y + 10, 13, 26))
            text(s, label, 22, (r.x + 66, r.y + 14), TEXT)
        text(s, "Pieces", 28, (80, 318), MUTED)
        g = self.app.glyphs
        for k, label, r in self.piece_rects():
            sel = st.get("piece_theme", "classic") == k
            button(s, r, "", sel)
            wf, wo, bf, bo = {t[0]: t[2] for t in PIECE_THEMES}[k]
            for n, (fill, edge) in enumerate(((wf, wo), (bf, bo))):
                img = g.get(KNIGHT if n == 0 else QUEEN, fill, edge, 36)
                s.blit(img, img.get_rect(center=(r.x + 26 + n * 34, r.centery)))
            text(s, label, 24, (r.x + 98, r.y + 14), TEXT)
        # a small preview board in the current theme
        px, py, c = 820, 96, 40
        for rr in range(4):
            for cc in range(4):
                pygame.draw.rect(s, LIGHT if (rr + cc) % 2 == 0 else DARK, (px + cc * c, py + rr * c, c, c))
        for (cc, rr, p) in ((0, 0, -ROOK), (1, 0, -KING), (2, 1, -PAWN), (1, 2, KNIGHT), (3, 3, KING), (0, 3, QUEEN)):
            fill, edge = piece_colors(p > 0)
            img = g.get(abs(p), fill, edge, c)
            s.blit(img, img.get_rect(center=(px + cc * c + c // 2, py + rr * c + c // 2)))
        text(s, "Online server", 28, (80, 492), MUTED)
        text(s, "The address of the Pygame Chess server you play through (host or host:port).", 20, (80, 526), MUTED)
        self.server.draw(s)
        button(s, self.SERVER_SAVE, "Save")
        text(s, self.note if self.note and RELAY.state == "off" else RELAY.status_text(), 22, (80, 620),
             ACCENT if RELAY.is_online() else MUTED)
        button(s, self.BACK, "Back")


# ----------------------------------------------------------------------------
# Daily puzzle
# ----------------------------------------------------------------------------
def puzzles_solved():
    p = load_settings().get("puzzles_solved")
    return p if isinstance(p, dict) else {}


class PuzzleGame(Game2P):
    """The daily puzzle: find the solver's moves; the opponent's replies are played for you."""
    back_to = "home"
    no_history = True
    REPLY_DELAY = 0.7

    def __init__(self, glyphs, puzzle):
        super().__init__(glyphs, "normal", ELOS[0], puzzle["turn"])
        self.puzzle = puzzle
        self.solution = [tuple(m) for m in puzzle["solution"]]
        self.title = "Daily puzzle"
        self.reset()

    def reset(self):
        p = self.puzzle
        b = Board("normal")
        b.sq = list(p["sq"])
        b.turn = p["turn"]
        b.castle = frozenset(ch for ch in p.get("castle", "") if ch in "KQkq")
        b.ep = p.get("ep", -1) if isinstance(p.get("ep"), int) else -1
        b.halfmove = 0
        b.kings = {1: b.sq.index(KING), -1: b.sq.index(-KING)}
        b.history = [b.key()]
        self.board, self.legal, self.moves, self.log = b, b.legal(), [], []
        self.step, self.mistakes, self.hints, self.result = 0, 0, 0, None
        self.reply_at, self.note, self.note_col, self.marks = None, "", MUTED, set()
        self.last, self.anim = None, None
        self.cancel()

    def expected_ok(self, m):
        exp = self.solution[self.step]
        if tuple(m) == exp or (m[:2] == exp[:2] and exp[2] == 4 and m[2] == 4):
            return True
        if self.step == len(self.solution) - 1:              # the final move: any checkmate counts
            b = self.board.copy()
            b.make(m)
            return not b.legal() and b.in_check()
        return False

    def play(self, m):
        if self.board.turn == self.human and not self.result:
            if not self.expected_ok(m):
                self.mistakes += 1
                self.note, self.note_col = "Not the move - try again", (220, 120, 90)
                self.cancel()
                return
            self.note, self.note_col = "Correct!" if self.step < len(self.solution) - 1 else "", ACCENT
        self.marks = set()
        super().play(m)
        self.step += 1
        if self.step >= len(self.solution):
            self.result = "Solved!" if not self.mistakes and not self.hints else "Solved"
            solved = puzzles_solved()
            date = self.puzzle.get("date", "")
            if date not in solved:
                solved[date] = {"mistakes": self.mistakes, "hints": self.hints}
                save_settings(puzzles_solved=dict(list(solved.items())[-400:]))
        elif self.board.turn != self.human:
            self.reply_at = time.time() + self.REPLY_DELAY

    def update(self):
        if self.reply_at and time.time() >= self.reply_at and not self.animating():
            self.reply_at = None
            exp = self.solution[self.step]
            mv = next((x for x in self.legal if tuple(x) == exp), None)
            if mv is None and exp[2] in (6, 7, 8):
                mv = exp
            if mv is None:
                self.result, self.note = "This puzzle's solution doesn't fit the position", ""
                return
            super().play(mv)
            self.step += 1

    def check_end(self):
        pass                                                 # the puzzle decides when it's over

    def review_buttons(self):
        return []

    def buttons(self):
        return [("Menu", pygame.Rect(760, 650, 205, 40)), ("Retry", pygame.Rect(975, 650, 205, 40)),
                ("Hint", pygame.Rect(760, 700, 205, 40)), ("Flip board", pygame.Rect(975, 700, 205, 40))]

    def press(self, label):
        if label == "Retry":
            self.reset()
        elif label == "Hint" and not self.result and self.board.turn == self.human:
            self.hints += 1
            self.marks = {self.solution[self.step][0]}
            self.note, self.note_col = "Hint: move the highlighted piece", (200, 190, 120)
        elif label == "Flip board":
            self.flip = not self.flip
        return label

    def subtitle(self):
        p = self.puzzle
        return "%s  -  rating %d" % (p.get("date", ""), p.get("rating", 1200))

    def side_text(self):
        t = self.puzzle.get("title") or ("%s to move" % ("White" if self.human == 1 else "Black"))
        return t[:40]

    def status_text(self):
        if self.result:
            return self.result
        if self.board.turn != self.human:
            return "..."
        return "Your move (%s)" % ("White" if self.human == 1 else "Black")

    def draw_log(self, s, px, y):
        if self.note:
            text(s, self.note, 26, (px, y), self.note_col)
        y += 40
        if self.result:
            extra = [] if self.result == "Solved!" else \
                ["%d wrong move%s" % (self.mistakes, "" if self.mistakes == 1 else "s")] * bool(self.mistakes) + \
                ["%d hint%s" % (self.hints, "" if self.hints == 1 else "s")] * bool(self.hints)
            text(s, "Well done!" + ("  (" + ", ".join(extra) + ")" if extra else ""), 24, (px, y), ACCENT)
            y += 36
        self.draw_moves(s, px, y, 640)

    def draw(self, s):
        super().draw(s)
        if self.result and not self.anim:
            overlay(s, self.result, "Retry to solve it again, or go back to the menu")


def server_get(path):
    """GET a JSON document from the server (blocking)."""
    addr = server_address()
    if not addr:
        raise OSError("No server set - add one in Settings")
    host, port = split_server(addr)
    url = "http://%s:%d%s" % ("[%s]" % host if ":" in host else host, port, path)
    with _NO_PROXY.open(url, timeout=8) as r:
        return json.loads(r.read().decode("utf-8"))


def fetch_puzzle(date):
    """That day's puzzle from the server (blocking)."""
    data = server_get("/api/puzzle?date=" + date)
    p = data.get("puzzle")
    if not p:
        raise OSError("There's no puzzle yet - check back later")
    if not (isinstance(p.get("sq"), list) and len(p["sq"]) == 64 and p.get("turn") in (1, -1) and p.get("solution")):
        raise OSError("The server sent a puzzle this version can't read")
    return p


# ----------------------------------------------------------------------------
# Home screen and the Play online screen
# ----------------------------------------------------------------------------
# ----------------------------------------------------------------------------
# Train: openings, traps and endgames, from either side
# ----------------------------------------------------------------------------
TRAIN = json.loads(r"""
{
 "openings": [
  {
   "id": "italian",
   "name": "Italian Game",
   "about": "Develop fast, aim the bishop at f7, castle, then build the centre slowly with c3 and d3.",
   "line": "e2e4 e7e5 g1f3 b8c6 f1c4 f8c5 c2c3 g8f6 d2d3 d7d6 e1g1 e8g8"
  },
  {
   "id": "ruy",
   "name": "Ruy Lopez",
   "about": "Pressure the knight that defends e5, castle early, and keep the bishop on the a2-g8 diagonal.",
   "line": "e2e4 e7e5 g1f3 b8c6 f1b5 a7a6 b5a4 g8f6 e1g1 f8e7 f1e1 b7b5 a4b3 d7d6 c2c3 e8g8"
  },
  {
   "id": "scotch",
   "name": "Scotch Game",
   "about": "Open the centre at once with d4 and fight for space; Black gets active pieces in return.",
   "line": "e2e4 e7e5 g1f3 b8c6 d2d4 e5d4 f3d4 g8f6 d4c6 b7c6 e4e5 d8e7 d1e2 f6d5 c2c4"
  },
  {
   "id": "najdorf",
   "name": "Sicilian Najdorf",
   "about": "Black trades a wing pawn for White's centre pawn, then a6 keeps White's pieces off b5.",
   "line": "e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6 b1c3 a7a6 c1e3 e7e5 d4b3 c8e6"
  },
  {
   "id": "dragon",
   "name": "Sicilian Dragon",
   "about": "Black fianchettoes the bishop on the long diagonal; White often castles long and attacks.",
   "line": "e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6 b1c3 g7g6 c1e3 f8g7 f2f3 e8g8 d1d2 b8c6"
  },
  {
   "id": "french",
   "name": "French Advance",
   "about": "White grabs space with e5; Black hits the pawn chain at its base with c5 and Qb6.",
   "line": "e2e4 e7e6 d2d4 d7d5 e4e5 c7c5 c2c3 b8c6 g1f3 d8b6 a2a3 c5c4"
  },
  {
   "id": "caro",
   "name": "Caro-Kann Classical",
   "about": "A solid defence: Black develops the light-squared bishop before playing e6.",
   "line": "e2e4 c7c6 d2d4 d7d5 b1c3 d5e4 c3e4 c8f5 e4g3 f5g6 h2h4 h7h6 g1f3 b8d7"
  },
  {
   "id": "scandi",
   "name": "Scandinavian",
   "about": "Black hits e4 at once and brings the queen out early, then tucks it away on a5.",
   "line": "e2e4 d7d5 e4d5 d8d5 b1c3 d5a5 d2d4 g8f6 g1f3 c8f5"
  },
  {
   "id": "qgd",
   "name": "Queen's Gambit Declined",
   "about": "Black keeps the d5 point with e6 and develops calmly; White pins the f6 knight.",
   "line": "d2d4 d7d5 c2c4 e7e6 b1c3 g8f6 c1g5 f8e7 e2e3 e8g8 g1f3 b8d7"
  },
  {
   "id": "slav",
   "name": "Slav Defence",
   "about": "Black supports d5 with c6, takes on c4, and gets the bishop out to f5 before e6.",
   "line": "d2d4 d7d5 c2c4 c7c6 g1f3 g8f6 b1c3 d5c4 a2a4 c8f5 e2e3 e7e6 f1c4 f8b4"
  },
  {
   "id": "london",
   "name": "London System",
   "about": "White sets up the same way against almost anything: Bf4, e3, c3, Nd2 and a solid centre.",
   "line": "d2d4 d7d5 c1f4 g8f6 e2e3 c7c5 c2c3 b8c6 b1d2 e7e6 g1f3 f8d6 f4g3 e8g8 f1d3"
  },
  {
   "id": "kid",
   "name": "King's Indian",
   "about": "Black lets White build a big centre, castles, then strikes back with e5.",
   "line": "d2d4 g8f6 c2c4 g7g6 b1c3 f8g7 e2e4 d7d6 g1f3 e8g8 f1e2 e7e5 e1g1 b8c6 d4d5 c6e7"
  },
  {
   "id": "nimzo",
   "name": "Nimzo-Indian",
   "about": "Black pins the c3 knight to stop e4, ready to give the bishop for the knight.",
   "line": "d2d4 g8f6 c2c4 e7e6 b1c3 f8b4 e2e3 e8g8 f1d3 d7d5 g1f3 c7c5 e1g1"
  },
  {
   "id": "english",
   "name": "English Opening",
   "about": "White controls d5 from the side with c4 and a fianchettoed bishop on g2.",
   "line": "c2c4 e7e5 b1c3 g8f6 g1f3 b8c6 g2g3 d7d5 c4d5 f6d5 f1g2 d5b6 e1g1 f8e7"
  },
  {
   "id": "kga",
   "name": "King's Gambit",
   "about": "White gives a pawn to open the f-file and race ahead in development.",
   "line": "e2e4 e7e5 f2f4 e5f4 g1f3 g7g5 h2h4 g5g4 f3e5 g8f6"
  }
 ],
 "traps": [
  {
   "id": "scholar",
   "name": "Scholar's Mate",
   "trapper": "w",
   "about": "Queen and bishop both hit f7.",
   "setup": "e2e4 e7e5 f1c4 b8c6 d1h5",
   "trap": "g8f6 h5f7",
   "defense": "g7g6|d8e7",
   "trap_note": "Nf6?? attacked the queen but left f7 to fall: Qxf7 is mate.",
   "defense_note": "g6 (or Qe7) blocks the queen's attack on f7 - and White's queen will have to move again."
  },
  {
   "id": "legal",
   "name": "Legal's Mate",
   "trapper": "w",
   "about": "White gives up the queen for a mating net.",
   "setup": "e2e4 e7e5 g1f3 d7d6 f1c4 c8g4 b1c3 g7g6 f3e5",
   "trap": "g4d1 c4f7 e8e7 c3d5",
   "defense": "d6e5",
   "trap_note": "Bxd1?? grabbed the queen, but Bxf7+ and Nd5 mate.",
   "defense_note": "dxe5 takes the knight instead: White wins back the bishop with Qxg4, but there is no mate."
  },
  {
   "id": "petrov",
   "name": "Petrov Copycat Trap",
   "trapper": "w",
   "about": "Copying White's knight grab loses the queen.",
   "setup": "e2e4 e7e5 g1f3 g8f6 f3e5",
   "trap": "f6e4 d1e2 e4f6 e5c6 d8e7 c6e7 f8e7",
   "defense": "d7d6",
   "trap_note": "After Nxe4 and Nf6??, Nc6+ is a discovered check that wins the queen.",
   "defense_note": "d6 first kicks the knight; only then take on e4."
  },
  {
   "id": "shilling",
   "name": "Blackburne Shilling Gambit",
   "trapper": "b",
   "about": "Black leaves e5 hanging - it's bait.",
   "setup": "e2e4 e7e5 g1f3 b8c6 f1c4 c6d4",
   "trap": "f3e5 d8g5 e5f7 g5g2 h1f1 g2e4 c4e2 d4f3",
   "defense": "f3d4|e1g1|c2c3",
   "trap_note": "Nxe5?? walked into Qg5: Black wins the g-pawn, then mates with Nf3.",
   "defense_note": "Nxd4 (or castling, or c3) ignores the bait: Black's gambit just loses time."
  },
  {
   "id": "elephant",
   "name": "Elephant Trap",
   "trapper": "b",
   "about": "The pinned knight on f6 is not really pinned.",
   "setup": "d2d4 d7d5 c2c4 e7e6 b1c3 g8f6 c1g5 b8d7 c4d5 e6d5",
   "trap": "c3d5 f6d5 g5d8 f8b4 d1d2 b4d2 e1d2 e8d8",
   "defense": "e2e3|g1f3",
   "trap_note": "Nxd5?? Nxd5! Bxd8 Bb4+ wins back the queen and Black ends a piece up.",
   "defense_note": "Developing with e3 (or Nf3) keeps the pin and the extra pawn trick never works."
  },
  {
   "id": "noah",
   "name": "Noah's Ark Trap",
   "trapper": "b",
   "about": "White's Ruy Lopez bishop gets trapped by Black's queenside pawns.",
   "setup": "e2e4 e7e5 g1f3 b8c6 f1b5 a7a6 b5a4 d7d6 d2d4 b7b5 a4b3 c6d4 f3d4 e5d4",
   "trap": "d1d4 c7c5 d4d5 c8e6 d5c6 e6d7 c6d5 c5c4 b3c4 b5c4",
   "defense": "b3d5|c2c3",
   "trap_note": "Qxd4?? lets c5 and c4 trap the bishop on b3: White has to give it up for two pawns.",
   "defense_note": "Bd5 (or c3) keeps the bishop out of the pawn net."
  },
  {
   "id": "lasker",
   "name": "Lasker Trap",
   "trapper": "b",
   "about": "In the Albin Countergambit the d4 pawn becomes a monster.",
   "setup": "d2d4 d7d5 c2c4 e7e5 d4e5 d5d4",
   "trap": "e2e3 f8b4 c1d2 d4e3 d2b4 e3f2 e1e2 f2g1n",
   "defense": "g1f3",
   "trap_note": "e3? and Bxb4?? let the pawn run to g1 and promote to a knight with check.",
   "defense_note": "Nf3 develops and attacks d4 - the safe main line."
  },
  {
   "id": "englund",
   "name": "Englund Gambit Trap",
   "trapper": "b",
   "about": "Black's queen hunts White's queenside.",
   "setup": "d2d4 e7e5 d4e5 b8c6 g1f3 d8e7",
   "trap": "c1f4 e7b4 f4d2 b4b2 d2c3 f8b4 d1d2 b4c3 d2c3 b2c1",
   "defense": "d1d5|b1c3|c1g5",
   "trap_note": "Bf4? Qb4+ and Qxb2 - then Bc3?? Bb4! and Qc1 is mate.",
   "defense_note": "Qd5, Nc3 or Bg5 keep b2 safe and White stays a pawn up."
  },
  {
   "id": "kieninger",
   "name": "Kieninger Trap",
   "trapper": "b",
   "about": "A Budapest Gambit trick on the e-file.",
   "setup": "d2d4 g8f6 c2c4 e7e5 d4e5 f6g4 c1f4 b8c6 g1f3 f8b4 b1d2 d8e7 a2a3 g4e5",
   "trap": "a3b4 e5d3",
   "defense": "e2e3",
   "trap_note": "axb4?? Nd3 is mate - the e2 pawn is pinned by the queen on e7.",
   "defense_note": "e3 covers d3, and White is simply better."
  }
 ],
 "endgames": [
  {
   "id": "kqk",
   "name": "Queen checkmate",
   "role": "attack",
   "goal": "mate",
   "limit": 15,
   "fen": "8/8/8/4k3/8/8/8/4K2Q w",
   "about": "Box the king in with the queen (a knight's move away), bring your king up, mate on the edge. Don't stalemate!",
   "side": "w"
  },
  {
   "id": "krk",
   "name": "Rook checkmate",
   "role": "attack",
   "goal": "mate",
   "limit": 30,
   "fen": "8/8/8/4k3/8/8/8/R3K3 w",
   "about": "Use the rook to cut the king off, shrink its box, and use your king to take the opposition.",
   "side": "w"
  },
  {
   "id": "opp_win",
   "name": "Opposition: win it",
   "role": "attack",
   "goal": "win",
   "limit": 25,
   "fen": "8/4k3/8/4K3/4P3/8/8/8 b",
   "about": "The defending king must give way. Get your king two squares in front of your pawn, then push it.",
   "side": "w"
  },
  {
   "id": "opp_hold",
   "name": "Opposition: hold the draw",
   "role": "defend",
   "goal": "draw",
   "hold": 15,
   "fen": "8/4k3/8/4K3/4P3/8/8/8 w",
   "about": "Keep the opposition: when the attacking king moves sideways, mirror it, and go straight back in front of the pawn.",
   "side": "b"
  },
  {
   "id": "square",
   "name": "Rule of the square",
   "role": "defend",
   "goal": "draw",
   "hold": 8,
   "fen": "8/8/8/5k2/P7/8/8/7K b",
   "about": "Step into the pawn's square (pawn to its promotion square) and you catch it in time.",
   "side": "b"
  },
  {
   "id": "lucena",
   "name": "Lucena: build a bridge",
   "role": "attack",
   "goal": "win",
   "limit": 25,
   "fen": "1K6/1P2k3/8/8/8/8/2r5/3R4 w",
   "about": "Put your rook on your 4th rank, walk the king out, and block the checks with the rook (the bridge).",
   "side": "w"
  },
  {
   "id": "philidor",
   "name": "Philidor: third-rank defence",
   "role": "defend",
   "goal": "draw",
   "hold": 20,
   "fen": "4k3/R7/1r6/4PK2/8/8/8/8 b",
   "about": "Keep your rook on your 3rd rank until the pawn advances, then check the king from behind.",
   "side": "b"
  }
 ]
}
""")
PROMO_FL = {"q": 4, "r": 6, "b": 7, "n": 8}


def parse_line(line):
    """'e2e4 g7g6|d8e7 f2g1n' -> [[(from, to, promotion flag or None), alternatives...], ...]"""
    out = []
    for tok in line.split():
        alts = []
        for a in tok.split("|"):
            alts.append(((int(a[1]) - 1) * 8 + ord(a[0]) - 97, (int(a[3]) - 1) * 8 + ord(a[2]) - 97,
                         PROMO_FL.get(a[4:5])))
        out.append(alts)
    return out


def board_from_fen(fen, mirror=False):
    """A normal-chess board from the piece part of a FEN and the side to move (no castling / en passant).
    mirror swaps the colours and flips the board, so a lesson can be played from the other side."""
    rows, turn = fen.split()[0].split("/"), fen.split()[1]
    b = Board("normal")
    b.sq, b.castle, b.ep, b.halfmove, b.cd = [0] * 64, frozenset(), -1, 0, {}
    kinds = {"p": PAWN, "n": KNIGHT, "b": BISHOP, "r": ROOK, "q": QUEEN, "k": KING}
    for k, row in enumerate(rows):
        r, c = 7 - k, 0
        for ch in row:
            if ch.isdigit():
                c += int(ch)
                continue
            b.sq[r * 8 + c] = kinds[ch.lower()] * (1 if ch.isupper() else -1)
            c += 1
    b.turn = 1 if turn == "w" else -1
    if mirror:
        sq = [0] * 64
        for i, p in enumerate(b.sq):
            sq[(7 - i // 8) * 8 + i % 8] = -p
        b.sq, b.turn = sq, -b.turn
    b.kings = {1: b.sq.index(KING), -1: b.sq.index(-KING)}
    b.history = [b.key()]
    return b


def train_done():
    d = load_settings().get("train_done")
    return d if isinstance(d, dict) else {}


def lesson_modes(cat, lesson):
    """The two ways to practise a lesson: (mode, button label)."""
    if cat == "traps":
        tr = "White" if lesson["trapper"] == "w" else "Black"
        vi = "Black" if tr == "White" else "White"
        return [("set", "Set it (%s)" % tr), ("avoid", "Avoid it (%s)" % vi)]
    return [("w", "As White"), ("b", "As Black")]


def material(b, color):
    return sum(VALS[abs(p)] for p in b.sq if p and (p > 0) == (color > 0) and abs(p) != KING)


class TrainGame(Game2P):
    """One lesson.  Openings and traps follow a line: you play your side's moves, the other side's are played for
    you (a wrong move just says so).  Endgames are played against the engine with a goal: mate, win or hold."""
    back_to = "train"
    no_history = True
    REPLY_DELAY = 0.6
    PLAY_ON_ELO = 1300

    def __init__(self, glyphs, cat, lesson, mode):
        self.cat, self.lesson, self.mode = cat, lesson, mode
        if cat == "traps":
            tr = 1 if lesson["trapper"] == "w" else -1
            side = tr if mode == "set" else -tr
        else:
            side = 1 if mode == "w" else -1
        self.mirror = cat == "endgames" and lesson["side"] != mode
        super().__init__(glyphs, "normal", 2300 if cat == "endgames" else self.PLAY_ON_ELO, side)
        self.title = lesson["name"]
        self.reset()

    def key(self):
        return "%s:%s:%s" % (self.cat, self.lesson["id"], self.mode)

    def reset(self):
        self.gen += 1                                   # drops a bot move still being thought about
        self.thinking = False
        les = self.lesson
        if self.cat == "endgames":
            self.board, self.kind = board_from_fen(les["fen"], self.mirror), "end"
            self.diff0 = material(self.board, self.human) - material(self.board, -self.human)
            self.script = []
        else:
            self.board, self.kind = Board("normal"), "line"
            line = les["line"] if self.cat == "openings" else \
                les["setup"] + " " + (les["trap"] if self.mode == "set" else les["defense"])
            self.script = parse_line(line)
        self.legal = self.board.legal()
        self.moves, self.log, self.last, self.result, self.outcome = [], [], None, None, None
        self.step, self.wrong, self.hint_level, self.hint_arrow = 0, 0, 0, None
        self.marks, self.arrows = set(), frozenset()
        self.review, self.show_review = None, False
        self.reply_at = time.time() + self.REPLY_DELAY if self.board.turn != self.human and self.kind == "line" else None
        self.note, self.note_col = self.intro(), MUTED
        self.cancel()

    def intro(self):
        les = self.lesson
        if self.cat == "openings":
            return "Play %s's moves of the %s." % ("White" if self.human == 1 else "Black", les["name"])
        if self.cat == "traps":
            return ("Play the moves that set the trap, then punish the mistake." if self.mode == "set" else
                    "Your opponent is setting a trap. Find the safe move when it comes.")
        g = les["goal"]
        return {"mate": "Checkmate within %d moves." % les.get("limit", 0),
                "win": "Win: promote the pawn or win decisive material within %d moves." % les.get("limit", 0),
                "draw": "Hold the draw for %d moves." % les.get("hold", 0)}[g]

    # -- the scripted line -------------------------------------------------
    @staticmethod
    def matches(m, alt):
        f, t, promo = alt
        if m[0] != f or m[1] != t:
            return False
        if promo is not None:
            return m[2] == promo
        return m[2] not in (6, 7, 8)                   # a promotion counts as the queen unless the line says otherwise

    def line_move(self, alt):
        f, t, promo = alt
        mv = next((m for m in self.legal if m[0] == f and m[1] == t), None)
        if mv is not None and promo is not None:
            mv = (f, t, promo)
        return mv

    def play(self, m):
        if self.kind == "line" and self.board.turn == self.human and not self.result:
            if not any(self.matches(m, a) for a in self.script[self.step]):
                self.wrong += 1
                self.note, self.note_col = "Not this line's move - try again (Hint helps)", (220, 120, 90)
                self.cancel()
                return
        mover = self.board.turn
        super().play(m)
        if self.kind == "line":
            self.result = None                          # the line decides when it's over
            self.step += 1
            self.hint_level, self.hint_arrow, self.marks = 0, None, set()
            if mover == self.human:
                self.note, self.note_col = "Correct!", ACCENT
            if self.step >= len(self.script):
                self.finish_line()
            elif self.board.turn != self.human:
                self.reply_at = time.time() + self.REPLY_DELAY
        elif self.kind == "end":
            self.hint_arrow = None
            self.check_goal()

    def finish_line(self):
        les = self.lesson
        if self.cat == "openings":
            self.result, note = "Line complete!", les["about"]
        elif self.mode == "set":
            self.result, note = "Trap sprung!", les["trap_note"]
        else:
            self.result, note = "Trap avoided!", les["defense_note"]
        self.outcome, self.note, self.note_col = "ok", note, ACCENT
        self.mark_done()

    def mark_done(self):
        d = train_done()
        d[self.key()] = True
        save_settings(train_done=d)

    def update(self):
        if self.kind != "line":
            super().update()
            return
        if not self.reply_at or time.time() < self.reply_at or self.animating() or self.result:
            return
        self.reply_at = None
        mv = self.line_move(self.script[self.step][0])
        if mv is None:
            self.result, self.outcome = "This lesson's line doesn't fit the position", "fail"
            return
        self.play(mv)

    # -- endgames ------------------------------------------------------------
    def time_limit(self):
        return 1.0 if self.kind == "end" else super().time_limit()

    def player_moves(self):
        first = 0 if self.board_start_turn() == self.human else 1
        return len(self.moves[first::2])

    def board_start_turn(self):
        t = 1 if self.lesson["fen"].split()[1] == "w" else -1
        return -t if self.mirror else t

    def check_goal(self):
        les, me, b = self.lesson, self.human, self.board
        g = les["goal"]
        if self.result:                                  # mate, stalemate or a draw rule
            if not self.legal and b.in_check():
                if b.turn == -me:
                    return self.success("Checkmate!")
                return self.fail("You were checkmated")
            return self.success("Draw - you held it! (%s)" % self.result) if g == "draw" else \
                self.fail(self.result)
        if b.turn != me:
            return
        diff, n = material(b, me) - material(b, -me), self.player_moves()
        if g == "win" and diff >= self.diff0 + 400:
            return self.success("You won it - decisive material!")
        if g == "draw" and diff <= self.diff0 - 400:
            return self.fail("The attacker broke through")
        if g in ("mate", "win") and n >= les.get("limit", 99):
            return self.fail("Out of moves (%d)" % les["limit"])
        if g == "draw" and n >= les.get("hold", 99):
            return self.success("You held for %d moves!" % les["hold"])

    def success(self, msg):
        self.result, self.outcome = msg, "ok"
        self.note, self.note_col = "Well done!", ACCENT
        self.mark_done()

    def fail(self, msg):
        self.result, self.outcome = msg, "fail"
        self.note, self.note_col = "Not this time - press Retry and try again.", (220, 120, 90)

    # -- buttons -------------------------------------------------------------
    def hint(self):
        if self.result or self.board.turn != self.human:
            return
        if self.kind == "line":
            alt = self.script[self.step][0]
            self.hint_level += 1
            if self.hint_level == 1:
                self.marks = {alt[0]}
                self.note, self.note_col = "Hint: move the highlighted piece (Hint again shows the move)", \
                    (200, 190, 120)
            else:
                self.hint_arrow = (alt[0], alt[1])
                self.note, self.note_col = "The line plays the arrow's move", (200, 190, 120)
        elif self.kind == "end":
            mv = choose_move(self.board.copy(), 2300, 0.6)
            if mv:
                self.hint_arrow = (mv[0], mv[1])
                self.note, self.note_col = "The engine suggests the arrow's move", (200, 190, 120)

    def can_play_on(self):
        return self.kind == "line" and self.outcome == "ok" and (self.cat == "openings" or self.mode == "avoid")

    def play_on(self):
        """Keep playing from here against a bot."""
        self.kind, self.result, self.outcome = "play", None, None
        self.note, self.note_col = "Playing on against a %d bot" % self.PLAY_ON_ELO, MUTED
        self.marks, self.hint_arrow = set(), None
        self.legal = self.board.legal()

    def review_buttons(self):
        return []

    def buttons(self):
        out = [("Menu", pygame.Rect(760, 650, 205, 40)), ("Retry", pygame.Rect(975, 650, 205, 40)),
               ("Hint", pygame.Rect(760, 700, 205, 40)), ("Flip board", pygame.Rect(975, 700, 205, 40))]
        if self.can_play_on():
            out.append(("Play on", pygame.Rect(760, 600, 205, 40)))
        elif self.kind == "play" and not self.result:
            out.append(("Resign", pygame.Rect(760, 600, 205, 40)))
        return out

    def press(self, label):
        if label == "Retry":
            self.reset()
        elif label == "Hint":
            self.hint()
        elif label == "Play on":
            self.play_on()
        elif label == "Flip board":
            self.flip = not self.flip
        elif label == "Resign":
            self.resign()
        return label

    def draw_arrows(self, s):
        if self.hint_arrow:
            mine = self.arrows
            self.arrows = frozenset(mine) | {self.hint_arrow}
            super().draw_arrows(s)
            self.arrows = mine
        else:
            super().draw_arrows(s)

    @property
    def HINT(self):
        if self.can_play_on():
            return "Play on against a bot, Retry, or go back to Train"
        return "Retry to practise it again, or go back to Train"

    # -- side panel ----------------------------------------------------------
    def subtitle(self):
        col = "White" if self.human == 1 else "Black"
        if self.cat == "openings":
            return "Opening - you play %s" % col
        if self.cat == "traps":
            return ("Trap - you set it as %s" if self.mode == "set" else "Trap - you avoid it as %s") % col
        return "Endgame - %s as %s" % ("attack" if self.lesson["role"] == "attack" else "defend", col)

    def side_text(self):
        return ""

    def status_text(self):
        if self.result:
            return self.result
        if self.board.turn != self.human:
            return "..." if self.kind == "line" else "Engine thinking..."
        n = self.player_moves() if self.kind == "end" else 0
        g = self.lesson.get("goal")
        if self.kind == "end" and g in ("mate", "win"):
            return "Your move  (%d of %d)" % (n + 1, self.lesson["limit"])
        if self.kind == "end":
            return "Your move  (%d of %d to hold)" % (n + 1, self.lesson["hold"])
        return "Your move"

    def draw_log(self, s, px, y):
        if self.note:
            for line in wrap_px(self.note, 22, 420)[:3]:
                text(s, line, 22, (px, y), self.note_col)
                y += 26
        y += 8
        if self.cat != "openings" or self.result:
            about = self.lesson["about"] if not (self.cat == "openings" and self.result) else ""
            for line in wrap_px(about, 19, 420)[:3]:
                text(s, line, 19, (px, y), MUTED)
                y += 23
            y += 8
        self.draw_moves(s, px, y, 590)


class TrainScreen:
    TABS = [("openings", "Openings"), ("traps", "Traps"), ("endgames", "Endgames")]
    BACK = pygame.Rect(80, 680, 200, 50)
    PREV = pygame.Rect(600, 680, 150, 50)
    NEXT = pygame.Rect(770, 680, 150, 50)
    ROW_Y, ROW_H, PER_PAGE = 168, 62, 8

    def __init__(self, app):
        self.app = app
        self.tab, self.page = "openings", 0

    def open(self):
        self.app.state = "train"

    def tab_rects(self):
        return [(k, l, pygame.Rect(80 + n * 290, 96, 260, 46)) for n, (k, l) in enumerate(self.TABS)]

    def items(self):
        return TRAIN[self.tab]

    def pages(self):
        return max(1, (len(self.items()) + self.PER_PAGE - 1) // self.PER_PAGE)

    def rows(self):
        start = self.page * self.PER_PAGE
        out = []
        for n, les in enumerate(self.items()[start:start + self.PER_PAGE]):
            r = pygame.Rect(80, self.ROW_Y + n * self.ROW_H, 840, self.ROW_H - 8)
            btns = [(mode, label, pygame.Rect(r.right - 2 * 158 + k * 158, r.y + 7, 150, r.h - 14))
                    for k, (mode, label) in enumerate(lesson_modes(self.tab, les))]
            out.append((les, r, btns))
        return out

    def click(self, pos):
        a = self.app
        if self.BACK.collidepoint(pos):
            a.state = "home"
            return
        for k, _, r in self.tab_rects():
            if r.collidepoint(pos):
                self.tab, self.page = k, 0
                return
        if self.PREV.collidepoint(pos) and self.page > 0:
            self.page -= 1
        elif self.NEXT.collidepoint(pos) and self.page < self.pages() - 1:
            self.page += 1
        for les, r, btns in self.rows():
            for mode, _, br in btns:
                if br.collidepoint(pos):
                    a.begin_net_game(TrainGame(a.glyphs, self.tab, les, mode))
                    return

    def wheel(self, dy):
        self.page = max(0, min(self.pages() - 1, self.page - dy))

    def describe(self, les):
        if self.tab == "endgames":
            g = {"mate": "checkmate in %d" % les.get("limit", 0), "win": "win in %d" % les.get("limit", 0),
                 "draw": "hold %d moves" % les.get("hold", 0)}[les["goal"]]
            return ("Attack - " if les["role"] == "attack" else "Defend - ") + g + ".  " + les["about"]
        return les["about"]

    def draw(self, s):
        s.fill(BG)
        text(s, "TRAIN", 64, (W // 2, 46), TEXT, center=True)
        for k, label, r in self.tab_rects():
            button(s, r, label, k == self.tab)
        done = train_done()
        for les, r, btns in self.rows():
            pygame.draw.rect(s, (46, 43, 40), r, border_radius=8)
            text(s, les["name"], 24, (r.x + 14, r.y + 6))
            lines = wrap_px(self.describe(les), 17, 490)
            if lines:
                text(s, lines[0] + (" ..." if len(lines) > 1 else ""), 17, (r.x + 14, r.y + 33), MUTED)
            for mode, label, br in btns:                   # finished ones are shown highlighted
                button(s, br, label, bool(done.get("%s:%s:%s" % (self.tab, les["id"], mode))))
        n_done = sum(1 for les in self.items() for mode, _ in lesson_modes(self.tab, les)
                     if done.get("%s:%s:%s" % (self.tab, les["id"], mode)))
        text(s, "%d of %d done" % (n_done, 2 * len(self.items())), 20, (920, 150), MUTED, right=True)
        button(s, self.BACK, "Back")
        if self.pages() > 1:
            button(s, self.PREV, "Previous", enabled=self.page > 0)
            button(s, self.NEXT, "More", enabled=self.page < self.pages() - 1)
            text(s, "page %d of %d" % (self.page + 1, self.pages()), 20, (580, 696), MUTED, right=True)


class PuzzleListScreen:
    """Daily puzzle: today's puzzle and every earlier one."""
    BACK = pygame.Rect(80, 680, 200, 50)
    TODAY = pygame.Rect(80, 120, 840, 90)
    PREV = pygame.Rect(600, 680, 150, 50)
    NEXT = pygame.Rect(770, 680, 150, 50)
    ROW_Y, ROW_H, PER_PAGE = 268, 50, 8

    def __init__(self, app):
        self.app = app
        self.items, self.page, self.note, self.loading, self.today = [], 0, "", False, ""
        self.results = queue.Queue()

    def open(self):
        self.app.state = "puzzles"
        self.note, self.loading = "Loading puzzles...", True
        self.page = 0
        threading.Thread(target=self._work, args=("list", None), daemon=True).start()

    def _work(self, kind, date):
        try:
            if kind == "list":
                data = server_get("/api/puzzles")
                items = [x for x in data.get("puzzles", []) if isinstance(x, dict) and isinstance(x.get("date"), str)]
                self.today = str(data.get("today", ""))
                self.results.put(("list", items))
            else:
                self.results.put(("puzzle", fetch_puzzle(date)))
        except (OSError, ValueError) as exc:
            self.results.put(("err", (kind, str(getattr(exc, "reason", "") or exc))))

    def play(self, date):
        if not self.loading:
            self.loading, self.note = True, "Loading the puzzle..."
            threading.Thread(target=self._work, args=("puzzle", date), daemon=True).start()

    def pump(self):
        try:
            kind, val = self.results.get_nowait()
        except queue.Empty:
            return
        self.loading = False
        if kind == "list":
            self.items, self.note = val, "" if val else "There are no puzzles yet - check back later."
        elif kind == "puzzle":
            self.note = ""
            if self.app.state == "puzzles":
                g = PuzzleGame(self.app.glyphs, val)
                g.back_to = "puzzles"
                self.app.begin_net_game(g)
        else:
            what, why = val
            if what == "list" and "404" in why:           # an older server: only today's puzzle
                self.items, self.note = [], "This server only has today's puzzle."
            else:
                self.note = ("Couldn't load the puzzles: " if what == "list" else "Couldn't load the puzzle: ") + why

    def rows(self):
        rest = self.items[1:]
        start = self.page * self.PER_PAGE
        return [(x, pygame.Rect(80, self.ROW_Y + n * self.ROW_H, 840, self.ROW_H - 6))
                for n, x in enumerate(rest[start:start + self.PER_PAGE])]

    def pages(self):
        return max(1, (len(self.items) - 2) // self.PER_PAGE + 1)

    def click(self, pos):
        if self.BACK.collidepoint(pos):
            self.app.state = "home"
        elif self.TODAY.collidepoint(pos):
            self.play(self.items[0]["date"] if self.items else time.strftime("%Y-%m-%d"))
        elif self.PREV.collidepoint(pos) and self.page > 0:
            self.page -= 1
        elif self.NEXT.collidepoint(pos) and self.page < self.pages() - 1:
            self.page += 1
        else:
            for x, r in self.rows():
                if r.collidepoint(pos):
                    self.play(x["date"])

    def wheel(self, dy):
        self.page = max(0, min(self.pages() - 1, self.page - dy))

    def describe(self, x):
        n = x.get("moves", 1)
        return "%s to move  -  %d move%s  -  rating %s" % ("White" if x.get("turn") == 1 else "Black", n,
                                                          "" if n == 1 else "s", x.get("rating", 1200))

    def draw(self, s):
        s.fill(BG)
        text(s, "DAILY PUZZLE", 64, (W // 2, 50), TEXT, center=True)
        solved = puzzles_solved()
        top = self.items[0] if self.items else None
        button(s, self.TODAY, "")
        text(s, "Today's puzzle" if not top or top["date"] == self.today else "Latest puzzle", 34,
             (self.TODAY.x + 20, self.TODAY.y + 14))
        if top:
            text(s, "%s  -  %s" % (top["date"], str(top.get("title") or "")[:50]), 24, (self.TODAY.x + 20, self.TODAY.y + 56),
                 MUTED)
            if top["date"] in solved:
                text(s, "solved", 26, (self.TODAY.right - 20, self.TODAY.y + 16), ACCENT, right=True)
        if len(self.items) > 1:
            text(s, "Earlier puzzles", 26, (80, 232), MUTED)
        for x, r in self.rows():
            button(s, r, "")
            text(s, x["date"], 24, (r.x + 14, r.y + 12))
            text(s, str(x.get("title") or "")[:34], 24, (r.x + 150, r.y + 12))
            text(s, self.describe(x), 18, (r.x + 520, r.y + 15), MUTED)
            if x["date"] in solved:
                text(s, "solved", 20, (r.right - 14, r.y + 14), ACCENT, right=True)
        if self.note:
            text(s, self.note, 22, (W // 2, 650), (220, 120, 90) if self.note.startswith("Couldn't") else MUTED, center=True)
        button(s, self.BACK, "Back")
        if self.pages() > 1:
            button(s, self.PREV, "Newer", enabled=self.page > 0)
            button(s, self.NEXT, "Older", enabled=self.page < self.pages() - 1)
            text(s, "page %d of %d" % (self.page + 1, self.pages()), 20, (510, 696), MUTED, right=True)


class HomeScreen:
    BIG = [("bots", "Play bots"), ("online", "Play online"), ("puzzle", "Daily puzzle"), ("train", "Train"),
           ("settings", "Settings")]
    SMALL = [("saved", "Saved games"), ("history", "History"), ("analysis", "Analysis board"),
             ("fullscreen", "Fullscreen (F11)")]

    def __init__(self, app):
        self.app = app
        self.note, self.loading = "", False
        self.results = queue.Queue()

    def rects(self):
        out = [(k, l, pygame.Rect(W // 2 - 200, 168 + n * 76, 400, 64)) for n, (k, l) in enumerate(self.BIG)]
        out += [(k, l, pygame.Rect(80 + n * 215, 560, 200, 48)) for n, (k, l) in enumerate(self.SMALL)]
        return out

    def pump(self):
        pass

    def click(self, pos):
        a = self.app
        for k, _, r in self.rects():
            if not r.collidepoint(pos):
                continue
            if k == "bots":
                a.state = "menu"
            elif k == "online":
                a.online_screen.open()
            elif k == "puzzle":
                a.puzzle_list.open()
            elif k == "train":
                a.train_screen.open()
            elif k == "settings":
                a.settings_screen.open()
            elif k == "saved":
                a.saved_screen.open()
            elif k == "history":
                a.history_screen.open()
            elif k == "analysis":
                a.begin_net_game(AnalysisView(a.glyphs, a.variant if not is4(a.variant) else "normal"))
            elif k == "fullscreen":
                a.toggle_fullscreen()

    def draw(self, s):
        s.fill(BG)
        text(s, "PYGAME CHESS", 80, (W // 2, 80), TEXT, center=True)
        text(s, "Playing as %s" % my_name(), 24, (W // 2, 140), MUTED, center=True)
        items = self.app.puzzle_list.items
        solved = bool(items) and items[0]["date"] in puzzles_solved()
        for k, label, r in self.rects():
            big = r.h > 60
            button(s, r, "" if big else label, False)
            if big:
                text(s, label, 36, r.center, TEXT, center=True)
            note = ""
            if k == "online":
                n = len(self.app.inbox.ready())
                note = ("%d challenge%s" % (n, "" if n == 1 else "s")) if n else \
                    ("%d online" % RELAY.online if RELAY.is_online() else "")
            elif k == "puzzle":
                note = "solved today" if solved else ""
            if note:
                text(s, note, 20, (r.right - 14, r.y + 8), ACCENT, right=True)
        if self.note:
            text(s, self.note, 22, (W // 2, 640), (220, 120, 90) if "Couldn't" in self.note else MUTED, center=True)
        text(s, RELAY.status_text(), 20, (W // 2, 700), ACCENT if RELAY.is_online() else MUTED, center=True)


class OnlineScreen:
    """Play online: through the server (match, players, codes) or on the local network."""
    BACK = pygame.Rect(80, 680, 200, 50)
    FIND = pygame.Rect(80, 300, 250, 50)
    RATED = pygame.Rect(342, 300, 178, 50)
    LOCAL = [("lan", "LAN / IP play"), ("random", "Random match (LAN)"), ("challenges", "Challenges"),
             ("tournament", "Tournament")]
    MODES = [("normal", "Normal"), ("blitz", "Blitz"), ("military", "Army"), ("army", "Military"),
             ("fullarmy", "Full Mil.")]
    ROW_Y, ROW_H = 410, 40

    def __init__(self, app):
        self.app = app
        self.search_since = None
        self.scroll = 0

    def open(self):
        self.app.state = "online"
        RELAY.who()

    def mode_rects(self):
        return [(k, l, pygame.Rect(80 + n * 90, 226, 84, 40)) for n, (k, l) in enumerate(self.MODES)]

    def local_rects(self):
        return [(k, l, pygame.Rect(620, 200 + n * 62, 300, 50)) for n, (k, l) in enumerate(self.LOCAL)]

    def player_rows(self):
        out = []
        for n, p in enumerate(RELAY.players[self.scroll:self.scroll + 6]):
            y = self.ROW_Y + n * self.ROW_H
            out.append((p, pygame.Rect(80, y, 440, self.ROW_H - 4), pygame.Rect(420, y + 2, 98, self.ROW_H - 8)))
        return out

    def variant(self):
        return self.app.variant if self.app.variant in LAN_VARIANTS else "normal"

    def pump(self):
        if self.app.state == "online" and RELAY.is_online() and time.time() - RELAY.players_at > 5:
            RELAY.players_at = time.time()
            RELAY.who()

    def click(self, pos):
        a = self.app
        if self.BACK.collidepoint(pos):
            self.cancel()
            a.state = "home"
            return
        for k, _, r in self.mode_rects():
            if r.collidepoint(pos) and not RELAY.searching:
                a.variant = k
        if self.RATED.collidepoint(pos):
            save_settings(rated=not rated_wanted())
        if self.FIND.collidepoint(pos) and RELAY.is_online():
            if RELAY.searching:
                self.cancel()
            else:
                RELAY.find_match(self.variant(), rated_wanted())
                self.search_since = time.time()
        for p, row, btn in self.player_rows():
            if btn.collidepoint(pos) and p.get("code") and p.get("status") != "playing":
                a.lobby.slots[0].text = p["code"]
                if is4(a.variant):
                    a.variant = "normal"
                a.open_lobby()
                a.lobby.challenge()
                return
        for k, _, r in self.local_rects():
            if r.collidepoint(pos):
                self.cancel()
                if k == "lan":
                    a.open_lobby()
                elif k == "random":
                    a.state = "random"
                elif k == "challenges":
                    a.state = "challenges"
                elif k == "tournament":
                    a.open_tournament()

    def wheel(self, dy):
        self.scroll = max(0, min(max(0, len(RELAY.players) - 6), self.scroll - dy))

    def cancel(self):
        RELAY.cancel_match()
        self.search_since = None

    def draw(self, s):
        s.fill(BG)
        text(s, "PLAY ONLINE", 64, (W // 2, 50), TEXT, center=True)
        a = self.app
        text(s, "Through the server", 30, (80, 100), TEXT)
        text(s, RELAY.status_text(), 20, (80, 136), ACCENT if RELAY.is_online() else MUTED)
        online = RELAY.is_online()
        text(s, "Anyone can challenge you with your code. Nothing to set up on your computer or router.", 18,
             (80, 162), MUTED)
        text(s, "Find a match", 24, (80, 198), MUTED)
        for k, label, r in self.mode_rects():
            button(s, r, label, k == self.variant(), enabled=not RELAY.searching)
        if RELAY.searching:
            t = int(time.time() - (self.search_since or time.time()))
            button(s, self.FIND, "Cancel search", True)
            text(s, "Searching for a %s %s match...  %d:%02d" % (
                "rated" if RELAY.searching["rated"] else "unrated", dict(VARIANTS)[RELAY.searching["variant"]],
                t // 60, t % 60), 20, (80, 358), ACCENT)
        else:
            button(s, self.FIND, "Find a match", enabled=online)
            text(s, "Your rating: %d" % rating_of(self.variant()), 20, (80, 358), MUTED)
        button(s, self.RATED, "Rated" if rated_wanted() else "Unrated", rated_wanted())
        text(s, "Players online", 24, (80, 384), MUTED)
        rows = self.player_rows()
        if online and not RELAY.players:
            text(s, "Nobody else is online right now.", 20, (80, self.ROW_Y + 6), MUTED)
        for p, row, btn in rows:
            pygame.draw.rect(s, (28, 26, 24), row, border_radius=6)
            text(s, str(p.get("name", "?"))[:16], 22, (row.x + 10, row.y + 8))
            text(s, "%s  %s%s" % (p.get("code", ""), "browser" if p.get("client") == "web" else "Python",
                                  "" if p.get("status") == "idle" else "  - " + str(p.get("status"))), 18,
                 (row.x + 170, row.y + 11), MUTED)
            button(s, btn, "Challenge", enabled=p.get("status") != "playing")
        if len(RELAY.players) > 6:
            text(s, "scroll for more (%d)" % len(RELAY.players), 18, (80, self.ROW_Y + 6 * self.ROW_H), MUTED)
        text(s, "Local network / IP address", 30, (620, 100), TEXT)
        text(s, "Direct connections (may need a firewall rule).", 18, (620, 136), MUTED)
        for k, label, r in self.local_rects():
            if k == "challenges":
                a.inbox.draw_button(s, r)
            elif k == "tournament":
                live = a.tclient or (a.td and a.td.phase != "setup")
                button(s, r, "Tournament (live)" if live else "Tournament", bool(live))
            else:
                button(s, r, label)
        text(s, "LAN Play and Tournament accept codes too.", 18, (620, 456), MUTED)
        button(s, self.BACK, "Back")


VARIANTS = [("normal", "Normal"), ("blitz", "Blitz"), ("military", "Army"), ("army", "Military"),
            ("fullarmy", "Full Military"), ("4p", "4 Player"), ("4pmil", "4P Army"), ("4parmy", "4P Military"),
            ("4pfull", "4P Full Military")]
ARMY_RULES = ("Soldier fires at the piece ahead, Helicopter jumps twice, Artillery fires at any piece (3-turn cooldown), "
              "Tank rolls over enemy pieces to its square, Jet blasts every enemy non-king piece next to its capture.")
DESCR = {
    "normal": "Standard chess: castling, en passant, 50-move and repetition draws. Promote to Q, R, B or N.",
    "blitz": "Standard chess with a 3 minute clock and a 2 second increment per move.",
    "military": "9x10 board. Per side: back row of rooks & queens, a row of knights & bishops, two rows of pawns.",
    "army": "Standard rules with modern military units. " + ARMY_RULES,
    "fullarmy": "Army layout (9x10) with the Military units: lots of tanks, artillery and helicopters. " + ARMY_RULES,
    "4p": "Free-for-all on a 14x14 cross board with castling. Red moves first, then Blue, Yellow, Green.",
    "4pmil": "4 Player on a 17x17 cross board with the Army setup (4 rows per side). No castling.",
    "4parmy": "4 Player free-for-all with the Military units. " + ARMY_RULES,
    "4pfull": "4 Player on the 17x17 Army layout with the Military units. " + ARMY_RULES,
}
TEAMS_NOTE = " TEAMS 2v2: Red + Yellow vs Blue + Green. Allies never capture, shoot or blast each other."


def is4(v):
    return v.startswith("4p")


class App:
    def __init__(self):
        pygame.init()
        pygame.display.set_caption("Pygame Chess")
        self.screen = pygame.display.set_mode((WIN_W, H), pygame.SCALED | pygame.RESIZABLE)
        self.view = self.screen.subsurface((VIEW_DX, 0, W, H))   # where the menu screens are drawn
        self.clock = pygame.time.Clock()
        self.glyphs = Glyphs()
        apply_theme()
        global RELAY
        RELAY = RelayClient()
        RELAY.configure(server_address())
        self.state = "home"
        self.home = HomeScreen(self)
        self.settings_screen = SettingsScreen(self)
        self.online_screen = OnlineScreen(self)
        self.puzzle_list = PuzzleListScreen(self)
        self.train_screen = TrainScreen(self)
        self.net_status = None
        self.variant, self.elo, self.side = "normal", 900, "white"
        self.side4 = "red"                 # 4 Player color: "red" or "random"
        self.coach = bool(load_settings().get("coach", False))      # bot games: rate moves, allow Undo
        self.teams = False
        self.game = None
        self.internet = Internet()         # "Other networks" option (remembered between runs)
        atexit.register(self.internet.close)
        self.lobby = Lobby(self)
        self.inbox = Inbox(self)
        self.td = None                     # tournament we organize
        self.tclient = None                # tournament we joined
        self.tview = TournamentView(self)
        self.saved_screen = SavedGamesScreen(self)
        self.history_screen = HistoryScreen(self)
        self.random = RandomMatch(self)
        self.prompt = None                 # a TextPrompt (naming a saved game) drawn over everything
        self.name_edit = None              # the name being typed on the main menu, or None
        self.parked = None                 # your live tournament match while you look at the bracket
        self.inbox.open()                  # challenges can arrive at any time
        settle_pending()                   # a rated game left unfinished last time counts as a loss
        pygame.key.set_repeat(400, 35)     # hold a key to repeat it (text boxes)

    # fullscreen (F11 or F; the window is scaled to fit, so the layout never changes)
    def is_fullscreen(self):
        surf = pygame.display.get_surface()
        return bool(surf and surf.get_flags() & pygame.FULLSCREEN)

    def toggle_fullscreen(self):
        try:
            pygame.display.toggle_fullscreen()
        except Exception as exc:
            print("fullscreen unavailable:", exc)

    def start(self):
        if self.game is not None:
            self.game.dead = True              # stops a review still analysing the old game
        v = self.variant
        if is4(v):
            seat = random.randrange(4) if self.side4 == "random" else 0
            self.game = Game4P(self.glyphs, self.elo, "military" if v in ("4pmil", "4pfull") else "standard",
                               v in ("4parmy", "4pfull"), self.teams, seat)
        else:
            side = {"white": 1, "black": -1, "random": random.choice((1, -1))}[self.side]
            self.game = Game2P(self.glyphs, v, self.elo, side)
            self.game.coach = self.coach
        self.state = "game"

    FS_RECT = pygame.Rect(W - 230, 16, 210, 40)
    LAN_RECT = pygame.Rect(80 + 3 * 210, 468, 190, 46)
    INBOX_RECT = pygame.Rect(80 + 3 * 210, 672, 190, 46)

    def open_lobby(self):
        self.inbox.open()
        self.state = "lan"

    TOURN_RECT = pygame.Rect(80, 672, 190, 46)
    NAME_RECT = pygame.Rect(20, 16, 250, 40)
    SAVED_RECT = pygame.Rect(W - 230, 64, 122, 40)
    HISTORY_RECT = pygame.Rect(W - 102, 64, 82, 40)
    ANALYSIS_RECT = pygame.Rect(80 + 3 * 210, 222, 190, 48)

    def open_tournament(self):
        if self.tclient:
            self.state = "tournament"
        else:
            if self.td is None:
                self.td = TournamentDirector(self)
            self.state = "tsetup" if self.td.phase in ("setup", "inviting") else "tournament"

    def switch_game(self, game):
        """Replace whatever is on screen with a new game (tournament matches / spectating)."""
        if self.state == "game" and self.game is not None and self.game is not game:
            old = self.game
            old.dead = True
            if hasattr(old, "close"):
                old.close()
        self.drop_parked()
        self.begin_net_game(game)

    def save_prompt(self, g):
        """Save (or rename) the game on screen: ask for a name, then write it to Saved games."""
        try:
            rec = record_for(g)
        except Exception as exc:                 # never let saving break the game
            print("couldn't save the game:", exc)
            return
        path = getattr(g, "saved_path", None)
        current = (load_record(path) or {}).get("title") if path else None

        def ok(name):
            rec["title"] = name or auto_title(rec)
            try:
                if path and os.path.exists(path):
                    old = load_record(path) or {}
                    if old.get("analysis") and not rec.get("analysis"):
                        rec["analysis"] = old["analysis"]
                    write_record(path, rec)
                    new = path
                else:
                    new = save_game(rec)
            except OSError as exc:
                print("couldn't save the game:", exc)
                return
            g.saved_path = new
            if getattr(g, "is_replay", False):
                g.rec, g.path = rec, new
                g.title = rec["title"]
            for an in (getattr(g, "review", None), getattr(g, "analyzer", None)):
                if an is not None:               # an analysis still running writes its ratings here when done
                    an.path = new
        self.prompt = TextPrompt("Rename saved game" if path else "Save game", current or rec.get("title") or
                                 auto_title(rec), ok)

    def save_record_prompt(self, rec):
        """Save a record that isn't on screen (a finished tournament match)."""
        holder = type("Holder", (), {"is_replay": True, "rec": rec, "saved_path": find_saved(rec)})()
        self.save_prompt(holder)

    def tournament_record(self, rec, action):
        """A finished tournament match: open its replay, or save it (asking for a name)."""
        if action == "save":
            self.save_record_prompt(rec)
        else:
            path = find_saved(rec)               # already saved? then the replay shows (and keeps) its ratings
            self.open_record(load_record(path) or rec if path else rec, path, "tournament")

    def open_record(self, rec, path, back_to):
        try:
            view = open_replay(self.glyphs, rec, path)
        except (KeyError, TypeError, ValueError, IndexError) as exc:
            print("couldn't open that game:", exc)
            return
        view.back_to = back_to
        self.switch_game(view)

    def drop_parked(self):
        if self.parked:
            self.parked.dead = True
            self.parked.close()
            self.parked = None

    def return_to_match(self):
        if self.parked:
            self.game, self.parked = self.parked, None
            self.state = "game"

    def begin_net_game(self, game):
        if self.game:
            self.game.dead = True
        self.game = game
        self.state = "game"

    def leave_game(self):
        """Back out of the current game: LAN games hang up and return to the LAN / Challenges screen.
        A tournament match that is still being played is only set aside: it keeps running and you can return."""
        g = self.game
        if getattr(g, "return_game", None) is not None:     # analysis opened from a replay: back to it
            g.dead = True
            self.game = g.return_game
            return
        if getattr(g, "tournament", False) and not g.result:
            self.parked, self.game = g, None
            self.state = "tournament"
            return
        self.game.dead = True
        if isinstance(self.game, (NetGame2P, NetGame4P, SpecGame2P, SpecGame4P)):
            self.game.close()
            self.state = self.game.back_to
            self.lobby.say("")
        else:
            self.state = getattr(self.game, "back_to", "menu")      # a replay goes back to Saved games

    def name_key(self, e):
        if e.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
            set_player_name(self.name_edit)
            self.name_edit = None
        elif e.key == pygame.K_ESCAPE:
            self.name_edit = None
        elif e.key == pygame.K_BACKSPACE:
            self.name_edit = self.name_edit[:-1]
        elif e.unicode and e.unicode.isprintable() and len(self.name_edit) < NAME_MAX:
            self.name_edit += e.unicode

    def menu_layout(self):
        items = []
        for n, (key, label) in enumerate(VARIANTS):
            items.append(("variant", key, label, pygame.Rect(80 + (n % 4) * 210, 112 + (n // 4) * 55, 190, 48)))
        n = len(VARIANTS)
        items.append(("teams", True, "Teams 2v2", pygame.Rect(80 + (n % 4) * 210, 112 + (n // 4) * 55, 190, 48)))
        for n, e in enumerate(ELOS):
            items.append(("elo", e, str(e), pygame.Rect(80 + (n % 7) * 120, 318 + (n // 7) * 52, 110, 44)))
        if is4(self.variant):
            for n, (key, label) in enumerate((("red", "Red"), ("random", "Random color"))):
                items.append(("side4", key, label, pygame.Rect(80 + n * 210, 468, 190, 46)))
        else:
            for n, (key, label) in enumerate((("white", "White"), ("black", "Black"), ("random", "Random"))):
                items.append(("side", key, label, pygame.Rect(80 + n * 135, 468, 125, 46)))
            items.append(("coach", True, "Coach: " + ("on" if self.coach else "off"), pygame.Rect(500, 468, 190, 46)))
        return items

    MENU_BACK = pygame.Rect(20, 16, 160, 40)

    def draw_menu(self):
        s = self.view
        s.fill(BG)
        text(s, "PLAY BOTS", 64, (W // 2, 50), TEXT, center=True)
        button(s, self.MENU_BACK, "Back")
        button(s, self.FS_RECT, "Fullscreen (F11)", self.is_fullscreen())
        text(s, "Variant", 28, (80, 84), MUTED)
        text(s, "Bot strength (Elo, approximate)", 28, (80, 288), MUTED)
        if is4(self.variant):
            ally = ("  (ally: Yellow)" if self.side4 == "red" else "  (your ally sits opposite you)") \
                if self.teams else ""
            text(s, "Your color" + ally, 28, (80, 440), MUTED)
        else:
            text(s, "Your side", 28, (80, 440), MUTED)
        for kind, val, label, rect in self.menu_layout():
            sel = (kind == "variant" and val == self.variant) or (kind == "elo" and val == self.elo) \
                or (kind == "side" and val == self.side) or (kind == "side4" and val == self.side4) \
                or (kind == "teams" and self.teams and is4(self.variant)) or (kind == "coach" and self.coach)
            off = kind == "teams" and not is4(self.variant)
            button(s, rect, label, sel, enabled=not off)
        y = 534
        descr = DESCR[self.variant] + (TEAMS_NOTE if (self.teams and is4(self.variant)) else "")
        for line in textwrap.wrap(descr, 100)[:4]:
            text(s, line, 23, (W // 2, y), TEXT, center=True)
            y += 25
        text(s, "Low Elo = random blunders; higher Elo searches deeper and thinks longer (up to ~8 s at 2500).", 22,
             (W // 2, 640), MUTED, center=True)
        button(s, pygame.Rect(W // 2 - 110, 665, 220, 60), "START GAME")
        button(s, self.ANALYSIS_RECT, "Analysis board")

    def menu_click(self, pos):
        if self.MENU_BACK.collidepoint(pos):
            self.state = "home"
            return
        if self.ANALYSIS_RECT.collidepoint(pos):
            self.begin_net_game(AnalysisView(self.glyphs, self.variant if not is4(self.variant) else "normal",
                                             back_to="menu"))
            return
        if self.FS_RECT.collidepoint(pos):
            self.toggle_fullscreen()
            return
        for kind, val, label, rect in self.menu_layout():
            if rect.collidepoint(pos):
                if kind == "teams":
                    if is4(self.variant):
                        self.teams = not self.teams
                elif kind == "variant":
                    self.variant = val
                elif kind == "elo":
                    self.elo = val
                elif kind == "side":
                    self.side = val
                elif kind == "side4":
                    self.side4 = val
                elif kind == "coach":
                    self.coach = not self.coach
                    save_settings(coach=self.coach)
        if pygame.Rect(W // 2 - 110, 665, 220, 60).collidepoint(pos):
            self.start()

    def game_click(self, pos):
        if hasattr(self.game, "chat_click") and self.game.chat_click(pos):
            return
        for label, rect in getattr(self.game, "review_buttons", lambda: [])():     # drawn over the board
            if rect.collidepoint(pos):
                if label in ("Save", "Rename"):
                    self.save_prompt(self.game)
                else:
                    self.game.press(label)
                return
        rv = getattr(self.game, "review", None)
        if rv and self.game.show_review and rv.click(pos):
            return
        for label, rect in self.game.buttons():
            if rect.collidepoint(pos):
                if label in ("Save", "Rename"):
                    self.save_prompt(self.game)
                    return
                if label == "Analyze":              # replay -> analysis board at this position, and back
                    self.game = AnalysisView(self.glyphs, self.game.variant, self.game.board, return_game=self.game)
                    return
                self.game.press(label)
                if label == "Menu":
                    self.leave_game()
                elif label == "Restart":
                    self.game.dead = True
                    self.start()
                return
        self.game.click(pos)

    def run(self):
        while True:
            for e in pygame.event.get():
                if e.type == pygame.QUIT:
                    self.internet.close()          # stop forwarding the port on the router
                    pygame.quit()
                    sys.exit()
                if self.prompt:                         # naming a saved game: it gets the keyboard and mouse
                    if e.type == pygame.KEYDOWN:
                        self.prompt.key(e)
                    elif e.type == pygame.MOUSEBUTTONDOWN and e.button == 1:
                        self.prompt.click(e.pos)
                    if self.prompt and self.prompt.done:
                        self.prompt = None
                    continue
                if e.type == pygame.KEYDOWN and self.state == "settings" and e.key != pygame.K_F11:
                    self.settings_screen.key(e)
                    continue
                if e.type == pygame.KEYDOWN and self.state == "game" and hasattr(self.game, "replay_key") \
                        and self.game.replay_key(e):
                    continue
                if e.type == pygame.MOUSEWHEEL and self.state == "game" and hasattr(self.game, "wheel"):
                    self.game.wheel(e.y)
                if e.type == pygame.MOUSEWHEEL and self.state == "online":
                    self.online_screen.wheel(e.y)
                if e.type == pygame.MOUSEWHEEL and self.state == "puzzles":
                    self.puzzle_list.wheel(e.y)
                if e.type == pygame.MOUSEWHEEL and self.state == "train":
                    self.train_screen.wheel(e.y)
                if e.type == pygame.KEYDOWN and self.state == "tournament" and self.tview.chat() \
                        and self.tview.chat().chat_key(e):
                    continue
                if e.type == pygame.KEYDOWN and self.state == "game" and hasattr(self.game, "chat_key") \
                        and self.game.chat_key(e):
                    continue
                if e.type == pygame.KEYDOWN:
                    if e.key == pygame.K_F11 or (e.key == pygame.K_f and self.state == "game"):
                        self.toggle_fullscreen()
                    elif e.key == pygame.K_ESCAPE:
                        if self.is_fullscreen():
                            self.toggle_fullscreen()
                        elif self.state == "game":
                            self.leave_game()
                        elif self.state == "lan":
                            self.lobby.cancel("")
                            self.lobby.stop_watch()
                            self.state = "online"
                        elif self.state in ("challenges", "tournament", "tsetup"):
                            self.state = "online"
                        elif self.state in ("menu", "saved", "history", "puzzles", "train"):
                            self.state = "home"
                        elif self.state == "online":
                            self.online_screen.cancel()
                            self.state = "home"
                        elif self.state == "random":
                            self.random.stop()
                            self.state = "online"
                    elif self.state == "lan":
                        self.lobby.key(e)
                    elif self.state == "tsetup":
                        self.td.key(e)
                    elif self.state == "random":
                        self.random.key(e)
                if e.type == pygame.MOUSEBUTTONDOWN:
                    if e.button == 1:
                        if self.state == "game":
                            self.game.plan_clear()          # a left click wipes the planning arrows / marks
                        pos = e.pos if self.state == "game" else (e.pos[0] - VIEW_DX, e.pos[1])   # menu screens
                        {"menu": self.menu_click, "lan": self.lobby.click, "challenges": self.inbox.click,
                         "home": self.home.click, "settings": self.settings_screen.click,
                         "online": self.online_screen.click, "puzzles": self.puzzle_list.click,
                         "train": self.train_screen.click,
                         "saved": self.saved_screen.click, "random": self.random.click,
                         "history": self.history_screen.click,
                         "game": self.game_click, "tournament": self.tview.click,
                         "tsetup": lambda pos: self.td.click(pos)}[self.state](pos)
                    elif e.button == 3 and self.state == "game":
                        self.game.cancel()
                        self.game.plan_down(e.pos)
                if e.type == pygame.MOUSEBUTTONUP and e.button == 3 and self.state == "game":
                    self.game.plan_up(e.pos)
            self.lobby.pump()
            self.inbox.pump()
            if self.td:
                self.td.pump()
            if self.tclient:
                self.tclient.pump()
            self.random.pump()
            self.home.pump()
            self.puzzle_list.pump()
            self.online_screen.pump()
            self.pump_server()
            if self.parked:                         # a set-aside tournament match keeps running
                note_finished(self.parked)
                self.parked.update()
                if getattr(self.parked, "next_game", None):
                    old, self.parked = self.parked, self.parked.next_game
                    self.parked.adopt_spectators(old)
            MOUSE_DX[0] = 0 if self.state == "game" else VIEW_DX
            surf = pygame.display.get_surface()    # (refreshed: e.g. fullscreen can replace the window surface)
            if surf is not None and surf is not self.screen:
                self.screen, self.view = surf, surf.subsurface((VIEW_DX, 0, W, H))
            if self.state != "game":
                self.screen.fill(BG)               # menu screens: centered in the wider window
            if self.state == "home":
                self.home.draw(self.view)
            elif self.state == "settings":
                self.settings_screen.draw(self.view)
            elif self.state == "online":
                self.online_screen.draw(self.view)
            elif self.state == "puzzles":
                self.puzzle_list.draw(self.view)
            elif self.state == "train":
                self.train_screen.draw(self.view)
            elif self.state == "menu":
                self.draw_menu()
            elif self.state == "lan":
                self.lobby.draw(self.view)
            elif self.state == "challenges":
                self.inbox.draw(self.view)
            elif self.state == "tsetup":
                self.td.draw(self.view)
            elif self.state == "saved":
                self.saved_screen.draw(self.view)
            elif self.state == "history":
                self.history_screen.draw(self.view)
            elif self.state == "random":
                self.random.draw(self.view)
            elif self.state == "tournament":
                self.tview.draw(self.view)
            else:
                self.game.update()
                if getattr(self.game, "next_game", None):       # LAN rematch / re-sync: swap in the new game
                    old, self.game = self.game, self.game.next_game
                    if hasattr(self.game, "adopt_spectators"):
                        self.game.adopt_spectators(old)
                note_finished(self.game)
                self.screen.fill(BG)
                self.game.draw(self.screen)
                text(self.screen, "Enter = chat    F = fullscreen" if hasattr(self.game, "chat_key")
                     else "F = fullscreen", 18, (WIN_W - 12, 742), MUTED, right=True)
            self.draw_overlays()
            pygame.display.flip()
            self.clock.tick(60)

    def pump_server(self):
        """Matches made by the server start here; the server also hears whether we're busy."""
        while True:
            try:
                kind, chan, m = RELAY.events.get_nowait()
            except queue.Empty:
                break
            busy = self.inbox.busy() or self.state == "game" and getattr(self.game, "result", 1) is None
            v = m.get("variant")
            if busy or v not in LAN_VARIANTS or m.get("side") not in (1, -1):
                chan.close()
                continue
            peer = Peer(chan, ("@" + chan.code, 0))
            rating = m.get("opp_rating") if m.get("rated") else None
            game = NetGame2P(self.glyphs, v, m["side"], peer, clean_name(str(m.get("opp") or "?")) or "?",
                             back_to="online", opp_rating=rating)
            self.online_screen.search_since = None
            self.inbox.decline_all()
            self.begin_net_game(game)
        status = "playing" if self.inbox.busy() else "searching" if RELAY.searching else "idle"
        if status != self.net_status and RELAY.is_online():
            self.net_status = status
            RELAY.set_status(status)
        elif not RELAY.is_online():
            self.net_status = None

    def draw_overlays(self):
        """Notices drawn on top of every screen: challenge pop-ups, the next-round countdown, tournament chat."""
        if self.state != "challenges":     # in games: over the board, not over the side panel
            self.inbox.draw_toast(self.screen, 20 + BOARD_PX // 2 if self.state == "game" else WIN_W // 2)
        cd = self.tview.countdown() if self.state == "game" else None
        if cd:                                  # the next round is about to start: show it over the board
            img = font(28).render(cd, True, TEXT)
            toast = self.inbox.toast and time.time() < self.inbox.toast[1] and self.state != "challenges"
            box = img.get_rect(midtop=(20 + BOARD_PX // 2, 62 if toast else 26)).inflate(28, 14)
            pygame.draw.rect(self.screen, (24, 22, 20), box, border_radius=10)
            pygame.draw.rect(self.screen, ACCENT, box, 2, border_radius=10)
            self.screen.blit(img, img.get_rect(center=box.center))
        tchat = self.tview.chat()
        if tchat and tchat.away and self.state != "tournament":     # new tournament chat while you're away
            text(self.screen, "Tournament chat: %d new - open the bracket to read" % tchat.away, 18, (22, 3),
                 ACCENT)
        if self.prompt:
            self.prompt.draw(self.screen)


if __name__ == "__main__":
    App().run()