#!/usr/bin/env python3
"""Exact equilibria of small Skat card-play endgames.

A position of a real game a few tricks before the end (cut from the records of
`skat-research games`) defines a finite two-team zero-sum game: chance deals
the cards no seat has seen to the hands (and the skat) uniformly among the
deals consistent with what was played so far (who failed to follow suit), the
declarer maximizes a utility (card points, win or Seeger-Fabian score), the
two defenders minimize it, and every seat sees its own cards and the cards
played. For such a game this script computes

* ``dd``     E[double-dummy value]: every seat sees every card;
* ``omni``   the declarer's value against defenders who see every card;
* ``comm``   the value against defenders who pool their hands (one player);
* ``tmecor`` the team-maxmin value with correlation (TMECor) of the real
             game: the defenders agree on a joint plan before the deal and do
             not communicate afterwards; exact, by column generation with a
             mixed-integer best response of the team, with a certificate;
* ``tme``    an upper bound on the team-maxmin value without correlation
             (TME, defenders' strategies independent): the best uncorrelated
             profile found by alternating linear programs;

and it evaluates strategies against them: PIMC over all deals consistent
with the player's information (the idealized PIMC), and the house agent of
the leaderboard (`skat-house`, PIMC with 8 sampled worlds and inference)
driven over the engine protocol. For a declarer strategy the guarantee is its
value against the defenders' best (team) response; for the defenders, the
value of the declarer's best response to them. In declarer terms

    omni <= comm <= tmecor <= tme,   omni <= dd,
    guarantee(declarer strategy) <= tmecor <= best response to defenders.

The open-hand value ``dd`` is no bound on ``tmecor``: it removes the
declarer's uncertainty and the defenders' alike.

Needs numpy and scipy (HiGHS); no network. Run with ``python3 -I``.
"""

import argparse
import itertools
import json
import math
import os
import random
import subprocess
import sys
import time

import numpy as np
import scipy.sparse as sp
from scipy.optimize import LinearConstraint, Bounds, linprog, milp

# --- cards -------------------------------------------------------------------

SUITS = "DHSC"  # suit index 0..3: diamonds, hearts, spades, clubs
RANKS = ["7", "8", "9", "10", "J", "Q", "K", "A"]
POINTS = [0, 0, 0, 10, 2, 3, 4, 11]
JACK = 4
# strength of a non-jack card in a suit or grand game: 7 8 9 Q K 10 A
PLAIN = [0, 1, 2, 5, -1, 3, 4, 6]


def card(name):
    return SUITS.index(name[0]) * 8 + RANKS.index(name[1:])


def name(c):
    return SUITS[c // 8] + RANKS[c % 8]


def mask(cards):
    m = 0
    for c in cards:
        m |= 1 << c
    return m


def cards_of(m):
    return [c for c in range(32) if m >> c & 1]


def names(m):
    return [name(c) for c in cards_of(m)]


def points_of(m):
    return sum(POINTS[c % 8] for c in cards_of(m))


KINDS = {"diamonds": 0, "hearts": 1, "spades": 2, "clubs": 3, "grand": 4, "null": 5}
BASE = {0: 9, 1: 10, 2: 11, 3: 12, 4: 24}


class Rules:
    """Following groups (0-3 suits, 4 trump) and strengths of a game kind."""

    def __init__(self, game):
        parts = game.split("-")
        if parts[0] not in KINDS:
            raise ValueError(f"unknown game {game}")
        if "ouvert" in parts or "schneider" in parts or "schwarz" in parts:
            raise ValueError(f"unsupported game {game}")
        self.game = game
        self.kind = KINDS[parts[0]]
        self.hand = "hand" in parts
        self.null = self.kind == 5
        self.group = [0] * 32
        self.power = [0] * 32
        for c in range(32):
            s, r = c // 8, c % 8
            if self.null:
                self.group[c], self.power[c] = s, r
            elif r == JACK:
                self.group[c], self.power[c] = 4, 20 + s
            elif self.kind == s:
                self.group[c], self.power[c] = 4, PLAIN[r]
            else:
                self.group[c], self.power[c] = s, PLAIN[r]
        self.group_mask = [mask(c for c in range(32) if self.group[c] == g) for g in range(5)]
        if self.null:
            self.trump_order = []
        else:
            jacks = [s * 8 + JACK for s in (3, 2, 1, 0)]
            suit = [] if self.kind == 4 else [self.kind * 8 + r for r in (7, 3, 6, 5, 2, 1, 0)]
            self.trump_order = jacks + suit

    def legal(self, hand, lead):
        if lead is None:
            return hand
        f = hand & self.group_mask[self.group[lead]]
        return f if f else hand

    def beats(self, c, w):
        gc, gw = self.group[c], self.group[w]
        if gc == gw:
            return self.power[c] > self.power[w]
        return gc == 4

    def winner(self, cs):
        """Index (0-2) of the winning card of a trick in play order."""
        w = 0
        for i in (1, 2):
            if self.beats(cs[i], cs[w]):
                w = i
        return w

    def matadors(self, twelve):
        top = twelve >> self.trump_order[0] & 1
        n = 0
        for c in self.trump_order:
            if (twelve >> c & 1) != top:
                break
            n += 1
        return n

    def score(self, pts, dtricks, ftricks, twelve):
        """Seeger-Fabian points of the declarer (bid 18, no announcements)."""
        if self.null:
            base = 35 if self.hand else 23
            return base + 50 if dtricks == 0 else -2 * base - 50
        schneider = pts >= 90 or pts <= 30
        schwarz = dtricks == 0 or ftricks == 0
        level = 1 + self.hand + schneider + schwarz
        value = BASE[self.kind] * (self.matadors(twelve) + level)
        value = max(value, 18)
        return value + 50 if pts >= 61 else -2 * value - 50

    def won(self, pts, dtricks):
        return dtricks == 0 if self.null else pts >= 61


# --- positions ---------------------------------------------------------------


class Position:
    """A position at the start of a trick, with the history of the game.

    `hands` are the remaining cards of seats 0-2, `skat` the skat, `tricks` the
    completed tricks as (leader, [c0, c1, c2]) in play order, `leader` the
    seat to lead. `bid` and `auction` (the bid of each seat) are the auction the players saw;
    by default that of the play league, which holds none: the declarer bid 18, the others
    nothing."""

    def __init__(self, game, declarer, hands, skat, tricks, leader, label="", points=0, dtricks=0, ftricks=0,
                 bid=18, auction=None):
        self.rules = Rules(game)
        self.bid = bid
        self.auction = list(auction) if auction is not None else [bid if s == declarer else 0 for s in range(3)]
        self.game = game
        self.declarer = declarer
        self.hands = list(hands)
        self.skat = skat
        self.tricks = [(l, list(cs)) for l, cs in tricks]
        self.leader = leader
        self.label = label
        r = self.rules
        self.points = points  # declarer's card points from the tricks so far
        self.dtricks, self.ftricks = dtricks, ftricks
        self.played = [0, 0, 0]  # cards each seat played so far
        self.void = [set(), set(), set()]  # groups each seat is known to lack
        for l, cs in self.tricks:
            for i, c in enumerate(cs):
                s = (l + i) % 3
                self.played[s] |= 1 << c
                if i > 0 and r.group[c] != r.group[cs[0]]:
                    self.void[s].add(r.group[cs[0]])
            w = (l + r.winner(cs)) % 3
            if w == declarer:
                self.points += sum(POINTS[c % 8] for c in cs)
                self.dtricks += 1
            else:
                self.ftricks += 1
        n = len(self.tricks)
        sizes = {bin(h).count("1") for h in self.hands}
        if len(sizes) != 1 or bin(skat).count("1") != 2 or (n and sizes != {10 - n}):
            raise ValueError("hands do not fit the tricks")
        if self.dtricks + self.ftricks + sizes.pop() != 10:
            raise ValueError("the tricks so far and the hands do not make ten tricks")
        parts = self.hands + [skat] + [m for _, cs in self.tricks for m in [mask(cs)]]
        if bin(mask(c for m in parts for c in cards_of(m))).count("1") != sum(bin(m).count("1") for m in parts):
            raise ValueError("a card occurs twice")

    @staticmethod
    def from_record(rec, cut):
        """The position of a record of `skat-research games` after `cut` tricks."""
        tricks = [(t["leader"], [card(c) for c in t["cards"]]) for t in rec["tricks"]]
        if cut >= len(tricks):
            raise ValueError("the game ended before the cut")
        hands = [mask(card(c) for c in h) for h in rec["hands"]]
        for l, cs in tricks[:cut]:
            for i, c in enumerate(cs):
                hands[(l + i) % 3] &= ~(1 << c)
        label = f'{rec["stratum"]}/{rec["deal"]}@{cut}'
        return Position(rec["game"], rec["declarer"], hands, mask(card(c) for c in rec["skat"]),
                        tricks[:cut], tricks[cut][0], label, bid=rec.get("bid", 18), auction=rec.get("auction"))

    @property
    def left(self):
        return bin(self.hands[0]).count("1")

    def decided(self):
        """Null games the declarer already lost."""
        return self.rules.null and self.dtricks > 0


def worlds_of(pos, skat_public=False, max_worlds=None, seed=0):
    """All deals of the unseen cards consistent with the voids; the true deal first.

    A world is (hands, skat). With `skat_public` the skat is known to every
    seat. With `max_worlds` a uniform random subset of that size (with the true
    deal) is used instead: a smaller game, not the same one."""
    r = pos.rules
    k = pos.left
    true = (tuple(pos.hands), pos.skat)
    pool = pos.hands[0] | pos.hands[1] | pos.hands[2] | (0 if skat_public else pos.skat)
    pool_cards = cards_of(pool)

    def fits(s, h):
        return all(not (h & r.group_mask[g]) for g in pos.void[s])

    out = []
    seats = [0, 1, 2]
    for h0 in itertools.combinations(pool_cards, k):
        m0 = mask(h0)
        if not fits(0, m0):
            continue
        rest0 = [c for c in pool_cards if not m0 >> c & 1]
        for h1 in itertools.combinations(rest0, k):
            m1 = mask(h1)
            if not fits(1, m1):
                continue
            rest1 = [c for c in rest0 if not m1 >> c & 1]
            if skat_public:
                skats = [(pos.skat, mask(rest1))]
            else:
                skats = [(mask(s), mask(rest1) & ~mask(s)) for s in itertools.combinations(rest1, 2)]
            for s, m2 in skats:
                if fits(2, m2):
                    out.append(((m0, m1, m2), s))
    del seats
    out.sort(key=lambda w: w != true)
    assert out[0] == true
    if max_worlds is not None and len(out) > max_worlds:
        rng = random.Random(seed)
        out = [out[0]] + rng.sample(out[1:], max_worlds - 1)
    return out


# --- sequence forms ----------------------------------------------------------


class SeqForm:
    """Sequence form of one player: sequence 0 is the empty one.

    A forced move (an information set with one legal card) gets no sequence of
    its own: its card's sequence is the parent sequence, which keeps the
    programs small (most moves of an endgame are forced)."""

    def __init__(self):
        self.index = {}  # infoset key -> infoset id
        self.parent = []  # infoset -> parent sequence
        self.cards = []  # infoset -> legal cards (sorted)
        self.seqs = []  # infoset -> sequences of its cards
        self.keys = []
        self.n = 1

    def infoset(self, key, parent, legal):
        i = self.index.get(key)
        if i is None:
            i = len(self.parent)
            self.index[key] = i
            self.parent.append(parent)
            self.cards.append(legal)
            self.keys.append(key)
            if len(legal) == 1:
                self.seqs.append([parent])
            else:
                self.seqs.append(list(range(self.n, self.n + len(legal))))
                self.n += len(legal)
        else:
            assert self.parent[i] == parent and self.cards[i] == legal, "imperfect recall"
        return i

    def constraints(self):
        """E x = e for realization plans x."""
        rows, cols, vals = [0], [0], [1.0]
        r = 1
        for p, ss in zip(self.parent, self.seqs):
            if len(ss) == 1:
                continue
            rows.append(r); cols.append(p); vals.append(-1.0)
            for s in ss:
                rows.append(r); cols.append(s); vals.append(1.0)
            r += 1
        E = sp.csr_matrix((vals, (rows, cols)), shape=(r, self.n))
        e = np.zeros(r)
        e[0] = 1.0
        return E, e

    def pure(self, choice):
        """Realization plan of a pure strategy: choice[infoset] = index of its card."""
        x = np.zeros(self.n)
        x[0] = 1.0
        for i, p in enumerate(self.parent):
            x[self.seqs[i][choice[i]]] = x[p]
        return x

    def behavioural(self, probs):
        """Realization plan of a behavioural strategy: probs[infoset] = list of probabilities."""
        x = np.zeros(self.n)
        x[0] = 1.0
        for i, p in enumerate(self.parent):
            for s, q in zip(self.seqs[i], probs[i]):
                x[s] = x[p] * q
        return x

    def best(self, coef, sign):
        """Best response of a perfect-recall player: max (sign=1) or min (sign=-1) of coef . x."""
        val = np.array(coef, dtype=float) * sign
        choice = [0] * len(self.parent)
        for i in range(len(self.parent) - 1, -1, -1):  # children come after their parents
            if len(self.seqs[i]) == 1:
                continue
            vs = [val[s] for s in self.seqs[i]]
            j = int(np.argmax(vs))
            choice[i] = j
            val[self.parent[i]] += vs[j]
        return sign * val[0], choice


VERBOSE = bool(os.environ.get("ENDGAME_VERBOSE"))
LP_METHOD = os.environ.get("ENDGAME_LP", "highs-ipm")

UTILITIES = ("points", "win", "score")


class Game:
    """The endgame of a position as a game tree over all worlds."""

    def __init__(self, pos, worlds, utility="points", skat_public=False):
        if utility not in UTILITIES:
            raise ValueError(utility)
        if pos.rules.null and utility == "points":
            utility = "win"
        self.pos, self.worlds, self.utility = pos, worlds, utility
        self.skat_public = skat_public
        d = pos.declarer
        self.L, self.R = (d + 1) % 3, (d + 2) % 3
        self.D, self.TL, self.TR, self.TC, self.TO = (SeqForm() for _ in range(5))
        self.sf = {"D": self.D, "L": self.TL, "R": self.TR, "comm": self.TC, "omni": self.TO}
        term = {k: [] for k in ("w", "u", "D", "L", "R", "comm", "omni")}
        self.dd = np.zeros(len(worlds))
        # PIMC: per role and infoset, sum over its worlds of the double-dummy values of its cards
        self.pimc_acc = {"D": {}, "L": {}, "R": {}}
        self.nodes = 0
        weight = 1.0 / len(worlds)
        for wi, (hands, skat) in enumerate(worlds):
            self._world = wi
            self._hands0 = hands
            self._skat = skat
            self.dd[wi] = self._walk(list(hands), pos.leader, [], (), pos.points, pos.dtricks,
                                     pos.ftricks, {"D": 0, "L": 0, "R": 0, "comm": 0, "omni": 0}, term, weight)
        self.term = {k: np.array(v, dtype=float if k in ("w", "u") else np.int64) for k, v in term.items()}

    def _key(self, role, seat, hist):
        h0 = self._hands0
        if role == "D":
            known = None if (self.pos.rules.hand or self.skat_public) else self._skat
            return (h0[seat], known, hist)
        if role in ("L", "R"):
            return (h0[seat], hist)
        if role == "comm":
            return (h0[self.L], h0[self.R], hist)
        return (self._world, hist)

    def _utility(self, pts, dtr, ftr):
        r = self.pos.rules
        if self.utility == "points":
            return pts + (0 if r.null else points_of(self._skat))
        total = pts + (0 if r.null else points_of(self._skat))
        if self.utility == "win":
            return 1.0 if r.won(total, dtr) else 0.0
        d = self.pos.declarer
        twelve = self._hands0[d] | self._skat | self.pos.played[d]
        return r.score(total, dtr, ftr, twelve)

    def _walk(self, hands, seat, trick, hist, pts, dtr, ftr, seqs, term, weight):
        r = self.pos.rules
        self.nodes += 1
        if len(trick) == 3:
            leader = (seat) % 3  # seat is the leader of the trick here
            w = (leader + r.winner(trick)) % 3
            if w == self.pos.declarer:
                pts += sum(POINTS[c % 8] for c in trick)
                dtr += 1
            else:
                ftr += 1
            seat, trick = w, []
            if (r.null and dtr > 0) or not any(hands):
                u = self._utility(pts, dtr, ftr)
                term["w"].append(weight); term["u"].append(u)
                for k in ("D", "L", "R", "comm", "omni"):
                    term[k].append(seqs[k])
                return u
        mover = (seat + len(trick)) % 3
        lead = trick[0] if trick else None
        legal = cards_of(r.legal(hands[mover], lead))
        if mover == self.pos.declarer:
            roles = ["D"]
        else:
            roles = ["L" if mover == self.L else "R", "comm", "omni"]
        ids = {}
        for role in roles:
            ids[role] = self.sf[role].infoset(self._key(role, mover, hist), seqs[role], legal)
        vals = []
        for j, c in enumerate(legal):
            child = dict(seqs)
            for role in roles:
                child[role] = self.sf[role].seqs[ids[role]][j]
            hands[mover] &= ~(1 << c)
            v = self._walk(hands, seat, trick + [c], hist + (c,), pts, dtr, ftr, child, term, weight)
            hands[mover] |= 1 << c
            vals.append(v)
        acc = self.pimc_acc[roles[0]].setdefault(ids[roles[0]], [0.0] * len(legal))
        for j, v in enumerate(vals):
            acc[j] += weight * v
        return max(vals) if mover == self.pos.declarer else min(vals)

    # -- payoffs --

    def payoff(self, rows, cols, weights=None):
        """Matrix A[rows-seq, cols-seq] = sum over terminals of chance * u (* weights)."""
        t = self.term
        v = t["w"] * t["u"] * (1.0 if weights is None else weights)
        return sp.csr_matrix((v, (t[rows], t[cols])), shape=(self.sf[rows].n, self.sf[cols].n))

    def coef(self, role, reach):
        """Coefficients over the sequences of `role` given the reach of the others."""
        t = self.term
        return np.bincount(t[role], weights=t["w"] * t["u"] * reach, minlength=self.sf[role].n)

    def reach(self, **plans):
        t = self.term
        r = np.ones(len(t["w"]))
        for role, x in plans.items():
            r = r * x[t[role]]
        return r

    def expected(self, **plans):
        return float(np.sum(self.term["w"] * self.term["u"] * self.reach(**plans)))

    def umax(self):
        return float(self.term["u"].max())

    def umin(self):
        return float(self.term["u"].min())


# --- linear programs ---------------------------------------------------------


def zero_sum(A, sfx, sfy):
    """max over x min over y of x^T A y for sequence forms sfx, sfy; returns value, x, y."""
    E, e = sfx.constraints()
    F, f = sfy.constraints()
    nx, mq = sfx.n, F.shape[0]
    c = np.concatenate([np.zeros(nx), -f])
    A_ub = sp.hstack([-A.T, F.T]).tocsr()
    A_eq = sp.hstack([E, sp.csr_matrix((E.shape[0], mq))]).tocsr()
    bounds = [(0, None)] * nx + [(None, None)] * mq
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(sfy.n), A_eq=A_eq, b_eq=e, bounds=bounds, method=LP_METHOD)
    if res.status != 0:
        raise RuntimeError(res.message)
    x = np.clip(res.x[:nx], 0, None)
    y = np.clip(-res.ineqlin.marginals, 0, None)
    return -res.fun, x, y


class Pairs:
    """Products of the two defenders' sequences, for the team's best response and its relaxation.

    A variable w(a, b) stands for xL(a) * xR(b) for every pair of sequences a, b
    of the left and right defender whose information sets occur together on a
    path (and for the other cards of these information sets). The constraints
    split w along the information sets of either defender, as the sequence form
    splits a realization plan (von Stengel and Forges 2008; Farina et al. 2021):

        sum_a in I  w(a, b) = w(parent(I), b),   sum_b in J  w(a, b) = w(a, parent(J)),

    with w(0, 0) = 1. With binary w(a, 0) and w(0, b) every feasible w is the
    product of two pure plans, so the mixed-integer program is the exact best
    response of the team; without integrality it is a relaxation (correlation
    plans) whose maxmin value bounds the TMECor value."""

    def __init__(self, game):
        t = game.term
        L, R = game.TL, game.TR
        ownL = np.full(L.n, -1)
        for i, ss in enumerate(L.seqs):
            if len(ss) > 1:
                ownL[ss] = i
        ownR = np.full(R.n, -1)
        for i, ss in enumerate(R.seqs):
            if len(ss) > 1:
                ownR[ss] = i

        def chain(sf, own, s):
            out = []
            while s != 0:
                out.append(int(own[s]))
                s = sf.parent[own[s]]
            out.append(-1)
            return out

        cl = {s: chain(L, ownL, s) for s in set(t["L"].tolist())}
        cr = {s: chain(R, ownR, s) for s in set(t["R"].tolist())}
        Q = set()
        for a, b in set(zip(t["L"].tolist(), t["R"].tolist())):
            for i in cl[a]:
                for j in cr[b]:
                    Q.add((i, j))
        seqsL = lambda i: [0] if i < 0 else L.seqs[i]
        seqsR = lambda j: [0] if j < 0 else R.seqs[j]
        index = {}
        for i, j in sorted(Q):
            for a in seqsL(i):
                for b in seqsR(j):
                    if (a, b) not in index:
                        index[(a, b)] = len(index)
        rows, cols, vals = [0], [index[(0, 0)]], [1.0]
        rhs = [1.0]
        r = 1
        for i, j in Q:
            if i >= 0:
                p = L.parent[i]
                for b in seqsR(j):
                    for a in L.seqs[i]:
                        rows.append(r); cols.append(index[(a, b)]); vals.append(1.0)
                    rows.append(r); cols.append(index[(p, b)]); vals.append(-1.0)
                    rhs.append(0.0)
                    r += 1
            if j >= 0:
                p = R.parent[j]
                for a in seqsL(i):
                    for b in R.seqs[j]:
                        rows.append(r); cols.append(index[(a, b)]); vals.append(1.0)
                    rows.append(r); cols.append(index[(a, p)]); vals.append(-1.0)
                    rhs.append(0.0)
                    r += 1
        self.n = len(index)
        self.E = sp.csr_matrix((vals, (rows, cols)), shape=(r, self.n))
        self.e = np.array(rhs)
        self.term = np.array([index[(a, b)] for a, b in zip(t["L"].tolist(), t["R"].tolist())], dtype=np.int64)
        keys = list(index)
        self.left = np.array([a for a, _ in keys], dtype=np.int64)
        self.right = np.array([b for _, b in keys], dtype=np.int64)
        self.integral = np.array([(a == 0) != (b == 0) for a, b in keys], dtype=float)


def pairs_of(game):
    if getattr(game, "_pairs", None) is None:
        game._pairs = Pairs(game)
    return game._pairs


def _team_milp(game, y, time_limit):
    P = pairs_of(game)
    t = game.term
    c = np.bincount(P.term, weights=t["w"] * t["u"] * y[t["D"]], minlength=P.n)
    res = milp(c, constraints=[LinearConstraint(P.E, P.e, P.e)], integrality=P.integral, bounds=Bounds(0, 1),
               options={"time_limit": time_limit, "mip_rel_gap": 0})
    if res.x is None:
        raise RuntimeError(res.message)
    w = np.round(res.x)
    xL = np.zeros(game.TL.n)
    xR = np.zeros(game.TR.n)
    xL[P.left[P.right == 0]] = w[P.right == 0]
    xR[P.right[P.left == 0]] = w[P.left == 0]
    xL[0] = xR[0] = 1.0
    # the exact value of the rounded plan
    return game.expected(D=y, L=xL, R=xR), xL, xR, res


def team_best(game, y, time_limit=120):
    """The defenders' best joint pure plan against the declarer's plan y (a MILP).

    Returns (declarer value, xL, xR, solved to optimality)."""
    v, xL, xR, res = _team_milp(game, y, time_limit)
    return v, xL, xR, res.status == 0


def guarantee(game, y, time_limit=120):
    """The guarantee of the declarer's plan y: its value against the team's best response.

    Returns (lower, upper) bounds; they are equal when the MILP was solved to optimality.
    Otherwise (time limit) the upper bound is the best joint plan found and the lower
    bound the MILP's dual bound."""
    v, _, _, res = _team_milp(game, y, time_limit)
    if res.status == 0:
        return v, v
    lo = getattr(res, "mip_dual_bound", None)
    return (-math.inf if lo is None or not math.isfinite(lo) else min(float(lo), v)), v


def relaxed(game):
    """The declarer's value against the relaxed team (correlation plans): a lower bound on
    the TMECor value. Returns (value, the declarer's plan, the team's correlation plan)."""
    P = pairs_of(game)
    t = game.term
    F, f = game.D.constraints()
    A = sp.csr_matrix((t["w"] * t["u"], (t["D"], P.term)), shape=(game.D.n, P.n))
    mq = F.shape[0]
    c = np.concatenate([np.zeros(P.n), f])
    A_ub = sp.hstack([A, -F.T]).tocsr()
    A_eq = sp.hstack([P.E, sp.csr_matrix((P.E.shape[0], mq))]).tocsr()
    bounds = [(0, None)] * P.n + [(None, None)] * mq
    res = linprog(c, A_ub=A_ub, b_ub=np.zeros(game.D.n), A_eq=A_eq, b_eq=P.e, bounds=bounds, method=LP_METHOD)
    if res.status != 0:
        raise RuntimeError(res.message)
    return res.fun, np.clip(-res.ineqlin.marginals, 0, None), np.clip(res.x[:P.n], 0, None)


def declarer_best(game, **team):
    """Value of the declarer's best response to fixed defender plans (dict of plans)."""
    v, _ = game.D.best(game.coef("D", game.reach(**team)), 1)
    return v


def team_alternate(game, y, starts, rounds=20):
    """A good (not always best) joint pure plan of the defenders against the declarer's
    plan y: alternating best responses of one defender to the other, from several starts.
    Returns the best (declarer value, xL, xR)."""
    t = game.term
    c = t["w"] * t["u"] * y[t["D"]]
    best = (math.inf, None, None)
    for xL, xR in starts:
        v = float(np.sum(c * xL[t["L"]] * xR[t["R"]]))
        for _ in range(rounds):
            _, ch = game.TR.best(np.bincount(t["R"], weights=c * xL[t["L"]], minlength=game.TR.n), -1)
            xR = game.TR.pure(ch)
            w, ch = game.TL.best(np.bincount(t["L"], weights=c * xR[t["R"]], minlength=game.TL.n), -1)
            xL = game.TL.pure(ch)
            if w > v - 1e-12:
                v = min(v, w)
                break
            v = w
        if v < best[0]:
            best = (v, xL, xR)
    return best


def tmecor(game, init=(), tol=1e-7, max_iter=2000, time_limit=120, milp_limit=120, seed=0):
    """Team-maxmin equilibrium with correlation: its value, bracketed and usually exact.

    * Lower bound: the declarer's value against the relaxed team of `relaxed`
      (correlation plans instead of mixtures of joint plans), and against the
      communicating defenders.
    * Upper bound: the declarer's best response to an uncorrelated profile of the
      defenders (alternating LPs from the marginals of the relaxed plan and from
      `init`), which is also an upper bound on the TME value; then, while the
      bounds differ, column generation: the master LP is the declarer's value
      against mixtures of the team's columns (joint pure plans), the columns
      come from alternating best responses of the defenders and from the exact
      team best response (a MILP), whose value at the declarer's plan is a
      lower bound too.

    Stops when the bounds meet (the value is exact, with a certificate) or after
    `time_limit` seconds. Returns a dict with the bounds."""
    t0 = time.time()
    rng = np.random.default_rng(seed)
    lower, y_rel, w = relaxed(game)
    relaxed_value = lower
    lower = max(lower, zero_sum(game.payoff("D", "comm"), game.D, game.TC)[0])
    P = pairs_of(game)
    rL = np.zeros(game.TL.n)
    rR = np.zeros(game.TR.n)
    rL[P.left[P.right == 0]] = w[P.right == 0]
    rR[P.right[P.left == 0]] = w[P.left == 0]
    rL[0] = rR[0] = 1.0
    tme, profile = tme_upper(game, [(rL, rR)] + list(init))
    upper = tme
    out = {"relaxed": relaxed_value, "tme_upper": tme, "iterations": 0, "columns": 0, "milps": 0}
    close = lambda: upper - lower <= tol * max(1.0, abs(upper))
    if close():
        out.update(lower=lower, upper=upper, seconds=time.time() - t0)
        return out

    F, f = game.D.constraints()
    cols = []  # (xL, xR, coefficient vector over declarer sequences): mixtures of joint plans
    seen = set()

    def add(xL, xR):
        k = (xL.tobytes(), xR.tobytes())
        if k in seen:
            return False
        seen.add(k)
        cols.append((xL, xR, game.coef("D", game.reach(L=xL, R=xR))))
        return True

    def random_plan(sf):
        return sf.pure([int(rng.integers(len(cs))) for cs in sf.cards])

    # the uncorrelated profile is a column too (a mixture of joint plans), the others are pure
    add(*profile)
    for xL, xR in init:
        add(xL, xR)
    br, xL, xR, ok = team_best(game, y_rel, time_limit=milp_limit)
    if ok:
        lower = max(lower, br)
    add(xL, xR)
    milps = 1
    stable = None  # the declarer plan of the last exact pricing, for smoothing
    it = 0
    stall, last = 0, math.inf
    for it in range(max_iter):
        J = len(cols)
        C = np.column_stack([c for _, _, c in cols])
        mq = F.shape[0]
        cvec = np.concatenate([np.zeros(J), f])
        A_ub = sp.hstack([sp.csr_matrix(C), -F.T]).tocsr()
        A_eq = sp.hstack([sp.csr_matrix(np.ones((1, J))), sp.csr_matrix((1, mq))]).tocsr()
        bounds = [(0, None)] * J + [(None, None)] * mq
        res = linprog(cvec, A_ub=A_ub, b_ub=np.zeros(game.D.n), A_eq=A_eq, b_eq=[1.0], bounds=bounds,
                      method=LP_METHOD)
        if res.status != 0:
            raise RuntimeError(res.message)
        upper = min(upper, res.fun)
        mu = np.clip(res.x[:J], 0, None)
        y = np.clip(-res.ineqlin.marginals, 0, None)
        if close() or time.time() - t0 > time_limit:
            break
        order = np.argsort(-mu)[:3]
        starts = [(cols[j][0], cols[j][1]) for j in order]
        starts += [(random_plan(game.TL), random_plan(game.TR)) for _ in range(2)]
        stall = stall + 1 if res.fun > last - tol * max(1.0, abs(res.fun)) else 0
        last = res.fun
        found = False
        # the heuristic columns, unless the master value stopped falling (dual degeneracy)
        for yy in ([] if stall >= 3 else [y] if stable is None else [0.5 * (y + stable), y]):
            v, xL, xR = team_alternate(game, yy, starts)
            # a heuristic column must close a tenth of the gap, else the exact pricing runs
            gain = max(0.1 * (res.fun - lower), tol * max(1.0, abs(res.fun)))
            if game.expected(D=yy, L=xL, R=xR) < res.fun - gain and add(xL, xR):
                found = True
                break
        if VERBOSE:
            print(f"  column generation {it}: [{lower:.6f}, {upper:.6f}] columns {J}"
                  f"{'' if found else ' (milp)'}", file=sys.stderr)
        if found:
            continue
        br, xL, xR, ok = team_best(game, y, time_limit=milp_limit)
        milps += 1
        if ok:
            lower = max(lower, br)
        stable = y
        stall = 0
        if not add(xL, xR) and ok:
            lower = max(lower, res.fun)  # no improving column exists
    out.update(lower=lower, upper=upper, iterations=it + 1, columns=len(cols), milps=milps,
               seconds=time.time() - t0)
    return out


def tme_upper(game, starts, rounds=30, tol=1e-9):
    """The declarer's value against the best uncorrelated defender profile found by
    alternating LPs (an upper bound on the TME value), from several starts.
    Returns the value and the profile."""
    best, profile = math.inf, None
    for xL, xR in starts:
        v = declarer_best(game, L=xL, R=xR)
        for _ in range(rounds):
            # the left defender's best mixed plan against xR, then the right one's against it
            A = game.payoff("D", "L", weights=xR[game.term["R"]])
            _, _, xL = zero_sum(A, game.D, game.TL)
            A = game.payoff("D", "R", weights=xL[game.term["L"]])
            v2, _, xR = zero_sum(A, game.D, game.TR)
            done = v - v2 < tol
            v = min(v, v2)
            if done:
                break
        if v < best:
            best, profile = v, (xL, xR)
    return best, profile


# --- strategies --------------------------------------------------------------


def pimc_plans(game):
    """Pure plans of PIMC over all consistent worlds (the same prior), ties to the lowest card."""
    plans = {}
    for role, sign in (("D", 1), ("L", -1), ("R", -1)):
        sf = game.sf[role]
        choice = [0] * len(sf.parent)
        for i, acc in game.pimc_acc[role].items():
            best = None
            for j, v in enumerate(acc):
                if best is None or sign * v > sign * acc[best] + 1e-12:
                    best = j
            choice[i] = best
        plans[role] = sf.pure(choice)
    return plans


class House:
    """The house agent (`skat-house`) over the engine protocol, one table per question."""

    def __init__(self, binary):
        self.proc = subprocess.Popen([binary], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
                                     bufsize=1)
        self.id = 0
        hello = self.ask({"type": "hello", "id": 0, "protocol": 1})
        if "play" not in hello.get("capabilities", []):
            raise RuntimeError("the house agent does not play")
        self.memo = {}
        self.questions = 0

    def send(self, msg):
        self.proc.stdin.write(json.dumps(msg) + "\n")
        self.proc.stdin.flush()

    def ask(self, msg):
        self.send(msg)
        line = self.proc.stdout.readline()
        if not line:
            raise RuntimeError("the house agent stopped")
        return json.loads(line)

    def card(self, pos, seat, hand0, skat, hist, seed):
        """The house agent's card for `seat` holding `hand0` at the start of the endgame
        after the endgame cards `hist` (skat: the declarer's skat, if it knows it), with the
        history of the game before the endgame and its auction."""
        key = (pos.label, pos.game, tuple(map(tuple, map(lambda t: t[1], pos.tricks))), seat, hand0, skat, hist, seed)
        if key in self.memo:
            return self.memo[key]
        r = pos.rules
        tricks = [{"leader": l, "cards": [name(c) for c in cs]} for l, cs in pos.tricks]
        leader, cur = pos.leader, []
        hand = hand0
        for c in hist:
            cur.append(c)
            if (leader + len(cur) - 1) % 3 == seat:
                hand &= ~(1 << c)
            if len(cur) == 3:
                tricks.append({"leader": leader, "cards": [name(x) for x in cur]})
                leader = (leader + r.winner(cur)) % 3
                cur = []
        lead = cur[0] if cur else None
        self.id += 1
        table = f"q{self.id}"
        self.send({"type": "start", "table": table, "seat": seat, "hand": names(hand0 | pos.played[seat]),
                   "seed": seed})
        ans = self.ask({"type": "play", "id": self.id, "table": table, "seat": seat, "hand": names(hand),
                        "legal": names(r.legal(hand, lead)), "declarer": pos.declarer, "game": pos.game,
                        "bid": pos.bid, "tricks": tricks, "trick": {"leader": leader, "cards": [name(c) for c in cur]},
                        "skat": None if skat is None else names(skat), "open": None, "auction": pos.auction})
        self.send({"type": "end", "table": table, "seat": seat, "result": None})
        if "card" not in ans:
            raise RuntimeError(f"house agent: {ans}")
        c = card(ans["card"])
        self.memo[key] = c
        self.questions += 1
        return c

    def close(self):
        try:
            self.send({"type": "bye"})
            self.proc.wait(timeout=5)
        except Exception:
            self.proc.kill()


def house_plans(game, house, seeds):
    """Behavioural plans of the house agent: the frequencies of its cards over `seeds`."""
    pos = game.pos
    plans = {}
    for role in ("D", "L", "R"):
        sf = game.sf[role]
        seat = pos.declarer if role == "D" else (game.L if role == "L" else game.R)
        probs = []
        for i, k in enumerate(sf.keys):
            if role == "D":
                hand0, skat, hist = k
                if pos.rules.hand:
                    skat = None
                elif skat is None:  # a public skat: the declarer knows the real one
                    skat = pos.skat
            else:
                (hand0, hist), skat = k, None
            counts = [0] * len(sf.cards[i])
            for s in seeds:
                c = house.card(pos, seat, hand0, skat, hist, s)
                if c not in sf.cards[i]:
                    raise RuntimeError(f"house agent: illegal card {name(c)} in {pos.label}")
                counts[sf.cards[i].index(c)] += 1
            probs.append([n / len(seeds) for n in counts])
        plans[role] = sf.behavioural(probs)
    return plans


# --- analysis of one position ------------------------------------------------


def analyse(pos, utility="points", skat_public=False, max_worlds=None, house=None, seeds=(1,), time_limit=120,
            milp_limit=120):
    t0 = time.time()
    worlds = worlds_of(pos, skat_public, max_worlds)
    g = Game(pos, worlds, utility, skat_public)
    out = {"position": pos.label, "game": pos.game, "left": pos.left, "utility": g.utility,
           "skat": "public" if skat_public else "hidden", "worlds": len(worlds), "nodes": g.nodes,
           "terminals": len(g.term["w"]), "infosets": {k: len(s.parent) for k, s in g.sf.items()},
           "true_dd": float(g.dd[0]), "dd": float(g.dd.mean())}
    out["omni"] = zero_sum(g.payoff("D", "omni"), g.D, g.TO)[0]
    out["comm"] = zero_sum(g.payoff("D", "comm"), g.D, g.TC)[0]
    pim = pimc_plans(g)
    sol = tmecor(g, init=[(pim["L"], pim["R"])], time_limit=time_limit, milp_limit=milp_limit)
    out["relaxed"] = sol["relaxed"]
    out["tme_upper"] = sol["tme_upper"]
    out["tmecor_lower"], out["tmecor_upper"] = sol["lower"], sol["upper"]
    out["exact"] = bool(sol["upper"] - sol["lower"] <= 1e-6 * max(1.0, abs(sol["upper"])))
    out["tmecor"] = sol["upper"] if out["exact"] else None
    for k in ("columns", "iterations", "milps"):
        out[k] = sol[k]
    strategies = {"pimc": pim}
    if house is not None:
        strategies["house"] = house_plans(g, house, seeds)
    for nm, pl in strategies.items():
        # the declarer's guarantee; when the team's MILP hits its time limit only a bracket
        # (it is at most the TMECor value too), and no number
        lo, hi = guarantee(g, pl["D"], time_limit=milp_limit)
        out[f"{nm}_declarer_ok"] = lo == hi
        out[f"{nm}_declarer"] = hi if lo == hi else None
        if lo != hi:
            out[f"{nm}_declarer_bracket"] = [lo, min(hi, sol["upper"])]
        out[f"{nm}_defenders"] = declarer_best(g, L=pl["L"], R=pl["R"])  # best response to them
        out[f"{nm}_self"] = g.expected(D=pl["D"], L=pl["L"], R=pl["R"])
    out["seconds"] = round(time.time() - t0, 2)
    return out


# --- command line ------------------------------------------------------------


def cmd_solve(a):
    house = House(a.house) if a.house else None
    seeds = list(range(1, a.house_seeds + 1))
    done = set()
    if a.out and os.path.exists(a.out):
        with open(a.out) as f:
            for line in f:
                r = json.loads(line)
                done.add((r["position"], r["utility"], r["skat"]))  # also the skipped ones
    recs = []
    for fn in a.records:
        with open(fn) as f:
            recs += [json.loads(l) for l in f if l.strip()]
    k, n = (int(x) for x in a.shard.split("/"))
    out = open(a.out, "a") if a.out else sys.stdout
    started = set()
    marks = None
    if a.out:
        if os.path.exists(a.out + ".started"):
            with open(a.out + ".started") as f:
                started = {l.strip() for l in f} - {f"{p} {sk} {u}" for p, u, sk in done}
        marks = open(a.out + ".started", "a")
    count = 0
    for i, rec in enumerate(recs):
        if i % n != k:
            continue
        if a.games and rec["stratum"] not in a.games.split(","):
            continue
        if a.positions and f"{rec['stratum']}/{rec['deal']}@{10 - a.left}" not in a.positions.split(","):
            continue
        cut = 10 - a.left
        if cut >= len(rec["tricks"]):
            continue
        pos = Position.from_record(rec, cut)
        if pos.decided():
            continue
        util = "win" if pos.rules.null else a.utility
        if (pos.label, util, "public" if a.skat_public else "hidden") in done:
            continue
        if a.limit is not None and count >= a.limit:
            break
        count += 1
        if a.max_terminals is not None:
            g = Game(pos, worlds_of(pos, a.skat_public, a.max_worlds), a.utility, a.skat_public)
            if len(g.term["w"]) > a.max_terminals:
                out.write(json.dumps({"position": pos.label, "game": pos.game, "left": pos.left,
                                      "utility": g.utility, "skat": "public" if a.skat_public else "hidden",
                                      "skipped": len(g.term["w"])}) + "\n")
                out.flush()
                continue
            del g
        # a position that killed an earlier run (e.g. out of memory) is recorded as failed
        key = pos.label + " " + ("public" if a.skat_public else "hidden") + " " + util
        if key in started:
            r = {"position": pos.label, "game": pos.game, "left": pos.left, "utility": util,
                 "skat": "public" if a.skat_public else "hidden", "failed": "the run stopped on it"}
        else:
            if marks is not None:
                marks.write(key + "\n")
                marks.flush()
            try:
                r = analyse(pos, a.utility, a.skat_public, a.max_worlds, house, seeds, time_limit=a.time_limit,
                            milp_limit=a.milp_limit)
            except (MemoryError, RuntimeError) as e:
                if house is not None and house.proc.poll() is not None:
                    raise
                r = {"position": pos.label, "game": pos.game, "left": pos.left, "utility": util,
                     "skat": "public" if a.skat_public else "hidden", "failed": str(e)[:200]}
        out.write(json.dumps(r) + "\n")
        out.flush()
        if "failed" in r:
            print(f"{r['position']} failed: {r['failed']}", file=sys.stderr)
            continue
        print(f"{r['position']} {r['game']} worlds={r['worlds']} dd={r['dd']:.3f} "
              f"tmecor=[{r['tmecor_lower']:.3f}, {r['tmecor_upper']:.3f}] ({r['seconds']}s)", file=sys.stderr)
    if house is not None:
        house.close()


def mean_ci(xs):
    xs = [float(x) for x in xs]
    n = len(xs)
    m = sum(xs) / n
    if n < 2:
        return m, float("nan")
    sd = math.sqrt(sum((x - m) ** 2 for x in xs) / (n - 1))
    return m, 1.96 * sd / math.sqrt(n)


def tmecor_of(r):
    """The TMECor value of a result, the middle of its bracket if it is not exact."""
    return r["tmecor"] if r["tmecor"] is not None else 0.5 * (r["tmecor_lower"] + r["tmecor_upper"])


def cmd_table(a):
    rows = []
    for fn in a.results:
        with open(fn) as f:
            rows += [json.loads(l) for l in f if l.strip()]
    skipped = [r for r in rows if "skipped" in r]
    failed = [r for r in rows if "failed" in r]
    rows = [r for r in rows if "skipped" not in r and "failed" not in r]
    if skipped:
        print(f"skipped (more terminals than the limit): {len(skipped)} positions\n")
    if failed:
        print(f"failed (out of memory or time): {len(failed)} positions\n")
    for r in rows:
        r["tmecor_value"] = tmecor_of(r)
    # guarantees whose MILP stopped at its time limit: bracketed, left out of the means
    open_ = [(r, nm) for r in rows for nm in ("pimc", "house") if r.get(f"{nm}_declarer_ok") is False]
    if open_:
        print("declarer guarantees only bracketed (the team's MILP hit its time limit; left out of the means):")
        for r, nm in open_:
            lo, hi = r[f"{nm}_declarer_bracket"]
            print(f"- {r['position']} ({r['skat']} skat, {r['utility']}): {nm} decl. in [{lo:.3f}, {hi:.3f}]")
        print()
    groups = {}
    for r in rows:
        kind = "null" if r["game"].startswith("null") else ("grand" if r["game"].startswith("grand") else "suit")
        groups.setdefault((r["left"], r["skat"], r["utility"], kind), []).append(r)
    head = "| tricks left | skat | utility | game | positions | exact | "
    cols = [("dd", "E[DD]"), ("omni", "omni"), ("comm", "comm"), ("tmecor_value", "TMECor"),
            ("tme_upper", "TME ≤"), ("pimc_declarer", "PIMC decl."), ("pimc_defenders", "PIMC def."),
            ("house_declarer", "house decl."), ("house_defenders", "house def."), ("house_self", "house self-play")]
    print(head + " | ".join(c for _, c in cols) + " |")
    print("|" + " --- |" * (6 + len(cols)))
    for key in sorted(groups):
        rs = groups[key]
        cells = []
        for c, _ in cols:
            vs = [r[c] for r in rs if r.get(c) is not None]
            if not vs:
                cells.append("–")
                continue
            m, ci = mean_ci(vs)
            cells.append(f"{m:.3f} ± {ci:.3f}" if not math.isnan(ci) else f"{m:.3f}")
        exact = sum(1 for r in rs if r["exact"])
        print(f"| {key[0]} | {key[1]} | {key[2]} | {key[3]} | {len(rs)} | {exact} | " + " | ".join(cells) + " |")
    print()
    # differences per position (paired), with the share of positions where they are not zero
    gaps = [("dd", "E[DD] − TMECor", 1, True), ("comm", "TMECor − comm", -1, False),
            ("relaxed", "TMECor − relaxed", -1, False), ("tme_upper", "TME≤ − TMECor", 1, False),
            ("pimc_declarer", "TMECor − PIMC decl.", -1, False), ("pimc_defenders", "PIMC def. − TMECor", 1, False),
            ("house_declarer", "TMECor − house decl.", -1, False),
            ("house_defenders", "house def. − TMECor", 1, False)]
    print("| tricks left | skat | utility | game | positions | " + " | ".join(g for _, g, _, _ in gaps) + " |")
    print("|" + " --- |" * (5 + len(gaps)))
    for key in sorted(groups):
        rs = groups[key]
        cells = []
        for c, _, sgn, signed in gaps:
            vs = [sgn * (r[c] - r["tmecor_value"]) for r in rs if r.get(c) is not None]
            if not vs:
                cells.append("–")
                continue
            m, ci = mean_ci(vs)
            nz = sum(1 for v in vs if (abs(v) if signed else v) > 1e-6) / len(vs)
            cells.append(f"{m:.3f} ± {ci:.3f} ({100 * nz:.0f}%)" if not math.isnan(ci) else f"{m:.3f}")
        print(f"| {key[0]} | {key[1]} | {key[2]} | {key[3]} | {len(rs)} | " + " | ".join(cells) + " |")
    print()
    sizes = {}
    for r in rows:
        sizes.setdefault((r["left"], r["skat"]), []).append(r)
    print("| tricks left | skat | positions | worlds (median, max) | terminals (median, max) | "
          "declarer infosets (median) | defender infosets (median) | seconds (median, max) |")
    print("| --- | --- | --- | --- | --- | --- | --- | --- |")
    med = lambda xs: sorted(xs)[len(xs) // 2]
    for key in sorted(sizes):
        rs = sizes[key]
        w = [r["worlds"] for r in rs]
        t = [r["terminals"] for r in rs]
        s = [r["seconds"] for r in rs]
        print(f"| {key[0]} | {key[1]} | {len(rs)} | {med(w)}, {max(w)} | {med(t)}, {max(t)} | "
              f"{med([r['infosets']['D'] for r in rs])} | "
              f"{med([r['infosets']['L'] + r['infosets']['R'] for r in rs])} | {med(s)}, {max(s)} |")


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("solve", help="analyse the endgames of game records")
    s.add_argument("records", nargs="+", help="JSON lines of `skat-research games`")
    s.add_argument("--left", type=int, default=2, help="tricks left (default 2)")
    s.add_argument("--utility", choices=UTILITIES, default="points", help="null games always use win")
    s.add_argument("--skat-public", action="store_true", help="the defenders know the skat (a smaller game)")
    s.add_argument("--max-worlds", type=int, default=None, help="a random subset of the worlds")
    s.add_argument("--games", default=None, help="strata, e.g. suit,grand")
    s.add_argument("--house", default=None, help="the skat-house binary, to evaluate the house agent")
    s.add_argument("--house-seeds", type=int, default=1, help="seeds per question to the house agent")
    s.add_argument("--shard", default="0/1", help="K/N: records with index = K mod N")
    s.add_argument("--limit", type=int, default=None, help="at most this many positions")
    s.add_argument("--time-limit", type=float, default=120, help="seconds of column generation per position")
    s.add_argument("--milp-limit", type=float, default=120,
                   help="seconds per MILP (team best response); a guarantee whose MILP stops is only bracketed")
    s.add_argument("--positions", default=None, help="only these positions, e.g. grand/4@8,suit/8@8")
    s.add_argument("--max-terminals", type=int, default=None,
                   help="skip larger positions (recorded with their size as skipped)")
    s.add_argument("--out", default=None, help="append results here (positions already in it are skipped)")
    s.set_defaults(fn=cmd_solve)
    t = sub.add_parser("table", help="markdown tables of results")
    t.add_argument("results", nargs="+")
    t.set_defaults(fn=cmd_table)
    a = p.parse_args(argv)
    a.fn(a)


if __name__ == "__main__":
    main()
