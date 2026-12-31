#!/usr/bin/env python3
"""Tests of endgame.py: rules, hand-made positions with known values, and the
equilibrium computations against brute force over all joint plans of tiny games.

Run with ``python3 -I scripts/research/test_endgame.py`` (needs numpy and scipy).
"""

import importlib.util
import itertools
import os
import random
import unittest

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

_spec = importlib.util.spec_from_file_location(
    "endgame", os.path.join(os.path.dirname(os.path.abspath(__file__)), "endgame.py"))
eg = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(eg)

TOL = 1e-6


def hands(*hs):
    return [eg.mask(eg.card(c) for c in h.split()) for h in hs]


def position(game, declarer, h0, h1, h2, skat, leader=0, points=0, dtricks=None):
    hs = hands(h0, h1, h2)
    k = bin(hs[0]).count("1")
    d = (10 - k) if dtricks is None else dtricks
    return eg.Position(game, declarer, hs, hands(skat)[0], [], leader, points=points, dtricks=d,
                       ftricks=10 - k - d)


def all_plans(sf):
    """Realization plans of every pure strategy of a sequence form."""
    choices = [range(len(c)) for c in sf.cards]
    return [sf.pure(list(ch)) for ch in itertools.product(*choices)]


def brute_tmecor(g):
    """TMECor by definition: the declarer's best response to the best mixture of all joint plans."""
    cols = [g.coef("D", g.reach(L=xl, R=xr)) for xl in all_plans(g.TL) for xr in all_plans(g.TR)]
    F, f = g.D.constraints()
    J, mq = len(cols), F.shape[0]
    A_ub = sp.hstack([sp.csr_matrix(np.column_stack(cols)), -F.T]).tocsr()
    A_eq = sp.hstack([sp.csr_matrix(np.ones((1, J))), sp.csr_matrix((1, mq))]).tocsr()
    res = linprog(np.concatenate([np.zeros(J), f]), A_ub=A_ub, b_ub=np.zeros(g.D.n), A_eq=A_eq, b_eq=[1.0],
                  bounds=[(0, None)] * J + [(None, None)] * mq, method="highs")
    assert res.status == 0
    return res.fun


def tiny_games(count, seed):
    """Small games: two tricks left, the skat public, a few random worlds of a random deal."""
    rng = random.Random(seed)
    out = []
    while len(out) < count:
        cards = rng.sample(range(32), 8)
        game = rng.choice(["clubs", "spades", "grand", "null", "hearts"])
        d = rng.randrange(3)
        hs = [eg.mask(cards[0:2]), eg.mask(cards[2:4]), eg.mask(cards[4:6])]
        pos = eg.Position(game, d, hs, eg.mask(cards[6:8]), [], rng.randrange(3), points=rng.randrange(40, 70),
                          dtricks=4, ftricks=4)
        worlds = eg.worlds_of(pos, skat_public=True)
        worlds = [worlds[0]] + rng.sample(worlds[1:], rng.randrange(2, 6))
        g = eg.Game(pos, worlds, "points", skat_public=True)
        n = 1
        for sf in (g.TL, g.TR):
            for c in sf.cards:
                n *= len(c)
        if n <= 4096:
            out.append(g)
    return out


class Rules(unittest.TestCase):
    def test_trick_winner(self):
        grand = eg.Rules("grand")
        c = [eg.card(x) for x in ("CA", "C10", "DJ")]
        self.assertEqual(grand.winner(c), 2)  # a jack trumps
        clubs = eg.Rules("clubs")
        c = [eg.card(x) for x in ("HA", "H10", "C7")]
        self.assertEqual(clubs.winner(c), 2)
        c = [eg.card(x) for x in ("SJ", "CJ", "CA")]
        self.assertEqual(clubs.winner(c), 1)
        null = eg.Rules("null")
        c = [eg.card(x) for x in ("H10", "HJ", "H9")]
        self.assertEqual(null.winner(c), 1)  # in null the jack ranks between 10 and queen
        c = [eg.card(x) for x in ("H7", "CA", "SA")]
        self.assertEqual(null.winner(c), 0)

    def test_legal(self):
        spades = eg.Rules("spades")
        h = eg.mask(eg.card(x) for x in ("HJ", "S7", "C7"))
        # the jack is a trump: it follows a spade lead, not a heart lead
        self.assertEqual(eg.names(spades.legal(h, eg.card("SA"))), ["HJ", "S7"])
        self.assertEqual(eg.names(spades.legal(h, eg.card("HA"))), ["HJ", "S7", "C7"])

    def test_score(self):
        clubs = eg.Rules("clubs")
        twelve = eg.mask(eg.card(x) for x in ("CJ", "SJ", "D7"))
        self.assertEqual(clubs.matadors(twelve), 2)
        self.assertEqual(clubs.score(70, 6, 4, twelve), 12 * 3 + 50)  # with 2, game 3
        self.assertEqual(clubs.score(95, 8, 2, twelve), 12 * 4 + 50)  # schneider
        self.assertEqual(clubs.score(60, 5, 5, twelve), -2 * 36 - 50)
        self.assertEqual(eg.Rules("null").score(0, 0, 10, 0), 73)


class KnownValues(unittest.TestCase):
    def test_forced_last_trick(self):
        # Grand, one trick left, the declarer (forehand) leads; the defenders do not know
        # who holds which of CA, C10, C7, so there are 6 worlds, and every card is forced:
        # the declarer takes the 21 points exactly when it holds the ace.
        pos = position("grand", 0, "CA", "C10", "C7", "D7 D8", leader=0, points=60)
        worlds = eg.worlds_of(pos, skat_public=True)
        self.assertEqual(len(worlds), 6)
        r = eg.analyse(pos, skat_public=True)
        for k in ("dd", "omni", "comm", "tmecor", "tme_upper", "pimc_declarer", "pimc_defenders"):
            self.assertAlmostEqual(r[k], 60 + 21 / 3, places=6, msg=k)
        self.assertEqual(r["true_dd"], 81)

    def test_one_world_is_perfect_information(self):
        # with a single world every seat knows every card: all values are the open-hand value
        pos = position("hearts", 1, "HJ HA S7", "CJ H7 SA", "H10 S10 CK", "D7 D8", leader=2, points=40)
        g = eg.Game(pos, [(tuple(pos.hands), pos.skat)])
        value = g.dd[0]
        self.assertAlmostEqual(eg.zero_sum(g.payoff("D", "omni"), g.D, g.TO)[0], value, places=6)
        self.assertAlmostEqual(eg.zero_sum(g.payoff("D", "comm"), g.D, g.TC)[0], value, places=6)
        sol = eg.tmecor(g)
        self.assertAlmostEqual(sol["lower"], value, places=6)
        self.assertAlmostEqual(sol["upper"], value, places=6)
        pim = eg.pimc_plans(g)
        self.assertAlmostEqual(g.expected(D=pim["D"], L=pim["L"], R=pim["R"]), value, places=6)

    def test_strategy_fusion(self):
        # Null, the declarer (forehand) leads C8 or S8 and must not take a trick; the skat
        # is public. A lead is safe when a defender has to beat it: in world 1 middlehand
        # holds C9 H7 and rearhand C7 S7 (clubs are safe, spades are not), in world 2
        # middlehand holds S9 H7 and rearhand S7 C7. Open-handed the declarer leads the safe
        # suit and wins; not knowing the world, it wins with probability 1/2.
        skat = "D7 D8"
        w1 = (tuple(hands("C8 S8", "C9 H7", "C7 S7")), hands(skat)[0])
        w2 = (tuple(hands("C8 S8", "S9 H7", "S7 C7")), hands(skat)[0])
        pos = position("null", 0, "C8 S8", "C9 H7", "C7 S7", skat, leader=0, dtricks=0)
        g = eg.Game(pos, [w1, w2], "win", skat_public=True)
        self.assertAlmostEqual(float(g.dd.mean()), 1.0)
        sol = eg.tmecor(g)
        self.assertAlmostEqual(sol["lower"], 0.5, places=6)
        self.assertAlmostEqual(sol["upper"], 0.5, places=6)
        pim = eg.pimc_plans(g)
        # PIMC sees a sure win in both worlds for both leads... and guesses as well
        self.assertAlmostEqual(eg.team_best(g, pim["D"])[0], 0.5, places=6)


class Equilibria(unittest.TestCase):
    def test_tmecor_against_brute_force(self):
        for g in tiny_games(12, seed=7):
            want = brute_tmecor(g)
            sol = eg.tmecor(g)
            self.assertLessEqual(sol["lower"], want + TOL)
            self.assertGreaterEqual(sol["upper"], want - TOL)
            self.assertAlmostEqual(sol["upper"], sol["lower"], places=6)

    def test_team_best_response_against_brute_force(self):
        rng = np.random.default_rng(3)
        for g in tiny_games(8, seed=11):
            y = g.D.behavioural([list(rng.dirichlet(np.ones(len(c)))) for c in g.D.cards])
            want = min(g.expected(D=y, L=xl, R=xr) for xl in all_plans(g.TL) for xr in all_plans(g.TR))
            v, xl, xr, ok = eg.team_best(g, y)
            self.assertTrue(ok)
            self.assertAlmostEqual(v, want, places=6)
            lo, hi = eg.guarantee(g, y)
            self.assertEqual(lo, hi)
            self.assertAlmostEqual(hi, want, places=6)

    def test_guarantee_at_the_time_limit_is_a_bracket(self):
        # a MILP stopped at its time limit gives no number, only its dual bound and the
        # best plan found; `analyse` then reports the guarantee as bracketed
        real = eg.milp

        def stopped(*args, **kw):
            res = real(*args, **kw)
            res.status, res.mip_dual_bound = 1, res.fun - 1.0
            return res

        pos = position("grand", 0, "CA S7", "C10 S8", "C7 S9", "D7 D8", leader=1, points=50)
        g = eg.Game(pos, eg.worlds_of(pos, skat_public=True), skat_public=True)
        y = eg.pimc_plans(g)["D"]
        want = eg.guarantee(g, y)[1]
        eg.milp = stopped
        try:
            lo, hi = eg.guarantee(g, y)
        finally:
            eg.milp = real
        self.assertAlmostEqual(hi, want, places=6)
        self.assertAlmostEqual(lo, want - 1.0, places=6)
        real_guarantee = eg.guarantee
        eg.guarantee = lambda game, y, time_limit=120: (lambda v: (v - 1.0, v + 50.0))(real_guarantee(game, y)[1])
        try:
            r = eg.analyse(pos, skat_public=True)
        finally:
            eg.guarantee = real_guarantee
        self.assertFalse(r["pimc_declarer_ok"])
        self.assertIsNone(r["pimc_declarer"])
        blo, bhi = r["pimc_declarer_bracket"]
        self.assertLessEqual(blo, bhi)
        self.assertAlmostEqual(blo, want - 1.0, places=6)
        self.assertAlmostEqual(bhi, r["tmecor_upper"], places=6)

    def test_bounds(self):
        # the order of the values on endgames of random deals with the skat hidden
        rng = random.Random(5)
        for _ in range(3):
            cards = rng.sample(range(32), 8)
            hs = [eg.mask(cards[0:2]), eg.mask(cards[2:4]), eg.mask(cards[4:6])]
            pos = eg.Position(rng.choice(["clubs", "grand", "diamonds"]), rng.randrange(3), hs,
                              eg.mask(cards[6:8]), [], rng.randrange(3), points=50, dtricks=4, ftricks=4)
            r = eg.analyse(pos, time_limit=10)
            lo, hi = r["tmecor_lower"], r["tmecor_upper"]
            self.assertLessEqual(lo, hi + TOL)
            self.assertLessEqual(r["omni"], r["comm"] + TOL)
            self.assertLessEqual(r["comm"], lo + TOL)
            self.assertLessEqual(r["relaxed"], lo + TOL)
            self.assertLessEqual(hi, r["tme_upper"] + TOL)
            # the open-hand value bounds the value against omniscient defenders only
            self.assertLessEqual(r["omni"], r["dd"] + TOL)
            self.assertTrue(r["pimc_declarer_ok"])
            self.assertLessEqual(r["pimc_declarer"], hi + TOL)
            self.assertGreaterEqual(r["pimc_defenders"], lo - TOL)

if __name__ == "__main__":
    unittest.main()
