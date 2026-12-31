#!/usr/bin/env python3
"""Sizes of the game of Skat: exact counts and Monte Carlo estimates.

* deals: 32! / (10!^3 2!);
* auction: the number of public bidding histories of the ISkO auction as the
  engine plays it (`Skat.Engine.auction`), by dynamic programming over the
  valid bid values;
* card play of a fixed contract (declarer, game type, skat put away; chance
  deals the 10/10/10/2 cards after the skat was put away uniformly): the
  number of histories (nodes) and of information sets of the player to move,
  per number of cards played, estimated without bias from random playouts:
  a deal drawn uniformly and a path drawn by choosing uniformly among the
  legal cards (probability q) contribute N_deals / q nodes at every depth and
  N_deals / (q |I|) information sets, where |I| is the number of deals the
  player to move cannot tell apart (counted exactly, with the voids shown so
  far). Reported with a 95% interval over the playouts.

Pure Python, no dependencies: ``python3 -I scripts/research/sizes.py``.
"""

import argparse
import math
import random
from functools import lru_cache

SUITS = "DHSC"
POINTS = [0, 0, 0, 10, 2, 3, 4, 11]
JACK = 4
PLAIN = [0, 1, 2, 5, -1, 3, 4, 6]


def bid_values():
    vs = {23, 35, 46, 59}
    for base, top in [(9, 18), (10, 18), (11, 18), (12, 18), (24, 11)]:
        for k in range(2, top + 1):
            vs.add(base * k)
    return sorted(v for v in vs if v >= 18)


def auction_histories():
    """Number of complete public auction histories (bids, holds and passes, up to the
    winner, before the declaration), and the number including a passed-in deal."""
    values = bid_values()
    n = len(values)

    # f[i] = number of histories of a duel whose bids are among values[i:], the winner
    # being the listener if the bidder passes, else the bidder; we need, for the second
    # duel, the value reached: count histories by the index of the last bid held.
    @lru_cache(maxsize=None)
    def duel(i):
        """Histories of a duel with bids from values[i:], as a dict: index j of the final
        value (-1: no bid) -> (count of histories the bidder wins, count the listener wins)."""
        out = {}

        def add(j, bw, lw):
            a, b = out.get(j, (0, 0))
            out[j] = (a + bw, b + lw)

        # no bid at all: the bidder passes at once, the listener wins at the old value
        add(-1, 0, 1)
        # a history: a nonempty increasing sequence ending at index j; all held, then the
        # bidder passes (listener wins at values[j]) or the listener passes on the last bid
        # (bidder wins at values[j]); the number of increasing sequences ending at j with
        # first element >= i is 2^(j - i).
        for j in range(i, n):
            k = 2 ** (j - i)
            add(j, k, k)
        return out

    total = 0
    passed_in = 0
    # duel 1: middlehand bids to forehand from 18 (index 0)
    for j1, (b1, l1) in duel(0).items():
        # duel 2: rearhand bids to the winner, above the value reached
        for j2, (b2, l2) in duel(j1 + 1).items():
            count = (b1 + l1) * (b2 + l2)
            if j1 == -1 and j2 == -1:
                # nobody bid: forehand bids any value or passes (passed in)
                total += count * (n + 1)
                passed_in += count
            else:
                total += count
    return n, total, passed_in


# --- card play ---------------------------------------------------------------


class Rules:
    def __init__(self, kind):
        self.kind = kind  # 0-3 suit, 4 grand, 5 null
        self.group = [0] * 32
        self.power = [0] * 32
        for c in range(32):
            s, r = c // 8, c % 8
            if kind == 5:
                self.group[c], self.power[c] = s, r
            elif r == JACK:
                self.group[c], self.power[c] = 4, 20 + s
            elif kind == s:
                self.group[c], self.power[c] = 4, PLAIN[r]
            else:
                self.group[c], self.power[c] = s, PLAIN[r]

    def legal(self, hand, lead):
        if lead is None:
            return list(hand)
        f = [c for c in hand if self.group[c] == self.group[lead]]
        return f if f else list(hand)

    def winner(self, cs):
        w = 0
        for i in (1, 2):
            c, b = cs[i], cs[w]
            if (self.group[c] == self.group[b] and self.power[c] > self.power[b]) or \
                    (self.group[c] == 4 and self.group[b] != 4):
                w = i
        return w


def completions(pool_groups, sizes, voids):
    """Number of ways to deal the unseen cards (count per group) to holders of the given
    sizes, holder h getting no card of a group in voids[h]."""
    groups = list(pool_groups)
    holders = len(sizes)

    @lru_cache(maxsize=None)
    def go(g, left):
        if g == len(groups):
            return 1 if all(x == 0 for x in left) else 0
        n = groups[g]
        total = 0

        def split(h, rem, left, ways):
            nonlocal total
            if h == holders - 1:
                if rem <= left[h] and (rem == 0 or g not in voids[h]):
                    nl = left[:h] + (left[h] - rem,)
                    total += ways * go(g + 1, nl)
                return
            top = 0 if g in voids[h] else min(rem, left[h])
            for k in range(top + 1):
                split(h + 1, rem - k, left[:h] + (left[h] - k,) + left[h + 1:], ways * math.comb(rem, k))

        split(0, n, left, 1)
        return total

    return go(0, tuple(sizes))


N_DEALS = math.factorial(32) // (math.factorial(10) ** 3 * 2)


def playout(rules, declarer, rng):
    """One random deal and uniformly random legal play; per depth t (cards played):
    (1/q, 1/|I|, mover is declarer)."""
    cards = list(range(32))
    rng.shuffle(cards)
    hands = [set(cards[0:10]), set(cards[10:20]), set(cards[20:30])]
    skat = set(cards[30:32])
    played = set()
    voids = [set(), set(), set()]
    leader, trick = 0, []
    inv_q = 1.0
    out = []
    for t in range(30):
        mover = (leader + len(trick)) % 3
        # the deals the mover cannot tell apart: the unseen cards to the other two hands
        # (and the skat, unless the mover is the declarer, who put it away)
        others = [s for s in range(3) if s != mover]
        unseen = set(range(32)) - played - hands[mover] - (skat if mover == declarer else set())
        per_group = [0] * 5
        for c in unseen:
            per_group[rules.group[c]] += 1
        sizes = [len(hands[s]) for s in others]
        vs = [frozenset(voids[s]) for s in others]
        if mover != declarer:
            sizes.append(2)
            vs.append(frozenset())
        n_i = completions(tuple(per_group), tuple(sizes), tuple(vs))
        out.append((inv_q, n_i, mover == declarer))
        legal = rules.legal(sorted(hands[mover]), trick[0] if trick else None)
        inv_q *= len(legal)
        c = rng.choice(legal)
        if trick and rules.group[c] != rules.group[trick[0]]:
            voids[mover].add(rules.group[trick[0]])
        hands[mover].discard(c)
        played.add(c)
        trick.append(c)
        if len(trick) == 3:
            leader = (leader + rules.winner(trick)) % 3
            trick = []
    return out


def estimate(kind, samples, seed):
    rng = random.Random(seed)
    rules = Rules(kind)
    nodes = [[] for _ in range(30)]
    infos = [[] for _ in range(30)]
    who = [None] * 30
    tot_nodes, tot_info, tot_decl = [], [], []
    for _ in range(samples):
        o = playout(rules, 0, rng)
        sn = si = sd = 0.0
        for t, (iq, ni, decl) in enumerate(o):
            nodes[t].append(N_DEALS * iq)
            infos[t].append(N_DEALS * iq / ni)
            sn += N_DEALS * iq
            si += N_DEALS * iq / ni
            sd += N_DEALS * iq / ni if decl else 0.0
        tot_nodes.append(sn)
        tot_info.append(si)
        tot_decl.append(sd)
    return nodes, infos, tot_nodes, tot_info, tot_decl


def mean_ci(xs):
    n = len(xs)
    m = sum(xs) / n
    sd = math.sqrt(sum((x - m) ** 2 for x in xs) / max(1, n - 1))
    return m, 1.96 * sd / math.sqrt(n)


def sci(x):
    return f"{x:.2e}"


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--samples", type=int, default=2000, help="playouts per game kind")
    p.add_argument("--seed", type=int, default=1)
    a = p.parse_args()
    print(f"deals (10/10/10/2): {N_DEALS:,} = {sci(N_DEALS)}")
    print(f"hands of one seat: {math.comb(32, 10):,}; with the skat (12 cards): {math.comb(32, 12):,}")
    n, total, passed = auction_histories()
    print(f"valid bid values: {n}; complete public auction histories: {total:,} = {sci(total)}"
          f" (passed in: {passed})")
    print()
    print("| game | cards played | nodes | information sets of the player to move |")
    print("| --- | --- | --- | --- |")
    for kind, nm in ((3, "clubs"), (4, "grand"), (5, "null")):
        nodes, infos, tn, ti, td = estimate(kind, a.samples, a.seed)
        for t in (0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 29):
            mn, cn = mean_ci(nodes[t])
            mi, ci = mean_ci(infos[t])
            print(f"| {nm} | {t} | {sci(mn)} ± {sci(cn)} | {sci(mi)} ± {sci(ci)} |")
        mn, cn = mean_ci(tn)
        mi, ci = mean_ci(ti)
        md, cd = mean_ci(td)
        print(f"| {nm} | total | {sci(mn)} ± {sci(cn)} | {sci(mi)} ± {sci(ci)} (declarer {sci(md)} ± {sci(cd)}) |")


if __name__ == "__main__":
    main()
