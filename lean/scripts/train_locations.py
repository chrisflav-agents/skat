"""Train a card location model on exported positions.

Usage: train_locations.py TRAIN TEST [EPOCHS [HIDDEN [OUT]]]

TRAIN and TEST are written by `skat-eval export`. Prints the log loss of the
true card locations for uniform sampling, the hand-written inference and the
network, and writes the network weights in the format of `LocationModel`.
"""
import sys
import time

import numpy as np

TRAIN, TEST = sys.argv[1], sys.argv[2]
EPOCHS = float(sys.argv[3]) if len(sys.argv) > 3 else 1.0
HIDDEN = int(sys.argv[4]) if len(sys.argv) > 4 else 512
OUT = sys.argv[5] if len(sys.argv) > 5 else None
NW = 15
BID_EDGES = np.array([1, 19, 21, 25, 31, 37, 49, 61, 100])


def bits(words):
    """(n, k) uint32 -> (n, 32k) float32 bits; bit i of word j at 32j+i."""
    b = np.unpackbits(words.astype('<u4').view(np.uint8), axis=1,
                      bitorder='little')
    return b.astype(np.float32)


def onehot(x, n):
    out = np.zeros((len(x), n), np.float32)
    out[np.arange(len(x)), np.minimum(x, n - 1)] = 1.0
    return out


def features(w):
    info = w[:, 13].astype(np.int64)
    bids = w[:, 14].astype(np.int64)
    parts = [bits(w[:, 0:13]),
             onehot(info & 7, 6),
             ((info[:, None] >> np.arange(3, 7)) & 1).astype(np.float32),
             onehot((info >> 8) & 3, 3), onehot((info >> 10) & 3, 3),
             onehot((info >> 12) & 15, 11), onehot((info >> 16) & 3, 3)]
    for k in range(3):
        b = (bids >> (9 * k)) & 511
        parts.append(onehot(np.searchsorted(BID_EDGES, b, side='right'), 10))
        parts.append((b / 100.0).astype(np.float32)[:, None])
    return np.concatenate(parts, axis=1)


def masks(w):
    """Hidden cards (n, 32) and allowed places (n, 3, 32)."""
    known = w[:, 0] | w[:, 1] | w[:, 2] | w[:, 3] | w[:, 10] | w[:, 11]
    hidden = bits((~known)[:, None])
    info = w[:, 13].astype(np.int64)
    decl = (info >> 8) & 3
    allowed = np.ones((len(w), 3, 32), np.float32)
    for p in range(2):
        allowed[:, p] = 1.0 - bits(w[:, 7 + p + 1][:, None])
        # cards still in that hand: 10 minus cards it played
        played = bits(w[:, 1 + p + 1][:, None]).sum(1)
        allowed[played >= 10, p] = 0.0
        opened = (w[:, 11] != 0) & (decl == p + 1)
        allowed[opened, p] = 0.0
    allowed[:, 2] = (w[:, 10] == 0)[:, None]
    return hidden, allowed


def targets(w):
    t = np.stack([bits(w[:, NW + p][:, None]) for p in range(3)], axis=1)
    return t


class Model:
    def __init__(self, n_in, n_hid, rng):
        def init(n, m, gain):
            return rng.normal(0, np.sqrt(gain / n), (n, m)).astype(np.float32)
        self.p = {'W1': init(n_in, n_hid, 2), 'W2': init(n_hid, n_hid, 2),
                  'W3': init(n_hid, 96, 1)}
        for k, n in (('b1', n_hid), ('b2', n_hid), ('b3', 96)):
            self.p[k] = np.zeros(n, np.float32)
        self.m = {k: np.zeros_like(v) for k, v in self.p.items()}
        self.v = {k: np.zeros_like(v) for k, v in self.p.items()}
        self.t = 0

    def forward(self, x):
        h1 = np.maximum(x @ self.p['W1'] + self.p['b1'], 0)
        h2 = np.maximum(h1 @ self.p['W2'] + self.p['b2'], 0)
        z = (h2 @ self.p['W3'] + self.p['b3']).reshape(-1, 3, 32)
        return z, (x, h1, h2)

    def probs(self, z, allowed):
        z = np.where(allowed > 0, z, -1e9)
        z = z - z.max(1, keepdims=True)
        e = np.exp(z) * allowed
        return e / np.maximum(e.sum(1, keepdims=True), 1e-30)

    def step(self, x, hidden, allowed, t, lr):
        z, (x, h1, h2) = self.forward(x)
        p = self.probs(z, allowed)
        n = max(hidden.sum(), 1.0)
        loss = -(t * np.log(np.maximum(p, 1e-12))).sum(1)
        loss = (loss * hidden).sum() / n
        dz = ((p - t) * hidden[:, None, :] / n).reshape(-1, 96)
        g = {'W3': h2.T @ dz, 'b3': dz.sum(0)}
        dh2 = (dz @ self.p['W3'].T) * (h2 > 0)
        g['W2'] = h1.T @ dh2
        g['b2'] = dh2.sum(0)
        dh1 = (dh2 @ self.p['W2'].T) * (h1 > 0)
        g['W1'] = x.T @ dh1
        g['b1'] = dh1.sum(0)
        self.t += 1
        for k in self.p:
            self.m[k] = 0.9 * self.m[k] + 0.1 * g[k]
            self.v[k] = 0.999 * self.v[k] + 0.001 * g[k] ** 2
            mh = self.m[k] / (1 - 0.9 ** self.t)
            vh = self.v[k] / (1 - 0.999 ** self.t)
            self.p[k] -= lr * mh / (np.sqrt(vh) + 1e-8)
        return loss


def logloss(p, t, hidden, sel):
    ll = -(t * np.log(np.maximum(p, 1e-12))).sum(1)
    h = hidden[sel]
    acc = ((p.argmax(1) == t.argmax(1)) * hidden)[sel]
    return (ll[sel] * h).sum() / h.sum(), acc.sum() / h.sum()


def smoothed(m, allowed):
    p = np.maximum(m, 1e-3) * allowed
    return p / np.maximum(p.sum(1, keepdims=True), 1e-30)


def main():
    train = np.fromfile(TRAIN, dtype='<u4').reshape(-1, NW + 3)
    test = np.fromfile(TEST, dtype='<u4').reshape(-1, NW + 3 + 192)
    print(f'{len(train)} training, {len(test)} test positions', flush=True)
    rng = np.random.default_rng(0)
    xt = features(test[:, :NW])
    ht, at = masks(test)
    tt = targets(test)
    marg = test[:, NW + 3:].reshape(-1, 2, 3, 32) / 65535.0
    uni = smoothed(marg[:, 0], at)
    heu = smoothed(marg[:, 1], at)
    model = Model(xt.shape[1], HIDDEN, rng)
    batch = 1024
    steps = int(EPOCHS * len(train) / batch)
    start = time.time()
    for s in range(steps):
        idx = rng.integers(0, len(train), batch)
        w = train[idx]
        h, a = masks(w)
        lr = 1e-3 * min(1.0, 2.0 * (1 - s / steps))
        loss = model.step(features(w[:, :NW]), h, a, targets(w), lr)
        if s % 1000 == 0:
            z, _ = model.forward(xt)
            ll, acc = logloss(model.probs(z, at), tt, ht, slice(None))
            print(f'[{time.time() - start:.0f}s] step {s}/{steps} '
                  f'train {loss:.4f} test {ll:.4f} acc {acc:.3f}', flush=True)
    z, _ = model.forward(xt)
    net = model.probs(z, at)
    info = test[:, 13].astype(np.int64)
    decl = (info >> 8) & 3
    trick = (info >> 12) & 15
    groups = [('all', np.ones(len(test), bool)), ('declarer', decl == 0),
              ('defenders', decl != 0), ('trick 1', trick == 0),
              ('tricks 2-4', (trick >= 1) & (trick <= 3)),
              ('tricks 5-7', (trick >= 4) & (trick <= 6)),
              ('tricks 8-10', trick >= 7)]
    print('log loss per hidden card (nats) / accuracy of the best guess')
    names = ('uniform', 'heuristic', 'net')
    for name, sel in groups:
        row = [logloss(p, tt, ht, sel) for p in (uni, heu, net)]
        print(f'{name:12s} ' + '  '.join(
            f'{n} {ll:.4f}/{acc:.3f}' for n, (ll, acc) in zip(names, row)))
    if OUT:
        with open(OUT, 'wb') as f:
            for k in ('1', '2', '3'):
                for a in (model.p['W' + k], model.p['b' + k][None, :]):
                    f.write(np.array(a.shape, '<u4').tobytes())
                    f.write(a.astype('<f8').tobytes())


main()