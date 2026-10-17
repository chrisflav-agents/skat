"""Train the networks of the engine on positions exported by skat-eval.

Usage:
  train.py locations TRAIN TEST OUT [EPOCHS [HIDDEN]]
  train.py values TRAIN TEST OUT [EPOCHS [HIDDEN]]
  train.py auctions TRAIN TEST OUT [EPOCHS [HIDDEN]]

`locations` trains the card location model on the output of
`skat-eval export` and compares its log loss with uniform sampling and the
hand-written inference. `values` trains the hand evaluation for bidding on
the output of `skat-eval values` and calibrates it to real results with the
output of `skat-eval realvalues` (TRAIN and TEST list both, separated by a
comma), `auctions` the location of the other cards during the auction on the
output of `skat-eval auctions`. OUT receives the weights in the format of
`Network` (Skat/AI/Network.lean).
"""
import itertools
import sys
import time

import numpy as np

BID_EDGES = np.array([1, 19, 21, 25, 31, 37, 49, 61, 100])


def bits(words):
    """(n, k) uint32 -> (n, 32k) float32 bits; bit i of word j at 32j+i."""
    b = np.unpackbits(np.ascontiguousarray(words, '<u4').view(np.uint8),
                      axis=1, bitorder='little')
    return b.astype(np.float32)


def permute_cards(words, perm):
    """Move the cards of suit s of each card set to suit perm[:, s]."""
    words = words.astype(np.int64)
    out = np.zeros_like(words)
    for s in range(4):
        out |= ((words >> (8 * s)) & 0xff) << (8 * perm[:, s])
    return out


def onehot(x, n):
    out = np.zeros((len(x), n), np.float32)
    out[np.arange(len(x)), np.minimum(x, n - 1)] = 1.0
    return out


def bid_features(values):
    b = values.astype(np.int64)
    return [onehot(np.searchsorted(BID_EDGES, b, side='right'), 10),
            (b / 100.0).astype(np.float32)[:, None]]


class Locations:
    """Where is each hidden card: next seat, the seat after or the skat."""
    width = 18
    test_width = 18 + 192
    groups, classes = 32, 3

    def features(self, w):
        info = w[:, 13].astype(np.int64)
        bids = w[:, 14].astype(np.int64)
        parts = [bits(w[:, 0:13]), onehot(info & 7, 6),
                 ((info[:, None] >> np.arange(3, 7)) & 1).astype(np.float32),
                 onehot((info >> 8) & 3, 3), onehot((info >> 10) & 3, 3),
                 onehot((info >> 12) & 15, 11), onehot((info >> 16) & 3, 3)]
        for k in range(3):
            parts += bid_features((bids >> (9 * k)) & 511)
        return np.concatenate(parts, axis=1)

    def logits(self, z):
        """Network outputs are indexed place * 32 + card."""
        return z.reshape(-1, 3, 32).transpose(0, 2, 1)

    def targets(self, w):
        """Targets, allowed classes (n, 32, 3) and weights (n, 32)."""
        known = w[:, 0] | w[:, 1] | w[:, 2] | w[:, 3] | w[:, 10] | w[:, 11]
        hidden = bits((~known)[:, None])
        decl = (w[:, 13].astype(np.int64) >> 8) & 3
        allowed = np.ones((len(w), 32, 3), np.float32)
        for p in range(2):
            allowed[:, :, p] = 1.0 - bits(w[:, 8 + p][:, None])
            full = bits(w[:, 2 + p][:, None]).sum(1) >= 10
            opened = (w[:, 11] != 0) & (decl == p + 1)
            allowed[full | opened, :, p] = 0.0
        allowed[:, :, 2] = (w[:, 10] == 0)[:, None]
        t = np.stack([bits(w[:, 15 + p][:, None]) for p in range(3)], axis=2)
        return t, allowed, hidden

    def report(self, test, probs, t, weight):
        def smoothed(m):
            p = np.maximum(m, 1e-3) * allowed
            return p / np.maximum(p.sum(2, keepdims=True), 1e-30)
        _, allowed, _ = self.targets(test)
        marg = test[:, 18:].reshape(-1, 2, 3, 32).transpose(0, 1, 3, 2)
        uni = smoothed(marg[:, 0] / 65535.0)
        heu = smoothed(marg[:, 1] / 65535.0)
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
            row = [score(p[sel], t[sel], weight[sel])
                   for p in (uni, heu, probs)]
            print(f'{name:12s} ' + '  '.join(
                f'{n} {ll:.4f}/{acc:.3f}' for n, (ll, acc) in zip(names, row)))


class Values:
    """Outcome of every game kind, played hand and after picking up.

    Rows with bit 6 of the info word set (from `skat-eval realvalues`) hold
    the real result of the declared option only, whose index is in bits 24
    to 27 of the label, and its open-hand outcome in bits 28 and 29. They
    are not trained on: open-hand play underrates the declarer, and per
    option the real win rates of the games with each open-hand outcome
    calibrate the predictions. They are saved as a last layer of four
    inputs (the outcomes) and twelve outputs (the options), bias zero.
    """
    width = 4
    test_width = 4
    groups, classes = 12, 4
    perms = np.array(list(itertools.permutations(range(4))))

    def augment(self, w, rng):
        """Permute the suits: the suit games' outcomes permute along."""
        perm = self.perms[rng.integers(0, len(self.perms), len(w))]
        w = w.copy()
        w[:, 0] = permute_cards(w[:, 0], perm)
        codes = w[:, 3].astype(np.int64)
        new_codes = codes & ~np.int64(0xffff)
        for s in range(4):
            new_codes |= ((codes >> (4 * s)) & 0xf) << (4 * perm[:, s])
        w[:, 3] = new_codes
        return w

    def features(self, w):
        info = w[:, 1].astype(np.int64)
        values = w[:, 2].astype(np.int64)
        parts = [bits(w[:, 0:1]), onehot(info & 3, 3),
                 ((info[:, None] >> np.arange(2, 6)) & 1).astype(np.float32)]
        for k in range(3):
            parts += bid_features((values >> (9 * k)) & 511)
        return np.concatenate(parts, axis=1)

    def logits(self, z):
        """Outputs 8i + 4o + k: kind i, hand (o = 0) or pickup, outcome k."""
        return z.reshape(-1, 12, 4)

    def targets(self, w):
        codes = (w[:, 3:4].astype(np.int64) >> (2 * np.arange(12))) & 3
        t = np.zeros((len(w), 12, 4), np.float32)
        t[np.arange(len(w))[:, None], np.arange(12)[None, :], codes] = 1.0
        weight = np.ones((len(w), 12), np.float32)
        real = ((w[:, 1] >> 6) & 1) == 1
        option = (w[:, 3].astype(np.int64) >> 24) & 15
        weight[real] = onehot(option[real], 12)
        return t, np.ones_like(t), weight

    def report(self, test, probs, t, weight):
        kinds = ['diamonds', 'hearts', 'spades', 'clubs', 'grand', 'null']
        real = ((test[:, 1] >> 6) & 1) == 1
        over = ((test[:, 1] >> 2) & 1) == 1
        for label, rows in (('open-hand outcomes', ~real),
                            ('real results', real)):
            if not rows.any():
                continue
            w = weight * rows[:, None]
            freq = (t * w[:, :, None]).sum(0) / np.maximum(
                w.sum(0)[:, None], 1.0)
            prior = np.broadcast_to(freq, t.shape)
            print(f'{label}: log loss per option (nats) / accuracy, '
                  'outcome frequencies vs net')
            for name, sel in (('all calls', rows), ('after the auction',
                                                    rows & over)):
                a = score(prior[sel], t[sel], weight[sel])
                b = score(probs[sel], t[sel], weight[sel])
                print(f'{name:18s} prior {a[0]:.4f}/{a[1]:.3f}  '
                      f'net {b[0]:.4f}/{b[1]:.3f}')
            for g in range(12):
                name = kinds[g // 2] + (' hand' if g % 2 == 0 else ' pickup')
                n = w[:, g].sum()
                if n == 0:
                    continue
                a = score(prior[:, g:g + 1], t[:, g:g + 1], w[:, g:g + 1])
                b = score(probs[:, g:g + 1], t[:, g:g + 1], w[:, g:g + 1])
                won = (t[:, g, 2:].sum(1) * w[:, g]).sum() / n
                pred = (probs[:, g, 2:].sum(1) * w[:, g]).sum() / n
                print(f'{name:18s} {n:7.0f} won {won:.3f} predicted '
                      f'{pred:.3f}  prior {a[0]:.4f}  '
                      f'net {b[0]:.4f}/{b[1]:.3f}')


class Auctions(Values):
    """Where are the other cards, given the own hand and the auction."""
    width = 6
    test_width = 6
    groups, classes = 32, 3

    def logits(self, z):
        """Network outputs are indexed place * 32 + card."""
        return z.reshape(-1, 3, 32).transpose(0, 2, 1)

    def targets(self, w):
        hidden = 1.0 - bits(w[:, 0:1])
        t = np.stack([bits(w[:, 3 + p][:, None]) for p in range(3)], axis=2)
        return t, np.ones_like(t), hidden

    def report(self, test, probs, t, weight):
        uni = np.array([10, 10, 2], np.float32) / 22.0
        uni = np.broadcast_to(uni, t.shape)
        info = test[:, 1].astype(np.int64)
        over = ((info >> 2) & 1) == 1
        print('log loss per hidden card (nats) / accuracy, uniform vs net')
        groups = [('all calls', np.ones(len(t), bool)),
                  ('after the auction', over)]
        for seat in range(3):
            groups.append((f'seat {seat}', (info & 3) == seat))
        for name, sel in groups:
            a = score(uni[sel], t[sel], weight[sel])
            b = score(probs[sel], t[sel], weight[sel])
            print(f'{name:18s} uniform {a[0]:.4f}/{a[1]:.3f}  '
                  f'net {b[0]:.4f}/{b[1]:.3f}')


def softmax(z, allowed):
    z = np.where(allowed > 0, z, -1e9)
    e = np.exp(z - z.max(2, keepdims=True)) * allowed
    return e / np.maximum(e.sum(2, keepdims=True), 1e-30)


def score(p, t, weight):
    ll = -(t * np.log(np.maximum(p, 1e-12))).sum(2)
    acc = (p.argmax(2) == t.argmax(2)) * weight
    n = max(weight.sum(), 1.0)
    return (ll * weight).sum() / n, acc.sum() / n


class Model:
    def __init__(self, n_in, n_hid, n_out, rng):
        def init(n, m, gain):
            return rng.normal(0, np.sqrt(gain / n), (n, m)).astype(np.float32)
        self.p = {'W1': init(n_in, n_hid, 2), 'W2': init(n_hid, n_hid, 2),
                  'W3': init(n_hid, n_out, 1)}
        for k, n in (('b1', n_hid), ('b2', n_hid), ('b3', n_out)):
            self.p[k] = np.zeros(n, np.float32)
        self.m = {k: np.zeros_like(v) for k, v in self.p.items()}
        self.v = {k: np.zeros_like(v) for k, v in self.p.items()}
        self.t = 0

    def forward(self, x):
        h1 = np.maximum(x @ self.p['W1'] + self.p['b1'], 0)
        h2 = np.maximum(h1 @ self.p['W2'] + self.p['b2'], 0)
        return h2 @ self.p['W3'] + self.p['b3'], (x, h1, h2)

    def backward(self, cache, dz, lr):
        x, h1, h2 = cache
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

    def save(self, path):
        with open(path, 'wb') as f:
            for k in ('1', '2', '3'):
                for a in (self.p['W' + k], self.p['b' + k][None, :]):
                    f.write(np.array(a.shape, '<u4').tobytes())
                    f.write(a.astype('<f8').tobytes())


def won(probs):
    """Probability of winning, from the outcome probabilities."""
    return np.clip(probs[..., 2:].sum(-1), 1e-6, 1 - 1e-6)


def calibration(rows):
    """Per option (columns) and open-hand outcome (rows), the real win rate
    of declared games, from bits 28 and 29 of the label of rows of
    `skat-eval realvalues`; pooled over options where data is scarce."""
    codes = rows[:, 3].astype(np.int64)
    option = (codes >> 24) & 15
    real = ((codes >> (2 * option)) & 3) >= 2
    solved = (codes >> 28) & 3
    rates = np.tile((np.arange(4) >= 2).astype(np.float64)[:, None], 12)
    for k in range(4):
        pooled = real[solved == k].mean() if (solved == k).any() else None
        for g in range(12):
            sel = (option == g) & (solved == k)
            n = sel.sum()
            if pooled is not None:
                # shrink towards the pooled rate
                rates[k, g] = (real[sel].sum() + 20 * pooled) / (n + 20)
    return rates


def calibrate(probs, rates):
    """Rescale won and lost outcomes to the calibrated win probability."""
    p = won(probs)
    q = np.clip((probs * rates.T[None]).sum(-1), 1e-6, 1 - 1e-6)
    scale = np.concatenate([np.repeat(((1 - q) / (1 - p))[..., None], 2, -1),
                            np.repeat((q / p)[..., None], 2, -1)], -1)
    return probs * scale


def predict(task, model, w):
    out = []
    for i in range(0, len(w), 8192):
        rows = w[i:i + 8192]
        z, _ = model.forward(task.features(rows))
        out.append(softmax(task.logits(z), task.targets(rows)[1]))
    return np.concatenate(out)


def main():
    mode, train_path, test_path, out = sys.argv[1:5]
    epochs = float(sys.argv[5]) if len(sys.argv) > 5 else 1.0
    hidden = int(sys.argv[6]) if len(sys.argv) > 6 else 512
    tasks = {'locations': Locations, 'values': Values, 'auctions': Auctions}
    task = tasks[mode]()
    # files may still be growing: use their complete rows; TRAIN and TEST
    # may be lists of files separated by commas
    trains = []
    for path in train_path.split(','):
        rows = np.memmap(path, dtype='<u4', mode='r')
        trains.append(rows[:len(rows) // task.width * task.width].reshape(
            -1, task.width))
    tests = []
    for path in test_path.split(','):
        rows = np.fromfile(path, dtype='<u4')
        tests.append(rows[:len(rows) // task.test_width
                          * task.test_width].reshape(-1, task.test_width))
    test = np.concatenate(tests)
    real = [rows for rows in trains if mode == 'values' and len(rows)
            and (rows[0, 1] >> 6) & 1]
    trains = [rows for rows in trains if not any(rows is r for r in real)]
    train = trains[0] if len(trains) == 1 else np.concatenate(trains)
    print(f'{len(train)} training, {len(test)} test rows', flush=True)
    rng = np.random.default_rng(0)
    t_test, _, w_test = task.targets(test)
    fit = np.ones(len(test), bool)
    if mode == 'values':
        fit = ((test[:, 1] >> 6) & 1) == 0
    n_out = task.groups * task.classes
    model = Model(task.features(test[:1]).shape[1], hidden, n_out, rng)
    batch = 1024
    steps = int(epochs * len(train) / batch)
    start = time.time()
    for s in range(steps):
        rows = np.asarray(train[np.sort(rng.integers(0, len(train), batch))])
        if mode == 'values':
            rows = task.augment(rows, rng)
        z, cache = model.forward(task.features(rows))
        t, allowed, weight = task.targets(rows)
        logits = task.logits(z)
        p = softmax(logits, allowed)
        n = max(weight.sum(), 1.0)
        dl = (p - t) * weight[:, :, None] / n
        # undo the reshape of `logits`
        dz = np.zeros_like(logits)
        dz[...] = dl
        if task.groups == 32:
            dz = dz.transpose(0, 2, 1)
        lr = 1e-3 * min(1.0, 2.0 * (1 - s / steps))
        model.backward(cache, dz.reshape(batch, -1), lr)
        if s % 1000 == 0 or s == steps - 1:
            ll, acc = score(predict(task, model, test[fit]), t_test[fit],
                            w_test[fit])
            loss = score(p, t, weight)[0]
            print(f'[{time.time() - start:.0f}s] step {s}/{steps} '
                  f'train {loss:.4f} test {ll:.4f} acc {acc:.3f}', flush=True)
    model.save(out)
    probs = predict(task, model, test)
    if real:
        rates = calibration(np.concatenate(real))
        print('real win rate per open-hand outcome (lost schneider, lost, '
              'won, won schneider) of each option:')
        for g in range(12):
            print(f'option {g:2d} '
                  + ' '.join(f'{r:.2f}' for r in rates[:, g]))
        with open(out, 'ab') as f:
            for a in (rates, np.zeros((1, 12))):
                f.write(np.array(a.shape, '<u4').tobytes())
                f.write(a.astype('<f8').tobytes())
        calibrated = calibrate(probs, rates)
        probs = np.where(fit[:, None, None], probs, calibrated)
    task.report(test, probs, t_test, w_test)


main()