"""Independent substring sets, support enumeration and adversarial ties."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from lengths import Lengths, Leaf, Branch
from unittest.mock import patch

stats = Counter()


def inspect(t):
    if isinstance(t, Leaf):
        assert t.height == 1 and (t.mass or t.lo == 1)
        return {t.lo: t.mass}
    l, r = t.left, t.right
    assert l.hi < r.lo and abs(l.height - r.height) <= 1
    assert t.height == 1 + max(l.height, r.height)
    return {**inspect(l), **inspect(r)}


def verify(s, values, controls=False):
    ratio = [F(v, j) for j, v in enumerate(values, 1)]
    delta = max(ratio)
    want = [j for j, value in enumerate(ratio, 1) if value == delta]
    assert (s.delta, s.best.first, s.best.last, s.best.count) == (
        delta, want[0], want[-1], len(want))
    assert [s.select(i) for i in range(len(want))] == want
    for j in range(len(values)+2):
        assert s.rank(j) == sum(x <= j for x in want)
    if controls:
        stats['strictly_interior'] += len(want) - sum(j in inspect(s.tree) for j in want)
        stats['holes'] += int(want[-1] - want[0] + 1 > len(want))
    return want


def check_word(w):
    # Recover input weights by differencing exact counts, independently of LF.
    n = len(w)
    d = [len({w[i:i+j] for i in range(n-j+1)}) for j in range(n+1)] + [0]
    s = Lengths()
    for j in range(1, n+1):
        a = 2*d[j] - d[j-1] - d[j+1]
        if a:
            s.add(j, a)
    inspect(s.tree)
    want = verify(s, d[1:-1], True)
    a = len(set(w))
    assert want[-1] <= (n+1)//(a+1)
    if a == 1:
        assert want == [1]
    stats['words'] += 1
    return want


def extremal(n, a):
    length, extra = divmod(n+1, a+1)
    return (0,)*extra + tuple(i for i in range(a) for _ in range(length)) + (0,)*(length-1)


def check_weights(rng):
    for bound in [4, 17, 40]:
        s = Lengths()
        weights = Counter({1: 0})
        for i in range(400):
            j = rng.randrange(1, bound+1)
            change = -weights[j] if weights[j] and i % 3 == 0 else rng.choice([-1, 1])
            s.add(j, change)
            weights[j] += change
            if j != 1 and weights[j] == 0:
                del weights[j]
            assert inspect(s.tree) == dict(weights)
            h = [sum(min(w, j)*a for w, a in weights.items()) for j in range(1, max(weights)+1)]
            verify(s, [1-j+v for j, v in enumerate(h, 1)])
            for z in [s.z, F(rng.randrange(-15, 16), rng.randint(1, 11)),
                      s.tree.beta if max(weights) > 1 else F(0)]:
                scores = [v - z*j for j, v in enumerate(h, 1)]
                top = max(scores)
                best = [j for j, score in enumerate(scores, 1) if score == top]
                assert s.tree.hit(z) == (top, best[0], best[-1], len(best))
                assert [s.tree.select(z, k) for k in range(len(best))] == best
                assert s.tree.rank(z, j) == sum(t <= j for t in best)
                stats['support'] += 1
            stats['changes'] += 1


def rescale(factor):
    # Positive affine changes of abscissae preserve every switch.
    # Record actual probes to the two children during each update.
    probes = []
    parts = Branch.parts

    def trace(node, z):
        probes.append(z)
        return parts(node, z)

    rng = Random(50113)
    s = Lengths()
    history = []
    with patch.object(Branch, 'parts', trace):
        for _ in range(250):
            probes.clear()
            x = rng.randrange(1, 120)
            s.add(1+(x-1)*factor, rng.choice((-3, -1, 1, 4)))
            inspect(s.tree)
            history.append(tuple(probes))
    return history


if __name__ == '__main__':
    for sigma, limit in [(2, 11), (3, 7)]:
        for n in range(1, limit+1):
            for w in product(range(sigma), repeat=n):
                check_word(w)
    assert check_word('abbababbbba') == [1, 4]
    for n in range(2, 42):
        for a in range(2, n+1):
            assert check_word(extremal(n, a)) == list(range(1, (n+1)//(a+1)+1))
            stats['constructions'] += 1
    rng = Random(50112)
    for _ in range(80):
        w = tuple(rng.choices(range(rng.randint(2, 5)), k=rng.randrange(12, 72)))
        assert check_word(w) == check_word(w[::-1])
    check_weights(rng)
    s = Lengths()
    s.add(1, -1)
    s.add(10**12, 3)
    assert s.best.count == 10**12 and s.delta == 2
    assert s.select(777777777777) == 777777777778 and s.rank(10**11) == 10**11
    assert stats['holes'] and stats['strictly_interior']
    base = rescale(1)
    assert base == rescale(10**80)
    stats['merge_probes'] = sum(map(len, base))
    print(dict(stats))
