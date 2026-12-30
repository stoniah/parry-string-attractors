"""Independent exact factor counts from the positions of 1 in binary documents."""
from collections import Counter, defaultdict
from itertools import product
from random import Random
import sys

from spread import Layout, Word, fit


def curvature(docs, limit):
    """Return curvature keyed by depth j-1 (including zero), up to limit.

    A nonzero binary factor is determined by the distances between its first
    and last ones (all successive gaps), and the flanking zero counts. For
    each gap tuple take the union of possible pairs of zero counts. No marker
    parsing, predicted offsets or sensitivity results enter this computation.
    """
    hist = Counter()
    longest_zero = 0
    data = []
    for doc in docs:
        p = (-1,)+doc.ones+(doc.length,)
        gaps = tuple(b-a for a, b in zip(p, p[1:]))
        assert min(gaps) >= 1
        longest_zero = max(longest_zero, max(gaps)-1)
        data.append((p, gaps))
    if longest_zero:
        # x + ... + x^z times (1-x)^2, coefficient at x^(depth+2).
        hist[-1] += 1
        hist[0] -= 1
        hist[longest_zero-1] -= 1
        hist[longest_zero] += 1
    count = 1
    while True:
        groups = defaultdict(list)
        for p, gaps in data:
            for j in range(1, len(p)-count):
                if p[j+count-1]-p[j]+1 <= limit+2:
                    groups[gaps[j:j+count-1]].append((gaps[j-1]-1, gaps[j+count-1]-1))
        if not groups:
            break
        for key, pairs in groups.items():
            base = sum(key)+1
            prev = -1
            for y, x in sorted(((b, a) for a, b in pairs), reverse=True):
                if x <= prev:
                    continue
                # x-coordinates prev+1,...,x, y-coordinates 0,...,y.
                start = base+prev-1
                end = base+x-1
                hist[start] += 1
                hist[end] -= 1
                hist[start+y+1] -= 1
                hist[end+y+1] += 1
                prev = x
        count += 1
    return Counter({j: v for j, v in hist.items() if 0 <= j <= limit and v})


def literal(words):
    n = max(map(len, words))
    d = [0]+[len({w[i:i+j] for w in words for i in range(len(w)-j+1)})
             for j in range(1, n+3)]
    return Counter({i: d[i]-2*d[i+1]+d[i+2] for i in range(n+1)})


def sparse(w):
    return Word(len(w), tuple(i for i, x in enumerate(w) if x == '1'))


def verify_oracle():
    rng = Random(3137)
    count = 0
    for n in range(10):
        for t in product('01', repeat=n):
            w = ''.join(t)
            cut = rng.randrange(n+1)
            for docs in [[w], [w[:cut], w[cut:], w[::-1]]]:
                expected = literal(docs)
                assert curvature(list(map(sparse, docs)), n) == expected
                count += 1
    print('oracle checks', count, flush=True)


def check(layout, mode, pad=0, exact=None):
    before, after = layout.words(mode)
    n = sum(w.length for w in before)+pad if exact is None else exact
    if pad or exact is not None:
        before, after = layout.words(mode, n)
    if mode == 'join':
        assert len(before) == layout.edits+1
        pos = 0
        ones = []
        for doc in before:
            ones.extend(i+pos for i in doc.ones)
            pos += doc.length
        assert Word(pos, tuple(ones)) == after[0]
    elif mode == 'substitute':
        assert before[0].length == after[0].length
        assert len(set(before[0].ones) ^ set(after[0].ones)) == layout.edits
    else:
        def gaps(w):
            return [j-i for i, j in zip((-1,)+w.ones, w.ones+(w.length,)) if j-i > 1]
        assert gaps(before[0]) == gaps(after[0])
        assert before[0].length-after[0].length == layout.edits*(mode == 'delete')
        def runs(w):
            sizes = []
            for i, j in zip((-2,)+w.ones, w.ones):
                if j-i > 1:
                    sizes.append(0)
                sizes[-1] += 1
            return sizes
        u, v = runs(before[0]), runs(after[0])
        assert len(u) == len(v)
        diff = [(a, b) for a, b in zip(u, v) if a != b]
        expected = [(4, 3), (6, 7)] if mode == 'move' else [(4, 3)]
        assert diff == expected*layout.edits
    targets = layout.targets()
    old = curvature(before, max(targets))
    new = curvature(after, max(targets))
    loss = [old[t]-new[t] for t in targets]
    Q = len(loss)
    ok = sum(v*64*Q >= layout.mass for v in loss)
    assert 128*ok >= Q, (layout, mode, loss)
    if layout.h >= 32:
        assert sum(loss)*32 >= layout.mass
    print(layout, mode, 'n', n, 'Q, hits, net', Q, ok, sum(loss), flush=True)
    return loss


if __name__ == '__main__':
    verify_oracle()
    for mode in ('substitute', 'delete', 'move', 'join'):
        check(Layout(4, 2, 1, 1024, 8), mode, 1207)
    check(Layout(8, 2, 2, 4097, 64), 'substitute')
    if '--extended' in sys.argv:
        for mode in ('substitute', 'delete', 'move', 'join'):
            check(Layout(32, 1, 1, 32769, 32), mode, 40000)
        for q in (1, 17, 64):
            check(Layout(32, 2, 1, 65536, q), 'substitute')
        check(Layout(4, 3, 2, 8192, 96), 'move')
        check(Layout(32, 2, 1, 131072, 128), 'substitute')
        for mode in ('substitute', 'delete', 'move', 'join'):
            layout = Layout(32, 1, 2, 65536, 64)
            assert layout.boxes == (1, 2, 32)
            drops = check(layout, mode, exact=2**26)
            assert drops.count(0) == 4 and drops.count(1) == 60
            two = check(Layout(32, 2, 1, 131072, 128), mode, exact=2**31)
            assert sum(two) == 930 and sum(v > 0 for v in two) == 118
        # Stress the need for cancellation accounting below the proved h range.
        mixed = check(Layout(8, 3, 1, 196608, 192), 'substitute')
        assert sum(x < 0 for x in mixed) == 8
        count = 0
        for e in range(32, 181, 4):
            n = 2**e+89
            for j in range(21, e-9, 3):
                m = 2**j+3
                if m < 32768*(n.bit_length()+1):
                    continue
                for r in range(0, e+1, 5):
                    h, d, f = fit(n, 2**r, m)
                    k = f*h**(d-1)
                    assert 16*k*h*m <= n and k <= 2**r and 1024*h*d <= m
                    count += 1
        print('parameter checks', count)
