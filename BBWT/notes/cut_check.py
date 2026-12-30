"""Order-cut correction lemma in switch.md, independent finite tests."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from bijective_check import duval


def repeat(s, n):
    return (s*(n//len(s)+1))[:n]


def check(s, probes, stats):
    n = len(s)
    groups = []
    x = 0
    for f in duval(s):
        if not groups or groups[-1][0] != f:
            groups.append((f, x, []))
        groups[-1][2].append(x)
        x += len(f)
    keys = [None]*n
    for f, _, starts in groups:
        for i in starts:
            for j in range(len(f)):
                keys[i+j] = repeat(f[j:]+f[:j], 4*n)
    peak = 0
    for q in set([repeat(p, 4*n) for p in probes]+keys):
        # q has a period at most n, hence 4n includes all relevant comparisons.
        counts = Counter()
        for f, base, starts in groups:
            hits = defaultdict(list)
            for x in starts:
                for d in range(1, len(f)+1):
                    i = x+len(f)-d
                    assert s[i:] < keys[i]
                    if s[i:] < q <= keys[i]:
                        hits[d].append(x)
            assert len(hits) <= 1
            for d, a in hits.items():
                assert a == starts[-len(a):]
                counts[d] += 1
                assert counts[d] <= 2
                if counts[d] == 2:
                    stats['double'] += 1
        ds = sorted(counts)
        parts = [q[a:b] for a, b in zip(ds, ds[1:])]
        assert all(a > b for a, b in zip(parts, parts[1:]))
        peak = max(peak, sum(counts.values()))
        stats['cuts'] += 1
    return peak


def witness(h, sigma):
    w = 1
    while sigma**w <= 2*h:
        w += 1

    def symbol(x):
        return '0001'+''.join(str(x//sigma**j % sigma)+'1' for j in reversed(range(w)))

    marker = symbol(2*h)
    trail = ''
    blocks = []
    for j in range(h):
        blocks.append(symbol(2*h-1-2*j)+marker+trail)
        trail += symbol(2*h-2-2*j)
    return blocks, marker+trail


def main():
    stats = Counter()
    for alphabet, limit in [('01', 9), ('012', 6)]:
        for n in range(1, limit+1):
            probes = [''.join(z) for z in product(alphabet, repeat=min(3, n))]
            for word in product(alphabet, repeat=n):
                check(''.join(word), probes, stats)
    rng = Random(606)
    for _ in range(200):
        n = rng.randrange(1, 60)
        check(''.join(rng.choices('000111222', k=n)),
              [''.join(rng.choices('00112', k=n)) for _ in range(4)], stats)
    assert stats['double']
    for sigma in (2, 3, 5, 9):
        for h in (1, 3, 8, 24, 65):
            blocks, p = witness(h, sigma)
            s = ''.join(blocks)
            assert duval(s) == blocks
            q = repeat(p, 2*len(s))
            i = 0
            for j, f in enumerate(blocks):
                size = len(f)//(j+2)
                assert s[i+size:] < q < repeat(f[size:]+f[:size], 2*len(s))
                i += len(f)
            stats['witnesses'] += 1
    print('BBWT cuts', dict(stats))


if __name__ == '__main__':
    main()
