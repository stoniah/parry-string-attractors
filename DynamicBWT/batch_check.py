"""Independent rotations, explicit substring sets and parameter checks."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import log2, sqrt
from random import Random

from batch_script import script
from batch_witness import dimensions, fit, fixed_fit, instance, loss
from corners import curvature, word_profile


def rotations(text):
    w = text+'$'
    rows = sorted(w[i:]+w[:i] for i in range(len(w)))

    def lcp(u, v):
        return next(i for i, (x, y) in enumerate(zip(u, v)) if x != y)

    out = []
    for i, w in enumerate(rows):
        v = next((p for p in reversed(rows[:i]) if p[-1] == w[-1]), None)
        first = i and w[-1] != rows[i-1][-1]
        out.append((w[-1], lcp(w, rows[i-1]) if first else -1,
                    lcp(w, v) if first and v is not None else -1))
    return out


def from_tags(tags):
    counts = Counter({1: -1})
    counts[len(tags)] += 1
    for _, b, g in tags:
        if b >= 0:
            counts[b+1] -= 1
        if g >= 0:
            counts[g+1] += 1
    return {i: x for i, x in counts.items() if x}


def check(x, parts, stats, scales):
    y = ''.join(v if isinstance(v, str) else x[v[0]:v[1]] for v in parts)
    a, b = rotations(x), rotations(y)
    sa, sb = from_tags(a), from_tags(b)
    if max(len(x), len(y)) <= 25:
        assert sa == curvature(word_profile([x]))
        assert sb == curvature(word_profile([y]))
    absolute = sum(abs(sa.get(i, 0)-sb.get(i, 0)) for i in sa.keys() | sb.keys())
    for scale in scales:
        before = stats['deep_only']
        erase, put = script(x, parts, scale, stats)
        seq = list(a)
        for i in erase:
            seq.pop(i)
        for i, t in put:
            seq.insert(i, t)
        assert seq == b, (x, y, parts, scale, seq, b)
        assert absolute <= 2*(len(erase)+len(put))+2
        if not before and stats['deep_only']:
            print('first deep repair', x, parts, scale)


def edits(extra):
    stats = Counter()
    for alphabet, limit in [('ab', 8 if extra else 5), ('abc', 5 if extra else 3)]:
        for n in range(limit+1):
            for chars in product(alphabet, repeat=n):
                x = ''.join(chars)
                for i in range(n+1):
                    prefix = [(0, i)] if i else []
                    suffix = [(i, n)] if i < n else []
                    rest = [(i+1, n)] if i+1 < n else []
                    scans = [None, (1, 2), (1, 4), (2, 4)]
                    check(x, prefix+['a']+suffix, stats, scans)
                    if i < n:
                        check(x, prefix+rest, stats, scans)
                        check(x, prefix+['b' if x[i] == 'a' else 'a']+rest, stats, scans)
                    if 0 < i < n:
                        check(x, suffix+prefix, stats, scans)
    rng = Random(8802)
    for _ in range(1600 if extra else 200):
        n = rng.randrange(9, 70)
        x = ''.join(rng.choices(rng.choice(('ab', 'abac', 'aaab')), k=n))
        ends = [0]+sorted(rng.sample(range(1, n), rng.randrange(1, 6)))+[n]
        parts = [(i, j) for i, j in zip(ends, ends[1:]) if rng.randrange(9)]
        rng.shuffle(parts)
        parts.insert(rng.randrange(len(parts)+1), rng.choice(['', 'abc', 'a', 'bb']))
        check(x, parts, stats, [(1, 3), (2, 5), (3, 10), (4, 6)])
    print('batch scripts', dict(stats))
    assert all(stats[k] for k in ('drop_anchors', 'trim_gaps', 'deep_only', 'trimmed'))


def coefficient(words, j):
    def size(k):
        return len({w[i:i+k] for w in words for i in range(len(w)-k+1)})
    return size(j-1)-2*size(j)+size(j+1)


def examples(extra):
    cases = [(4, 1, 1), (4, 2, 1), (8, 1, 3), (4, 3, 1)]
    if extra:
        cases += [(8, 2, 2), (16, 1, 1), (4, 4, 1)]
    count = 0
    for h, d, f in cases:
        k, records, base = dimensions(h, d, f)
        expected = 0
        for z in product(range(h), repeat=d-1):
            expected += sum(1 for l, r in zip((0,)+z, z+(h-1,)) for v in range(l+1, r))
        assert f*expected == loss(h, d, k)
        for pad in (0, 3*records+1):
            for mode in ('substitute', 'delete', 'move', 'join'):
                p = instance(h, d, f, mode, base+pad)
                assert coefficient(p.before, p.index) == 0
                assert coefficient(p.after, p.index) == -p.drop
                assert p.drop*16 >= k*d*h
                count += 1
    print('batch binary pairs', count, 'last size', base+pad)


def prescribed():
    for m in (188, 189, 417, 418):
        for mode in ('substitute', 'delete', 'move', 'join'):
            p = instance(4, 1 if m < 400 else 2, 1, mode, 17000, m)
            assert p.index == m+1
            assert coefficient(p.before, p.index) == 0
            assert coefficient(p.after, p.index) == -p.drop
    count = 0
    for e in range(20, 131, 5):
        n = (1 << e)+143
        for g in range(1, e-5, 3):
            m = (1 << g)+33
            if m < 256*(n.bit_length()+1) or m > n//64:
                continue
            for q in range(0, e+1, 4):
                k = 1 << q
                h, d, f = fixed_fit(n, k, m)
                used, records, base = dimensions(h, d, f)
                assert used <= k and base <= n and 64*h*d <= m
                assert 8+records*(m+16*d*h+14)+used <= n
                R = n/m
                value = min(k*m, R*log2(2*R)/log2(2+R/k))
                assert 1000000*loss(h, d, used) >= value
                count += 1
    print('prescribed pairs', 16, 'budget checks', count)


def parameters():
    count = 0
    for e in range(18, 191, 3):
        n = (1 << e)+907
        L = log2(2*n)
        for q in range(0, e+1, 2):
            k = 1 << q
            h, d, f = fit(n, k)
            used, _, base = dimensions(h, d, f)
            assert used <= k and base <= n
            target = min(n, sqrt(n*k*L/log2(2+n/(k*L))))
            assert loss(h, d, used)*1000000 >= target
            count += 1
    print('budget checks', count)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    extra = parser.parse_args().extended
    parameters()
    prescribed()
    edits(extra)
    examples(extra)
