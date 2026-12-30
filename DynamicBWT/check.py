"""Independent rotations, substring sets, exact slopes and edit replay."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from index import Index, Curve


def lcp(a, b):
    return next(i for i, (x, y) in enumerate(zip(a, b)) if x != y)


def verify(t, s, stats):
    w = s+'$'
    rotations = sorted(w[i:]+w[:i] for i in range(len(w)))
    last = ''.join(v[-1] for v in rotations)
    assert t.output == last and w == t.s.word
    assert t.distinct(len(w)) == t.distinct(len(w)+1) == 0
    assert t.runs == 1+sum(x != y for x, y in zip(last, last[1:]))
    for j, row in enumerate(t.rows):
        prev = last.rfind(row.label, 0, j)
        boundary = gap = -1
        if j and prev != j-1:
            boundary = lcp(rotations[j-1], rotations[j])
            if prev != -1:
                gap = lcp(rotations[prev], rotations[j])
        assert (row.boundary, row.gap) == (boundary, gap)
        stats['gaps'] += int(gap >= 0)
    delta = Fraction(0)
    for k in range(1, len(s)+1):
        count = len({s[i:i+k] for i in range(len(s)-k+1)})
        assert count == t.distinct(k), (s, k, count, t.distinct(k))
        delta = max(delta, Fraction(count, k))
        stats['lengths'] += 1
    assert delta == t.delta
    if s:
        assert 1 <= t.witness <= len(s)
        assert delta == Fraction(t.distinct(t.witness), t.witness)
    else:
        assert t.witness is None
    stats['states'] += 1
    stats['nonintegral'] += int(delta.denominator > 1)


def apply(t, parts, stats, depth=None):
    s = t.s.word[:-1]
    result = ''.join(x if isinstance(x, str) else s[x[0]:x[1]] for x in parts)
    old = list(t.output)
    frozen = set(t.rows)
    deleted, inserted = t.edit(parts, depth)
    for r, c in deleted:
        assert old.pop(r) == c
    for r, c in inserted:
        old.insert(r, c)
    assert ''.join(old) == t.output
    stats['reused'] += len(frozen.intersection(t.rows))
    stats['edits'] += 1
    verify(t, result, stats)


def exhaustive(stats, extra):
    for alphabet, limit in [('ab', 7 if extra else 5), ('abc', 5 if extra else 3)]:
        for n in range(limit+1):
            for chars in product(alphabet, repeat=n):
                s = ''.join(chars)
                t = Index(s, n+1)
                verify(t, s, stats)
                for k in (1, 3):
                    d, out = t._plan(k)
                    costs = []
                    for h in range(1, n+2):
                        buckets = {}
                        for r in range(n+1):
                            v = t.s.word[t.s.sa[r]:][:h]
                            buckets.setdefault(v, Counter())[t.rows[r].label] += 1
                        e = sum(sum(c.values())-max(c.values()) for c in buckets.values())
                        assert len(list(t.exceptions(h))) == e
                        costs.append(k*h+e)
                    assert k*d+len(out) <= 4*min(costs)
                    stats['thresholds'] += 1
                for i in range(n+1):
                    prefix = [(0, i)] if i else []
                    suffix = [(i, n)] if i < n else []
                    apply(t, prefix+['a']+suffix, stats, 1)
                    apply(t, prefix+([(i+1, n+1)] if i < n else []), stats, 2)
                    if i < n:
                        rest = [(i+1, n)] if i+1 < n else []
                        for c in alphabet:
                            if c != s[i]:
                                apply(t, prefix+[c]+rest, stats)
                                apply(t, prefix+[s[i]]+rest, stats, 1)
                    if 0 < i < n:
                        apply(t, suffix+prefix, stats, 3)
                        apply(t, [(n-i, n), (0, n-i)], stats)


def batches(stats, rng, extra):
    for s in ('a'*61, 'ab'*36, 'ababbab'*13, ''.join(rng.choices('abcde', k=90))):
        t = Index(s, 120)
        for j in range(100 if extra else 24):
            n = len(t.rows)-1
            ends = sorted({0, n, *(rng.randrange(n+1) for _ in range(4))})
            pieces = list(zip(ends, ends[1:]))
            if pieces and j % 8 == 1:
                pieces.pop(rng.randrange(len(pieces)))
            if j % 3 == 1 and n <= 113:
                pieces.append(''.join(rng.choices('ab', k=7)))
            rng.shuffle(pieces)
            apply(t, pieces, stats, rng.choice([None, 1, 2, 4, 8, 15]))
    t = Index('a'*40, 42)
    apply(t, [], stats)
    apply(t, ['b'*42], stats)


def slot_regressions():
    t = Index('aaabaaa')
    a, b = t.rows[2], t.rows[5]
    assert b.gap == 2
    deleted, _ = t.edit([(0, 2), 'b', (3, 7)], depth=1)
    assert {3, 4} <= {r for r, _ in deleted}
    assert a is t.rows[2] and b is t.rows[5] and b.gap == 1
    t = Index('aaaa')
    r = t.rows[2]
    assert t.s.sa[2] == 2
    t.edit([(0, 3), 'b'], depth=1)
    assert t.rows[2] is r and t.s.sa[2] == 1


def slopes(stats, rng):
    n = 21
    curve = Curve(1, n, 2*n*n)
    weights = [0]*(n+1)
    for _ in range(160):
        w = rng.randrange(1, n+1)
        sign = rng.choice((-1, 1))
        weights[w] += sign
        curve.add(w, sign)
        for z in [0, rng.randrange(-8000, 8001), curve.bridge, curve.bridge-1]:
            v, k = curve.support(z)
            actual = [curve.scale*sum(min(i, j)*weights[j] for j in range(1, n+1))-z*i
                      for i in range(1, n+1)]
            assert v == max(actual) == actual[k-1]
            stats['support'] += 1


def family(h):
    pad = '0'*(3*h)
    blocks = ''.join('0'*i+'1'+'0'*(3*(h-i))+'11' for i in range(1, h))
    return tuple('11'+pad+c+pad+'11'+blocks for c in '10')


def profile(stats, extra):
    for h in range(4, 31 if extra else 15):
        a, b = family(h)
        diff = {}
        for k in range(h+3, 3*h+1):
            def distinct(s):
                return len({s[i:i+k] for i in range(len(s)-k+1)})
            diff[k] = distinct(b)-distinct(a)
            assert diff[k] == 2-k+(3*h-k+1)//2, (h, k, diff[k])
        for k in range(h+4, 3*h):
            assert abs(diff[k-1]+diff[k+1]-2*diff[k]) == 1
            stats['slope changes'] += 1
        if h <= 8:
            t = Index(a)
            i = 3*h+2
            apply(t, [(0, i), '0', (i+1, len(a))], stats)


def main():
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    extra = parser.parse_args().extended
    stats = Counter()
    rng = Random(9337)
    slot_regressions()
    slopes(stats, rng)
    exhaustive(stats, extra)
    batches(stats, rng, extra)
    profile(stats, extra)
    print('BWT and delta', dict(stats))


if __name__ == '__main__':
    main()
