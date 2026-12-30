"""Differential checks for the block tradeoff, using expanded periodic keys."""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter
from itertools import product
from random import Random

from deque_check import explicit
from tradeoff import Block, intervals
from switch import encode


def check(s, tau, size, stats):
    n = len(s)
    src, keys, last = explicit(s, False)
    order = sorted(range(n), key=lambda i: src[i][0])
    d = 3*tau-1
    pieces = []
    globals_ = set(intervals(s))
    covered = set()
    for l in range(0, n, size):
        b = min(n, l+size)
        v = Block(s[l:b], tau, 2*n+2)
        kept = [i for i, (a, e) in enumerate(v.owner) if (a+l, e+l) in globals_]
        if kept:
            lo, hi = kept[0], kept[-1]+1
            assert kept == list(range(lo, hi))
            long = [i for i in kept if v.owner[i][1]-i >= d]
            covered.update(i+l for i in long)
            pieces.append((l, b, v, lo, hi, long))
    suffixes = sorted(s[i:] for i in range(n))
    for t, x in enumerate(suffixes):
        # Directly enumerate the short residuals and the exceptional factors.
        group = [i for i in range(n) if i not in covered and s[i:] <= x < src[i][0]]
        errors = 0
        for l, b, v, lo, hi, long in pieces:
            found = []
            for name, result in v.lists(x, lo, hi):
                stats[name] += len(result)
                if len(result) > 1:
                    stats['multiple'] += 1
                assert result == sorted(result, key=lambda i: (src[i+l][0], i))
                found.extend(result)
            want = [i for i in long if s[l+i:b] <= x < src[l+i][0]]
            assert sorted(found) == want, (s, tau, x, l, b, found, want)
            group.extend(i+l for i in found)
            err = v.errors(x, lo, hi, s[b:])
            assert err == sum(s[i+l:] > x for i in want)
            errors += err
        stats['extra'] += errors
        count = t+1-len(group)+errors
        assert count == bisect_left(keys, x)
        group.sort(key=lambda i: (src[i][0], i))
        end = bisect_left(keys, suffixes[t+1]) if t+1 < n else n
        assert group[:end-count] == order[count:end]
        for j in range(count, end):
            assert src[group[j-count]][1] == last[j]
            assert count+sum(src[i][0] < keys[j] for i in group) == bisect_left(keys, keys[j])
        stats['slots'] += end-count
        stats['cuts'] += 1
    stats['instances'] += 1


def nested(stats):
    # Exercise long arithmetic progressions with varying phases, first
    # factor boundaries and residual cutoffs, including nonprimitive seeds.
    for p in range(1, 7):
        for letters in product('ab', repeat=p):
            period = ''.join(letters)
            for head in ('', '0', 'b', 'bab', 'a', 'ab'):
                s = head+period*16
                v = Block(s, 1, 2*len(s)+2)
                for j in range(p):
                    start = len(head)+j
                    step = next(k for k in range(1, p+1)
                                if s[start+k:] == s[start:-k])
                    ap = range(start, start+7*step, step)
                    for d in (1, 2, 3, 5, 6, 8, 11, 17):
                        v.d = d  # marked() uses only the owner array and cutoff
                        assert v.marked(ap) == sum(v.owner[i][1]-i >= d for i in ap)
                        stats['nested'] += 1


def stress():
    rng = Random(97219)
    stats = Counter()
    for _ in range(2500):
        p = rng.randrange(1, 11)
        u = ''.join(rng.choices('abcc', k=p))
        a = rng.randrange(p)
        hi = ''.join(rng.choices('ab', k=rng.randrange(0, 5)))
        tail = ''.join(rng.choices('aabc', k=rng.randrange(0, 6)))
        f = hi+(u*12)[a:]+tail
        v = Block(f, 3*p, 4*len(f)+3)
        for _ in range(60):
            start = rng.randrange(p)
            length = rng.randrange(v.d, 13*p+1)
            x = (u*15)[start:start+length]+''.join(rng.choices('0abcz', k=rng.randrange(0, 6)))
            found = []
            for name, ids in v.lists(x, 0, len(f)):
                assert ids == sorted(ids, key=lambda i: (v.keys[i], i))
                found.extend(ids)
                stats[name] += len(ids)
            want = [i for i in range(len(f)) if v.owner[i][1]-i >= v.d and f[i:] <= x < v.keys[i]]
            assert want == sorted(found), (f, x, found, want)
            stats['probes'] += 1
    print('periodic stress', dict(stats))


def main():
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    if parser.parse_args().extended:
        stress()
    stats = Counter()
    nested(stats)
    # The first mismatch can point above the periodic continuation even
    # when the seam key follows it for longer than the probe does.
    for p in range(2, 7):
        root = 'a'*(p-1)+'b'
        f = 'a'*p+root*10
        for i in range(p):
            for tail in ('0', 'z'):
                x = (root*10+root[:i])+tail
                check(x+f, 3*p, len(x), stats)
                check(f+x, 3*p, len(f), stats)
                check(x+f, 3*p, len(x+f), stats)
    switch = encode([[1, 1], [1, 0]])
    for bits in product(range(2), repeat=2):
        check(switch.state(bits), 3, 161, stats)
    for alphabet, limit in [('ab', 8), ('abc', 5)]:
        for n in range(1, limit+1):
            for letters in product(alphabet, repeat=n):
                s = ''.join(letters)
                for size in {n, 3, 5}:
                    check(s, 1, size, stats)
    rng = Random(9348)
    for p in range(1, 7):
        tau = 3*p
        # Both a periodic exit inside a factor and the seam of a factor.
        for root in ('b'*(p-1)+'c', 'a'*(p-1)+'c'):
            for j in range(p):
                w = (root[j:]+root[:j])*11
                f = '0'+w
                for s in (f*3, f+'b'+f+'a', '1'+w+'d0'+w, '1'+w+'0'+w+'a'):
                    check(s, tau, len(s), stats)
                    check(s, tau, len(f), stats)
    for s in ('ab'*55, 'abc'*26, 'ba'*52, 'a'*67, 'abbb'*22, 'aabaac'*20):
        for size in (31, 54):
            for tau in (1, 2, 3):
                check(s, tau, size, stats)
    for _ in range(90):
        s = ''.join(rng.choices('ab', k=rng.randrange(35, 101)))
        size = rng.randrange(7, 45)
        for _ in range(3):
            i = rng.randrange(len(s))
            s = s[:i]+rng.choice('abc')+s[i+1:]
            check(s, rng.choice((1, 2, 3)), size, stats)
    assert stats['cuts'] == stats['slots']
    assert min(stats[k] for k in ('anchor', 'seam', 'internal', 'extra', 'multiple')) > 0
    print('BBWT tradeoff', dict(stats))


if __name__ == '__main__':
    main()
