"""Independent finite expansion and schedule checks for deque-index.md."""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter
from functools import cache
from itertools import product
from random import Random

from deque_index import DequeIndex, bracket


def explicit(s, circular):
    # Longest Lyndon prefix, checked by all proper suffixes.
    cap = 2*len(s)+2
    rows = []
    a = 0
    while a < len(s):
        for b in range(len(s), a, -1):
            f = s[a:b]
            if circular or all(f < f[j:] for j in range(1, len(f))):
                break
        power = f*(cap//len(f)+2)
        for i in range(len(f)):
            rows.append((power[i:i+cap], f[i-1]))
        a = b
    sorted_rows = sorted(rows)
    return rows, [q for q, _ in sorted_rows], ''.join(c for _, c in sorted_rows)


def check(p, text, l, r, circular, stats, sample=None):
    v = p.fragment(l, r, circular)
    s = text[l:r]
    n = len(s)
    src, keys, last = explicit(s, circular)
    # Share already checked answers among access/rank/select during this test.
    v.key_at = cache(v.key_at)
    assert sum(y-x for _, x, y in v.fixed)+sum(y-x for _, x, y, _ in v.moving) == n
    assert len(v.parts) <= 6*n.bit_length()
    if not circular:
        stats['crossings'] += len(set(f for _, _, _, f in v.moving))
    for block, x, y, f in v.moving:
        assert block.a <= x < y <= block.b and f[0] <= x < y <= f[1]
    if sample is None:
        positions = range(n)
    else:
        positions = sorted({0, n-1, sample.randrange(n)})
    for i in positions:
        assert v.row_rank(i) == bisect_left(keys, src[i][0])
        a, b, e = v.key_at(i)
        root = ''.join(v.keys.text[j] for j in range(b, e))
        root = root[a-b:]+root[:a-b]
        assert (root*(len(keys[i])//len(root)+1))[:len(keys[i])] == keys[i]
        assert v.access(i) == last[i], (s, i, last)
        c = last[i]
        expected = sum(z < c for z in last)+last[:i].count(c)
        assert v.lf(i) == expected
        assert v.psi(expected) == i
        assert v.select(c, last[:i].count(c)) == i
        for letter in set(s) | {'!', '~'}:
            assert v.rank(letter, i) == last[:i].count(letter)
        stats['positions'] += 1
    for letter in set(s) | {'!'}:
        assert v.rank(letter, n) == last.count(letter)
    v.key_at.cache_clear()
    del v.key_at
    stats['views'] += 1
    return v


def schedule(p, s):
    assert len(p) == len(s)
    assert ''.join(p.keys.text[i] for i in range(p.l, p.r)) == s
    assert len(p.keys.ids) == sum(len(s)-(1 << k)+1 for k in range(len(s).bit_length()))
    assert sum(m for _, m in p.keys.intern.values()) == len(p.keys.ids)
    delayed = Counter()
    for a, m in p.pending:
        assert min(a-p.l, p.r-a-m) < m
        delayed[m] += 1
    assert max(delayed.values(), default=0) <= 2
    for (a, m), b in p.blocks.items():
        assert p.l <= a < a+m <= p.r
        assert ((a, m) in p.pending) == (b.job is not None)


def invalid(f, err=IndexError):
    try:
        f()
    except err:
        return
    raise AssertionError('missing exception')


def exhaustive(stats, extra):
    for alphabet, limit in [('01', 8 if extra else 6), ('012', 5 if extra else 4)]:
        for n in range(1, limit+1):
            for z in product(alphabet, repeat=n):
                s = ''.join(z)
                for orientation in (False, True):
                    p = DequeIndex()
                    if orientation:
                        for c in s[::-1]:
                            p.appendleft(c)
                    else:
                        for c in s:
                            p.append(c)
                    schedule(p, s)
                    for circle in (False, True):
                        check(p, s, 0, n, circle, stats)
                    if n <= (5 if extra else 3) and not orientation:
                        for l in range(n):
                            for r in range(l+1, n+1):
                                if r-l < n:
                                    check(p, s, l, r, False, stats)


def traces(stats, extra):
    rng = Random(82901)
    p = DequeIndex()
    invalid(p.pop)
    invalid(p.popleft)
    invalid(p.fragment)
    p.append('a')
    v = p.fragment()
    for op in [lambda: v.select('b', 0), lambda: v.access(-1),
               lambda: v.row_rank(1), lambda: v.rank('a', 2)]:
        invalid(op)
    assert p.pop() == 'a'
    invalid(lambda: v.access(0), RuntimeError)
    s = ''
    for t in range(1600 if extra else 390):
        if not s or (len(s) < 120 and rng.random() < 0.64):
            c = rng.choice('00001122')
            if rng.randrange(2):
                p.appendleft(c)
                s = c+s
            else:
                p.append(c)
                s += c
        elif rng.randrange(2):
            assert p.pop() == s[-1]
            s = s[:-1]
        else:
            assert p.popleft() == s[0]
            s = s[1:]
        schedule(p, s)
        if s and t % 5 == 0:
            l, r = sorted(rng.sample(range(len(s)+1), 2))
            check(p, s, l, r, t % 3 == 0, stats, rng)
    while s:
        assert p.popleft() == s[0]
        s = s[1:]
    schedule(p, '')
    assert not p.pending and not p.blocks and not p.keys.intern
    for base in ['0', '01', '10110100', '000000101111', '1110111011000001']:
        p = DequeIndex()
        s = ''
        for t in range(260 if extra else 75):
            c = base[t % len(base)]
            p.append(c)
            s += c
            if len(s) > (129 if extra else 35):
                assert p.popleft() == s[0]
                s = s[1:]
            if t % 17 == 0 or t in (15, 16, 31, 32, 63, 64):
                schedule(p, s)
                check(p, s, 0, len(s), False, stats, rng)
    for _ in range(500):
        lists = [sorted(rng.choices(range(8), k=rng.randrange(16))) for _ in range(rng.randrange(20))]
        t = rng.randrange(-1, 10)
        values = sorted(x for v in lists for x in v)
        i = bisect_left(values, t)
        calls = []

        def yes(x):
            calls.append(x)
            return x < t

        assert bracket(lists, lambda a, b: a-b, yes) == (
            values[i-1] if i else None, values[i] if i < len(values) else None)
        assert len(calls) <= 3*len(values).bit_length()


def histories(limit):
    """Replay from scratch to retain insertion ages and cancellation order."""
    def walk(path, text):
        count = 0
        if text:
            p = DequeIndex()
            for op in path:
                if op in ('pop', 'popleft'):
                    getattr(p, op)()
                else:
                    getattr(p, op[:-1])(op[-1])
            schedule(p, text)
            for circular in (False, True):
                v = p.fragment(circular=circular)
                out = ''.join(v.access(i) for i in range(len(text)))
                assert out == explicit(text, circular)[-1]
                count += 1
        if len(path) < limit:
            for c in '01':
                count += walk(path+['append'+c], text+c)
                count += walk(path+['appendleft'+c], c+text)
            if text:
                count += walk(path+['pop'], text[:-1])
                count += walk(path+['popleft'], text[1:])
        return count
    return walk([], '')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    extra = parser.parse_args().extended
    stats = Counter()
    exhaustive(stats, extra)
    traces(stats, extra)
    if extra:
        stats['history views'] = histories(5)
    print('deque index', dict(stats))
