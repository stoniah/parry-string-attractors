"""Simultaneous three-position attractors. See factors.md for the input promise.

The public function marks(w) returns one-based positions. No substitution
parameters, start indices or lookahead in the infinite word are needed.
"""
from argparse import ArgumentParser
from itertools import product


def marks(w):
    """Mark a factor of a directive 0 -> 0^p 1, 1 -> 0^q 1, p > q >= 1."""
    n = len(w)
    if n <= 3:
        return set(range(1, n+1))
    u = [0] + [i for i, c in enumerate(w, 1) if c == '1']
    m = len(u)-1
    if not m:
        return {3}
    a, b = u[1]-1, n-u[m]
    if m == 1:
        if b == 2 and a <= 1:
            return {u[1], u[1]+1, u[1]+2}
        return {u[1]} | ({a} if a else set()) | ({u[1]+min(2, b)} if b else set())
    gaps = [u[j+1]-u[j]-1 for j in range(1, m)]
    if m == 2:
        g = gaps[0]
        if b <= g:
            return {u[1], u[2], a if a > g else u[2]-1}
        if a <= g:
            return {u[2], u[2]-1, u[2]+2}
        return {u[1], a, u[2]+2}

    p, q = max(gaps), min(gaps)
    if p == q:  # Constant complete gaps
        return {u[2], u[2]-1}
    code = ''.join('0' if g == p else '1' for g in gaps)
    if '01' not in code:  # One initial short gap and a periodic tail
        if m == 3:
            return {u[1], u[2], u[3]-1}
        return {u[1], u[3], u[3]-1}

    # Gap 0 and gap m are included precisely when known to be long.
    first = int(a <= q)
    parent = '0'*(1-first) + code + '0'*int(b > q)
    out = set()
    for i in marks(parent):
        j = i-1+first
        if j:  # The left partial gap is never needed as a witness.
            out.add(u[j] + (2 if parent[i-1] == '0' else 0))
    return out


def substitute(w, p, q):
    return ''.join('0'*(p if c == '0' else q)+'1' for c in w)


def obstruction(directive):
    """Build the disjoint unique factors from the first non-unit difference."""
    outer = []
    for p, q in directive:
        if p >= q+2:
            side = '0'*(q+1)+'1'+'0'*p
            left, middle, right = side, '1'+'0'*q+'1', side[::-1]
            break
        outer.append((p, q))
    else:
        raise ValueError('include a level with p >= q+2')
    for p, q in reversed(outer):
        left = '1'+substitute(left, p, q)[:-1]
        middle = '1'+substitute(middle, p, q)
        right = substitute(right, p, q)
    return left, middle, right


def check(w):
    """Independent substring sets for the four trimmed intervals."""
    s = marks(w)
    assert len(s) <= 3 and all(1 <= i <= len(w) for i in s), (w, s)
    for l, r in product((0, 1), repeat=2):
        all_words, seen = set(), set()
        for i in range(l, len(w)-r):
            hit = False
            for j in range(i, len(w)-r):
                if j+1 in s and (j > i or w[i] == '1'):
                    hit = True
                factor = w[i:j+1]
                all_words.add(factor)
                if hit or (i == j and i+1 in s):
                    seen.add(factor)
        assert not all_words-seen, (w, s, l, r, min(all_words-seen, key=len))


def check_witness(seq):
    left, middle, right = obstruction(seq)
    w = left+middle+right
    start = 0
    for v in (left, middle, right):
        assert w.find(v) == start == w.rfind(v)
        start += len(v)
    # The sequence continued with (2,1) has a tail containing 00100
    # away from the initial position. Construct a genuine prefix directly.
    prefix = '0'
    for p, q in reversed(seq+[(2, 1)]*4):
        prefix = substitute(prefix, p, q)
    assert w in prefix
    s = marks(w)
    assert len(s) == 3
    if len(w) <= 150:
        check(w)


def exact_language(cap, largest):
    """All length-cap windows over all directives with p <= largest.

    At each depth keep only needed lengths. For n >= 4 a window meets
    at most floor(n/2)+1 images since all but its outer two are complete.
    At length three exclude 000 when only p=2 is allowed.
    """
    if cap < 1 or largest < 2:
        raise ValueError('require positive cap and largest >= 2')
    if cap <= 3:
        return {w[:cap] for w in ('000', '001', '010', '100', '101')
                if largest >= 3 or w != '000'}
    out = set()
    for parent in exact_language(cap//2+1, largest):
        for p in range(2, largest+1):
            for q in range(1, p):
                text = substitute(parent, p, q)
                out.update(text[i:i+cap] for i in range(len(text)-cap+1))
    return out


def longer_windows():
    """Generate hits outward from the marks, separately for each length."""
    from random import Random
    rng = Random(301211)
    for _ in range(120):
        text = '0'
        for _ in range(10):
            p = rng.randint(2, 13)
            q = rng.randint(1, p-1)
            text = substitute(text, p, q)[:5000]
        n = rng.randrange(65, 241)
        k = rng.randrange(len(text)-n+1)
        w = text[k:k+n]
        s = marks(w)
        assert len(s) <= 3 and all(1 <= i <= n for i in s)
        for a, b in product((0, 1), repeat=2):
            for j in range(1, n-a-b+1):
                seen = {w[i:i+j] for i in range(a, n-b-j+1)}
                hit = {w[i:i+j] for z in s
                       for i in range(max(a, z-j), min(z, n-b-j+1))
                       if z > i+1 or j == 1 or w[i] == '1'}
                assert seen == hit, (w, a, b, j, s)
    print('120 longer mixed-directive windows')


def tests(extended):
    cap, largest = (40, 6) if extended else (20, 4)
    assert exact_language(1, 4) == {'0', '1'}
    assert exact_language(2, 4) == {'00', '01', '10'}
    assert exact_language(3, 2) == {'001', '010', '100', '101'}
    assert marks('101001') == {1, 3, 5}
    check('101001')
    words = exact_language(cap, largest)
    cases = 0
    for n in range(cap, 0, -1):
        for w in words:
            check(w)
        cases += len(words)
        if n != 1:
            words = {w[:-1] for w in words}
    print('All directives with p <=', largest, 'through length', cap,
          'distinct words', cases, flush=True)
    total = 0
    for p in range(3, 10 if extended else 6):
        for q in range(1, p-1):
            for k in range(4 if extended else 2):
                for outer in product(((2, 1), (3, 2)), repeat=k):
                    check_witness(list(outer)+[(p, q)])
                    total += 1
    print('Disjoint unique witnesses', total)
    if extended:
        longer_windows()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true')
    tests(parser.parse_args().extended)
