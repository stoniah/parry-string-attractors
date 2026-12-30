"""Static binary witnesses and sensitivity of the substring profile.

This model enumerates the occurrence and extension primitives directly.
The sparse rectangles and their signed differences are the main objects.
"""
from collections import Counter
from math import isqrt


MARK = '01110'
SEP = '01111110'


def minimum_length(b):
    r = 1 << b
    return 8+r*(14*b*r+13)


def witness(b, length=None):
    if b < 3:
        raise ValueError('use at least three bits')
    r = 1 << b
    if length is None:
        length = minimum_length(b)
    if length < minimum_length(b):
        raise ValueError('insufficient length')
    add, extra = divmod(length-minimum_length(b), 2*r)
    h = 4*b*r+add

    def arm(bits, right, more):
        w = ['0']*(h+3*b*r+more)
        prefix = 0
        for k, digit in enumerate(bits[::-1] if right else bits):
            pos = h+k*r+(prefix << (b-1-k)) if right else h+3*k*r+prefix
            assert pos < len(w)-2*b
            w[pos] = digit
            prefix = 2*prefix+int(digit)
        w[-2*b:] = ''.join(c+'0' for c in bits)
        return ''.join(w)

    parts = [SEP]
    for i in range(r):
        bits = format(i, '0%db' % b)
        parts.extend((arm(bits, False, 2*i < extra)[::-1], MARK,
                      arm(bits, True, 2*i+1 < extra), SEP))
    return ''.join(parts)


def predicted(b, length):
    """Second differences at j = |w|+1 from bilateral extension counts."""
    r = 1 << b
    h = 4*b*r+(length-minimum_length(b))//(2*r)
    result = Counter()
    for k in range(b):
        for l in range(b-k):
            base = 1+len(MARK)+2*h+(3*k+l)*r
            sign = -1 if k+l == b-1 else 1
            for u in range(1 << k):
                for v in range(1 << l):
                    result[base+u+(v << (b-1-l))] += sign
    return 1+len(MARK)+2*h, {j: t for j, t in result.items() if t}


def clean(a):
    return {i: x for i, x in a.items() if x}


def word_profile(words):
    """Brute force. Include the two trailing zeros for differences."""
    n = max(map(len, words), default=0)
    return [0]+[len({w[i:i+j] for w in words for i in range(len(w)-j+1)})
                for j in range(1, n+1)]+[0, 0]


def curvature(values):
    return clean({j: values[j-1]-2*values[j]+values[j+1]
                  for j in range(1, len(values)-1)})


def left(a, c, b, t):
    k = 0
    while k < min(c, t) and a[c-k-1] == b[t-k-1]:
        k += 1
    return k


def right(a, c, b, t):
    k = 0
    while c+k < len(a) and t+k < len(b) and a[c+k] == b[t+k]:
        k += 1
    return k


def span(w, c, offset, h, p):
    """Maximal p-periodic extension of the indicated h-letter anchor."""
    a = c+offset
    return (a-left(w, a, w, a+p),
            a+p+right(w, a, w, a+p))


def frontier(points):
    out = []
    for x, y in sorted(set(points), reverse=True):
        if x and y and (not out or y > out[-1][1]):
            out.append((x, y))
    return out[::-1]


def rectangles(a, b, others=(), h=None, direct=False, stats=None):
    """Return the Pareto frontier of discarded rectangles for joining a,b."""
    w, c = a+b, len(a)
    if h is None:
        h = max(1, isqrt(len(w)+sum(map(len, others))))
    assert h >= 1
    points = []
    small = [0]*h
    for j, target in enumerate((w, *others)):
        def pair(t):
            x = left(w, c, target, t)
            if j == 0 and t > c:
                x = min(x, t-c)
            return x, right(w, c, target, t)

        groups = [(1, c), (c+1, len(target))] if j == 0 else [(1, len(target))]
        for start, end in groups:
            # Slow substitute for the short search. Each target center
            # is examined, but only O(h) small corners are kept.
            for t in range(start, end):
                x, y = pair(t)
                if direct:
                    points.append((x, y))
                else:
                    i = min(x, h-1)
                    small[i] = max(small[i], min(y, h-1))
            if direct:
                continue
            for offset in (-h, 0):
                if not 0 <= c+offset <= len(w)-h:
                    continue
                anchor = w[c+offset:c+offset+h]
                for lo in range(start, end, h):
                    hits = [t for t in range(lo, min(lo+h, end))
                            if t+offset >= 0 and target.startswith(anchor, t+offset)]
                    if len(hits) < 2:
                        points.extend(pair(t) for t in hits)
                        continue
                    p = hits[1]-hits[0]
                    assert hits == list(range(hits[0], hits[-1]+1, p))
                    x0, y0 = span(w, c, offset, h, p)
                    u, v = span(target, hits[0], offset, h, p)
                    A, B = c-x0, y0-c
                    if A > p and B:
                        points.append((A-p, B))
                    base = max(u, c) if j == 0 and start > c else u
                    candidates = {u+A, v-B}
                    for threshold in (base+A-p+1, base+A):
                        k = max(0, (threshold-hits[0]+p-1)//p)
                        if k < len(hits):
                            candidates.add(hits[k])
                    for t in candidates:
                        if hits[0] <= t <= hits[-1] and (t-hits[0]) % p == 0:
                            points.append(pair(t))
                    if stats is not None:
                        stats['progressions'] += 1
                        stats['largest'] = max(stats['largest'], len(hits))
    return frontier(points+list(enumerate(small)))


def join_changes(a, b, others=(), h=None, stats=None):
    """Signed change in second differences of the union profile."""
    f = rectangles(a, b, others, h, stats=stats)
    out = Counter()
    last = 0
    for x, y in f+[(len(a), 0)]:
        # (last,x] times (y,|b|], converted to four coefficients
        # of (1-z)^2 and shifted by one to index central differences.
        out[last+y+1] += 1
        out[x+y+1] -= 1
        out[last+len(b)+1] -= 1
        out[x+len(b)+1] += 1
        last = x
    return clean(out)
