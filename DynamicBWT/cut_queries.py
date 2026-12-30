"""Static index for factors of T[l:r] all of whose occurrences cross c.

Use as DynamicBWT.cut_queries from the repository root. Coordinates are
zero-based. No substring copies or long-progression scans in a query.
"""
from math import isqrt

from BBWT.notes.cycle_rank import Index, first
from DynamicBWT.corners import frontier


class CutQueries:
    def __init__(self, text):
        if not text:
            raise ValueError('expected nonempty text')
        self.forward = Index(text)
        self.backward = Index(text[::-1])
        self.n = len(text)
        self.rank = [0]*self.n
        for j, i in enumerate(self.forward.sa):
            self.rank[i] = j

    def _interval(self, i, h):
        """Suffix ranks with prefix T[i:i+h]."""
        s, j = self.forward, self.rank[i]

        def hit(t):
            k = s.sa[t]
            return k+h <= self.n and s.lce(k, i, h) == h

        return first(j, hit), j+1+first(self.n-j-1, lambda t: not hit(j+1+t))

    def strips(self, l, c, r, h=None):
        """Disjoint (x0,x1] times (y0,y1] for distinct cut-only factors.

        Point (x,y) represents T[c-x:c+y] at its leftmost occurrence.
        """
        if not 0 <= l < c < r <= self.n:
            raise IndexError((l, c, r))
        if h is None:
            h = isqrt(r-l)
        if h < 1:
            raise ValueError('expected positive scale')
        points = []
        box = self.forward._rectangle

        def left(i, j):
            return self.backward.lce(self.n-i, self.n-j, min(i, j)-l)

        def right(i, j):
            return self.forward.lce(i, j, r-max(i, j))

        def take(t):
            x = left(c, t)
            if t > c:
                x = min(x, t-c)
            points.append((x, right(c, t)))

        # Small widths and heights, via prefix intervals and 2D range counts.
        for x in range(1, min(c-l, h-1)+1):
            def absent(k):
                y = k+1
                low, high = self._interval(c-x, x+y)
                return not (box(l, c-x, low, high)[0] or
                            (c+x+y <= r and box(c, r-x-y+1, low, high)[0]))

            points.append((x, first(min(r-c, h-1), absent)))

        for offset in (-h, 0):
            if not l <= c+offset <= r-h:
                continue
            low, high = self._interval(c+offset, h)

            def span(t, p):
                a = t+offset
                return a-left(a, a+p), a+p+right(a, a+p)

            for start, end in [(l+1, c), (c+1, r)]:
                start = max(start, l-offset)
                end = min(end, r-h-offset+1)
                for lo in range(start, end, h):
                    num, i, j = box(lo+offset, min(lo+h, end)+offset, low, high)
                    if not num:
                        continue
                    u, v = i-offset, j-offset
                    if num == 1:
                        take(u)
                        continue
                    p = (v-u)//(num-1)
                    x0, y0 = span(c, p)
                    a, b = span(u, p)
                    A, B = c-x0, y0-c
                    if A > p and B:
                        points.append((A-p, B))
                    base = max(a, c) if u > c else a
                    tests = [a+A, b-B]
                    for threshold in (base+A-p+1, base+A):
                        tests.append(u+p*max(0, (threshold-u+p-1)//p))
                    for t in tests:
                        if u <= t <= v and (t-u) % p == 0:
                            take(t)

        out = []
        last = 0
        for x, y in frontier(points)+[(c-l, 0)]:
            if last < x and y < r-c:
                out.append((last, x, y, r-c))
            last = x
        return out

    def count(self, l, c, r):
        return sum((x-a)*(y-b) for a, x, b, y in self.strips(l, c, r))
