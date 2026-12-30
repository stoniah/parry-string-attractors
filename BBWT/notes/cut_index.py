"""Square-root query reduction for BBWT. See cut-index.md.

The default backend rebuilds an ordinary static suffix index after a
substitution. The polylogarithmic update theorem uses cited dynamic oracles.
Position and occurrence numbers are zero-based. Equal keys use increasing
source order. Only nonempty words are indexed by this reference code.
"""
from functools import cmp_to_key
from math import isqrt

from cycle_rank import Index, first


class Rebuild(Index):
    """Ordinary suffix selection, LCE, character access and short-window IPM."""
    def substitute(self, i, c):
        self.__init__(self.text[:i]+c+self.text[i+1:])

    def ipm(self, z, h, start, stop):
        """Occurrences of text[z:z+h] with start in [start,stop), span < h."""
        assert 0 <= z <= self.n-h and 0 <= start < stop <= self.n-h+1
        assert stop-start <= h

        def cmp(i):
            d = self.lce(i, z, min(h, self.n-i))
            if d == h:
                return 0
            return -1 if i+d == self.n or self.text[i+d] < self.text[z+d] else 1

        lo = first(self.n, lambda j: cmp(self.sa[j]) >= 0)
        hi = first(self.n, lambda j: cmp(self.sa[j]) > 0)
        count, x, y = self._rectangle(start, stop, lo, hi)
        step = (y-x)//(count-1) if count > 1 else 0
        return count, x, step


class Records:
    """Summaries for minimum suffix starts under any finite continuation."""
    def __init__(self, backend):
        self.s = backend
        n = self.n = backend.n
        self.base = p = 1 << (n-1).bit_length()
        self.ends = [0]*(2*p)
        self.candidates = [[] for _ in range(2*p)]
        for i in range(n):
            self.ends[p+i] = i+1
            self.candidates[p+i] = [i]
        for t in range(p-1, 0, -1):
            self.ends[t] = max(self.ends[2*t], self.ends[2*t+1])
            self._merge(t)

    def update(self, i):
        t = (self.base+i)//2
        while t:
            self._merge(t)
            t //= 2

    def _merge(self, t):
        a = self.candidates[2*t]+self.candidates[2*t+1]
        if not a:
            return
        r = self.ends[t]
        best = a[0]
        for i in a[1:]:
            m = self.s.lce(i, best, r-max(i, best))
            # Compare with an endmarker greater than every letter.
            if best+m == r or (i+m < r and self.s.text[i+m] < self.s.text[best+m]):
                best = i
        bands = {}
        for i in a:
            if i < best or self.s.lce(i, best, r-i) < r-i:
                continue
            k = (r-i).bit_length()
            if k not in bands:
                bands[k] = [i]
            elif len(bands[k]) == 1:
                bands[k].append(i)
            else:
                bands[k][-1] = i
        self.candidates[t] = [i for pair in bands.values() for i in pair]

    def smaller(self, i, j):
        if i == j:
            return False
        return self.s.less((i, self.n), (j, self.n))

    def winner(self, x):
        """Least full suffix starting in [0,x]."""
        t = self.base+x
        win = x
        while t > 1:
            if t % 2:
                for i in self.candidates[t-1]:
                    if self.smaller(i, win):
                        win = i
            t //= 2
        return win

    def first_below(self, z, inclusive):
        """First physical start with full suffix below text[z:], or n."""
        def hits(t):
            return any((i == z and inclusive) or self.smaller(i, z)
                       for i in self.candidates[t])
        if not hits(1):
            return self.n
        t = 1
        while t < self.base:
            t *= 2
            if not hits(t):
                t += 1
        return t-self.base

    def owner(self, x):
        a = self.winner(x)
        return a, self.first_below(a, False)

    def block(self, x):
        """Maximal equal-factor block, returned as (left, right, period)."""
        a, b = self.owner(x)
        l = first(a, lambda i: not self.s.less((a, b), self.owner(i)))
        r = b+first(self.n-b, lambda i: self.s.less(self.owner(b+i), (a, b)))
        return l, r, b-a


def back(q):
    i, a, b = q
    return (i-1 if i != a else b-1, a, b)


def forward(q):
    i, a, b = q
    return (i+1 if i+1 < b else a, a, b)


class CutIndex:
    def __init__(self, text, backend=Rebuild, threshold=None):
        if not text:
            raise ValueError('expected nonempty text')
        self.s = backend(text)
        self.n = len(text)
        self.tree = Records(self.s)
        self.d = isqrt(self.n-1)+1 if threshold is None else threshold
        if self.d < 1:
            raise ValueError('expected positive threshold')

    def substitute(self, i, c):
        if not 0 <= i < self.n:
            raise IndexError(i)
        self.s.substitute(i, c)
        self.tree.update(i)

    def _crosses(self, z, end, p, d):
        """Finite suffix <= anchor < periodic row at last copy, distance d."""
        i = end-d
        return (not self.tree.smaller(z, i)
                and self.s._suffix(z, (i, end-p, end), self.n+1) < 0)

    def _long(self, z, end, p):
        h = self.d
        cap = min(self.n-z, p)
        while h <= cap:
            m, a, step = self.s.ipm(z, h, end-min(2*h-1, cap), end-h+1)
            if m:
                b = a+(m-1)*step
                if self.tree.smaller(b, a):
                    a, step = b, -step
                j = first(m, lambda t: self.tree.smaller(z, a+t*step))
                if j:
                    d = end-(a+(j-1)*step)
                    if self._crosses(z, end, p, d):
                        return d
            h *= 2
        return None

    def crossings(self, z):
        """One (periodic descriptor of last copy, multiplicity) per active block."""
        if not 0 <= z < self.n:
            raise IndexError(z)
        blocks = {}
        active = {}

        def locate(x):
            if x not in blocks:
                blocks[x] = self.tree.block(x)
            return blocks[x]

        def take(block, d):
            l, end, p = block
            m = (end-l)//p
            t = first(m, lambda j: not self.tree.smaller(z, l+(j+1)*p-d))
            assert t < m and block not in active
            active[block] = ((end-d, end-p, end), m-t)

        for d in range(1, min(self.d, self.n-z+1)):
            i = self.tree.first_below(z+d, True)
            block = locate(max(i-1, 0))
            for _ in range(2):
                _, end, p = block
                if p >= d and self._crosses(z, end, p, d):
                    take(block, d)
                if end == self.n:
                    break
                block = locate(end)
        large = {locate(i) for i in range(0, self.n, self.d)}
        for block in large:
            _, end, p = block
            if p >= self.d:
                d = self._long(z, end, p)
                if d is not None:
                    take(block, d)
        return list(active.values())

    def _raw_below(self, x, q):
        if len(q) == 3:
            return self.s._suffix(x, q, self.n+1) < 0
        c, tail = q
        a = self.s.text[x]
        return a < c or (a == c and self.s._suffix(x+1, tail, self.n+1) < 0)

    def _below(self, row, q):
        if len(q) == 3:
            return self.s.compare(row, q) < 0
        c, tail = q
        a = self.s.text[row[0]]
        return a < c or (a == c and self.s.compare(forward(row), tail) < 0)

    def less(self, q):
        """Strict periodic rank. q may also be a letter followed by a row."""
        cut = first(self.n, lambda j: not self._raw_below(self.s.sa[j], q))
        if not cut:
            return 0
        return cut-sum(w for row, w in self.crossings(self.s.sa[cut-1])
                       if not self._below(row, q))

    def _locate(self, j):
        """Return (actual source row, strict rank) at output slot j."""
        if not 0 <= j < self.n:
            raise IndexError(j)
        saved = {}

        def past(t):
            group = self.crossings(self.s.sa[t])
            count = t+1-sum(w for _, w in group)
            if count <= j:
                saved['best'] = count, group
            return count > j

        first(self.n, past)
        start, group = saved['best']
        key = cmp_to_key(self.s.compare)
        for (i, a, b), m in sorted(group, key=lambda x: key(x[0])):
            if j < start+m:
                shift = (m-1-(j-start))*(b-a)
                return (i-shift, a-shift, b-shift), start
            start += m
        raise AssertionError('missing key in predecessor cut')

    def row_rank(self, i, strict=True):
        if not 0 <= i < self.n:
            raise IndexError(i)
        a, b = self.tree.owner(i)
        r = self.less((i, a, b))
        if strict:
            return r
        l, _, p = self.tree.block(i)
        return r+(a-l)//p

    def source(self, j):
        return self._locate(j)[0][0]

    def access(self, j):
        return self.s.text[back(self._locate(j)[0])[0]]

    def lf(self, j):
        row, start = self._locate(j)
        return self.less(back(row))+j-start

    def psi(self, j):
        row, start = self._locate(j)
        return self.less(forward(row))+j-start

    def _bucket(self, c):
        def at(j):
            return self.s.text[self.s.sa[j]]
        return first(self.n, lambda j: at(j) >= c), first(self.n, lambda j: at(j) > c)

    def select(self, c, k):
        a, b = self._bucket(c)
        if not 0 <= k < b-a:
            raise IndexError(k)
        return self.psi(a+k)

    def rank(self, c, end):
        if not 0 <= end <= self.n:
            raise IndexError(end)
        a, b = self._bucket(c)
        if end == self.n:
            return b-a
        q, start = self._locate(end)
        t = self.less((c, q))-a
        return t+(end-start if self.s.text[back(q)[0]] == c else 0)
