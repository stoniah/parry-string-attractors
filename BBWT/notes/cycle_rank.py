"""Lexicographic ranks among rotations of an arbitrary text interval.

A row (i,l,r) denotes the infinite repetition of T[i:r] T[l:i].
All intervals are half-open. No hashing or explicit periodic expansion.
"""
from bisect import bisect_left
from heapq import merge


def first(n, test):
    """First true in a false-then-true sequence, or n."""
    a, b = 0, n
    while a < b:
        m = (a+b)//2
        if test(m):
            b = m
        else:
            a = m+1
    return a


def doubling(w):
    """Ranks of substrings of lengths 1,2,4,... truncated at the text end."""
    def ranks(keys):
        out = [0]*len(keys)
        prev, value = None, 0
        for i in sorted(range(len(keys)), key=keys.__getitem__):
            if prev is None or keys[i] != keys[prev]:
                value += 1
            prev = i
            out[i] = value
        return out

    layers = [ranks(w)]
    h = 1
    while h < len(w):
        a = layers[-1]
        layers.append(ranks([(x, a[i+h] if i+h < len(w) else 0)
                             for i, x in enumerate(a)]))
        h *= 2
    return layers


class Index:
    def __init__(self, text):
        self.text = text
        self.n = n = len(text)
        self.layers = doubling(text)
        self.sa = sorted(range(n), key=self.layers[-1].__getitem__)
        self.size = size = 1 << (n-1).bit_length()
        self.lists = [[] for _ in range(2*size)]
        for j, i in enumerate(self.sa):
            self.lists[size+j] = [i]
        for j in reversed(range(1, size)):
            self.lists[j] = list(merge(self.lists[2*j], self.lists[2*j+1]))

    def lce(self, i, j, limit):
        h = 0
        for k in range(min(limit.bit_length(), len(self.layers))-1, -1, -1):
            t = self.layers[k]
            if h+(1 << k) <= limit and t[i+h] == t[j+h]:
                h += 1 << k
        return h

    def less(self, x, y):
        """Compare two finite text intervals."""
        a, b = x
        c, d = y
        n = min(b-a, d-c)
        h = self.lce(a, c, n)
        return b-a < d-c if h == n else self.text[a+h] < self.text[c+h]

    def _raw(self, i, n, row, shift=0):
        """Compare n raw letters with n letters of a periodic row."""
        j, l, r = row
        period = r-l
        j = l+(j-l+shift) % period
        h = 0
        while h < min(period, n):
            length = min(period-h, n-h, r-j)
            k = self.lce(i+h, j, length)
            if k < length:
                return -1 if self.text[i+h+k] < self.text[j+k] else 1
            h += length
            j = l
        if n > period:
            k = self.lce(i, i+period, n-period)
            if k < n-period:
                return -1 if self.text[i+period+k] < self.text[i+k] else 1
        return 0

    def compare(self, a, b, depth=None):
        """Compare infinite keys or just their depth-letter prefixes."""
        if a == b:
            return 0
        i, l, r = a
        if r-l < b[2]-b[1]:
            return -self.compare(b, a, depth)
        limit = r-l+b[2]-b[1]
        if depth is not None:
            limit = min(depth, limit)
        h = 0
        while h < limit:
            n = min(r-i, limit-h)
            c = self._raw(i, n, b, h)
            if c:
                return c
            h += n
            i = l
        return 0

    def _suffix(self, i, row, depth):
        n = min(self.n-i, depth)
        c = self._raw(i, n, row)
        return c or -int(n < depth)

    def _rectangle(self, x, y, lo, hi):
        """Count and extreme starts in [x,y) with suffix ranks in [lo,hi)."""
        count, left, right = 0, self.n, -1
        lo += self.size
        hi += self.size
        while lo < hi:
            if lo & 1:
                node = lo
                lo += 1
            elif hi & 1:
                hi -= 1
                node = hi
            else:
                lo //= 2
                hi //= 2
                continue
            t = self.lists[node]
            a, b = bisect_left(t, x), bisect_left(t, y)
            if a < b:
                count += b-a
                left, right = min(left, t[a]), max(right, t[b-1])
        return count, left, right

    def prepare(self, row):
        """One external query. Cache the suffix intervals shared by all factors."""
        def bound(depth, upper):
            return first(self.n, lambda j: self._suffix(self.sa[j], row, depth) >= int(upper))
        return (row, bound(self.n+1, False),
                [(bound(1 << k, False), bound(1 << k, True))
                 for k in range(self.n.bit_length())])

    def rank(self, interval, prepared):
        """Number of strictly smaller periodic rows in this one interval."""
        l, r = interval
        q, cut, bands = prepared
        ans = self._rectangle(l, r, 0, cut)[0]
        for k in range((r-l).bit_length()):
            h = 1 << k
            count, a, b = self._rectangle(max(l, r-2*h+1), r-h+1, *bands[k])
            if not count:
                continue
            step = (b-a)//(count-1) if count > 1 else 0

            def below(test):
                # Along this progression each earlier key prepends the same word.
                start = test(a)
                if start == test(b):
                    return count if start else 0
                t = first(count, lambda j: test(a+j*step) != start)
                return t if start else count-t

            ans -= below(lambda i: self.layers[-1][i]-1 < cut)
            ans += below(lambda i: self.compare((i, l, r), q) < 0)
        return ans
