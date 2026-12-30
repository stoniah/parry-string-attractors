"""Recover a 0/1 matrix product from counts of substring transform runs.

See run-product.md. Python inputs are conformable matrices with integer entries
in {0, 1}. The oracle sees a binary string and a list of half-open intervals.
"""
from bisect import bisect_right

LEFT = '100001'
ANCHOR = '10000001'
HEADER = '000000001'


def encode(value, width):
    return ''.join(b+'1' for b in format(value, f'0{width}b'))


def tag(side, bit, flip):
    return LEFT+str(bit)+str(side)+str(bit ^ (side & flip))


def groups(width, flip):
    """Prefix -> (first output bit, last bit, known internal changes).

    The anchor group's internal changes are deliberately omitted.
    """
    g = {ANCHOR: ('1', str(1 ^ flip), 0)}
    for side in range(2):
        for bit in range(2):
            u = tag(side, bit, flip)
            for d in range(1, len(u)):
                c = u[-d-1]
                triple = ('0', '1', 2*width-1) if d == 1 else (c, c, 0)
                prior = g.setdefault(u[-d:]+ANCHOR, triple)
                assert prior == triple
    return sorted(g.items())


def endpoints(lows, highs):
    return [(x, y) if x is not None else None for x, y in zip(lows, highs)]


def merge(a, b):
    return [x if y is None else y if x is None else (min(x[0], y[0]), max(x[1], y[1]))
            for x, y in zip(a, b)]


def correction(bins, moving):
    """Changes outside the anchor minus changes in the residual sequence."""
    last = residual = None
    diff = 0
    for j, pair in enumerate(bins):
        if pair:
            a, b = pair[0][1], pair[1][1]
            diff += int(last is not None and last != a)
            diff -= int(residual is not None and residual != a)
            last = residual = b
        if j < len(moving):
            first, final, cost = moving[j]
            diff += cost+int(last is not None and last != first)
            last = final
    return diff


class Encoding:
    def __init__(self, a, b, flip, copies=1, calibrate=True):
        k = self.k = len(a)
        h = len(b)
        if (k < 1 or copies < 1 or h < 1 or h*copies < 2 or flip not in (0, 1) or
                any(len(row) != width or any(x not in (0, 1) for x in row)
                    for matrix, width in ((a, h), (b, k)) for row in matrix)):
            raise ValueError('need k by h and h by k bit matrices with k >= 1 and h*copies >= 2')
        w = (2*k+3).bit_length()
        width = self.inner = h*copies
        v = (width-1).bit_length()
        head = len(HEADER)+2*w
        record = len(LEFT)+3+len(ANCHOR)+2*(v+w)
        self.block = size = head+width*record
        self.limit = head+2*record
        self.flip = flip
        zero, one = [0]*h, [1]*h
        rows = [*a, zero, one, one, zero, *zip(*b)]
        chunks = []
        for p, row in enumerate(rows):
            chunks.append(HEADER+encode(p, w))
            side = int(p >= k+2)
            rank = (3*k+5 if side else k+1)-p
            for col, bit in enumerate(row):
                for c in range(copies):
                    chunks.append(tag(side, int(bit), flip)+ANCHOR+
                                  encode(col*copies+c, v)+encode(rank, w))
        self.text = ''.join(chunks)
        assert len(self.text) == (2*k+4)*size
        if not calibrate:
            return
        self.prefixes, self.moving = zip(*groups(width, flip))
        # Optional output-range queries. Full blocks look into the next
        # block. The last block of a query uses truncated finite suffixes.
        self.skips = [0]
        self.last_skip = []
        for p in range(2*k+4):
            start, end = p*size, (p+1)*size
            self.skips.append(self.skips[-1]+sum(
                self.text[x:x+len(ANCHOR)] < ANCHOR for x in range(start, end)))
            self.last_skip.append(sum(
                self.text[x:min(end, x+len(ANCHOR))] < ANCHOR for x in range(start, end)))

        def summary(p, final):
            left = p*size
            end = left+size
            bound = end if final else len(self.text)
            lows = [None]*(len(self.prefixes)+1)
            highs = lows.copy()
            for j in range(left, end):
                key = self.text[j:min(bound, j+self.limit)]
                g = bisect_right(self.prefixes, key)
                if g and key.startswith(self.prefixes[g-1]):
                    continue
                z = (key, self.text[j-1] if j > left else '1')
                if lows[g] is None or z < lows[g]:
                    lows[g] = z
                if highs[g] is None or z > highs[g]:
                    highs[g] = z
            return endpoints(lows, highs)

        acc = [None]*(len(self.prefixes)+1)
        self.left = []
        for p in reversed(range(k+4)):
            acc = merge(summary(p, False), acc)
            if p < k:
                self.left.append(acc)
        self.left.reverse()
        acc = [None]*(len(self.prefixes)+1)
        self.right = []
        for p in range(k+4, 2*k+4):
            self.right.append(merge(acc, summary(p, True)))
            if p < 2*k+3:
                acc = merge(acc, summary(p, False))

    def interval(self, i, j):
        if not (0 <= i < self.k and 0 <= j < self.k):
            raise IndexError((i, j))
        return i*self.block, (self.k+5+j)*self.block

    def band(self, i, j, sentinel=False):
        """Positions in the output occupied by rotations starting with ANCHOR."""
        self.interval(i, j)
        last = self.k+4+j
        start = self.skips[last]-self.skips[i]+self.last_skip[last]+int(sentinel)
        return start, start+(last+1-i)*self.inner

    def offset(self, i, j):
        return correction(merge(self.left[i], self.right[j]), self.moving)


def product(a, b, oracle, copies=None):
    """Integer product using one batch on one binary text.

    By default use exact endpoint corrections. With copies >= 64 the
    algorithm uses repetition and rounding alone, tolerating bounded noise.
    """
    if copies is not None and copies < 64:
        raise ValueError('use at least 64 copies for rounding')
    k = len(a)
    enc = [Encoding(a, b, t, copies or 1, copies is None) for t in (0, 1)]
    pairs = [(i, j) for i in range(k) for j in range(k)]
    queries = [enc[0].interval(i, j) for i, j in pairs]
    shift = len(enc[0].text)
    both = queries+[(l+shift, r+shift) for l, r in queries]
    counts = list(oracle(enc[0].text+enc[1].text, both))
    if len(counts) != 2*k*k:
        raise ValueError('need one answer per interval')
    rows, cols = list(map(sum, a)), list(map(sum, zip(*b)))
    out = [[0]*k for _ in range(k)]
    for p, (i, j) in enumerate(pairs):
        diff = counts[k*k+p]-counts[p]
        base = 2*(len(b)-rows[i]-cols[j])
        if copies is None:
            value = diff+1-enc[1].offset(i, j)+enc[0].offset(i, j)-base
            assert value % 4 == 0
            out[i][j] = value//4
        else:
            out[i][j] = (diff+1-copies*base+2*copies)//(4*copies)
        assert 0 <= out[i][j] <= min(rows[i], cols[j])
    return out
