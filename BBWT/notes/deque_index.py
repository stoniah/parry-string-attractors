"""An implicit BBWT of any interval of a growing or shrinking deque.

See deque-index.md for the model, schedule, proofs and limitations.
Views are valid until the next successful edit. Positions in the public API
are zero-based relative to the deque (fragment) or to the view (queries).
"""
from functools import cmp_to_key
from heapq import merge

from cycle_rank import Index, first


def shift(row):
    i, a, b = row
    return (a if i+1 == b else i+1, a, b)


def bands(x, y):
    p = 1
    while p <= y-x:
        yield max(x, y-2*p+1), y-p+1, p
        p *= 2


class Keys(Index):
    """Reuse the raw and periodic comparisons. Only equality IDs are dynamic."""
    def __init__(self):
        self.text = {}
        self.ids = {}
        self.intern = {}
        self.serial = 0

    def change(self, x, y, left, add):
        for k in range((y-x).bit_length()):
            p = 1 << k
            i = x if left else y-p
            if add:
                key = (1, self.text[i]) if not k else (
                    p, self.ids[i, p//2][0], self.ids[i+p//2, p//2][0])
                if key not in self.intern:
                    self.serial += 1
                    self.intern[key] = [self.serial, 0]
                self.intern[key][1] += 1
                self.ids[i, p] = self.intern[key][0], key
            else:
                _, key = self.ids.pop((i, p))
                self.intern[key][1] -= 1
                if not self.intern[key][1]:
                    del self.intern[key]

    def lce(self, i, j, limit):
        h = 0
        for k in range(limit.bit_length()-1, -1, -1):
            p = 1 << k
            if h+p <= limit and self.ids[i+h, p][0] == self.ids[j+h, p][0]:
                h += p
        return h

    def probe(self, row, q, depth=None):
        """q is a periodic row or a pair (letter, periodic row)."""
        if len(q) == 3:
            return self.compare(row, q, depth)
        c, tail = q
        a = self.text[row[0]]
        if a != c:
            return -1 if a < c else 1
        return self.compare(shift(row), tail, None if depth is None else depth-1)


class Routing:
    """Packed merge bits. Bit 1 sends a row to the right source half."""
    def __init__(self, width):
        self.width = width
        self.bits, self.base = [], []
        self.total = 0

    def append(self, j, right):
        d = j % self.width
        if d == 0:
            self.bits.append(0)
            self.base.append(self.total)
        if right:
            self.bits[-1] |= 1 << d
            self.total += 1

    def ones(self, j):
        b, d = divmod(j, self.width)
        if b == len(self.base):
            return self.total
        return self.base[b]+(self.bits[b] & ((1 << d)-1)).bit_count()


class Catalog:
    """A wavelet tree of source offsets in key order."""
    def __init__(self, keys, a, n):
        self.keys, self.a, self.n = keys, a, n
        self.route, self.best = {}, {}

    def build(self, pieces):
        order = cmp_to_key(self.keys.compare)
        work = {}
        n = self.n
        for l, r in pieces:
            for i in range(l, r):
                t = n+i-self.a
                self.best[t] = i, l, r
                work[t] = [self.best[t]]
                yield
        for t in range(n-1, 0, -1):
            dest = work[t] = []
            bits = self.route[t] = Routing(n.bit_length())
            half = n >> t.bit_length()
            for row in merge(work.pop(2*t), work.pop(2*t+1), key=order):
                bits.append(len(dest), (row[0]-self.a) & half)
                dest.append(row)
                yield
            self.best[t] = dest[0]
        self.rows = work[1]

    def nodes(self, l, r):
        x, y = l-self.a, r-self.a
        while x < y:
            p = 1 << ((y-x).bit_length()-1)
            if x:
                p = min(p, x & -x)
            yield (self.n+x)//p
            x += p

    def bound(self, q, h=None, upper=False):
        return first(self.n, lambda j: self.keys.probe(self.rows[j], q, h) >= int(upper))

    def _boxes(self, l, r, lo, hi):
        def visit(t, a, b, x, y):
            if x >= y or b <= l or a >= r:
                return
            if l <= a and b <= r:
                yield t, x, y
                return
            v = self.route[t]
            i, j = v.ones(x), v.ones(y)
            mid = (a+b)//2
            yield from visit(2*t, a, mid, x-i, y-j)
            yield from visit(2*t+1, mid, b, i, j)
        yield from visit(1, self.a, self.a+self.n, lo, hi)

    def rank(self, l, r, q):
        return sum(y-x for _, x, y in self._boxes(l, r, 0, self.bound(q)))

    def progression(self, l, r, q, h):
        lo, hi = self.bound(q, h), self.bound(q, h, True)

        def extreme(t, x, y, last):
            while t < self.n:
                v = self.route[t]
                i, j = v.ones(x), v.ones(y)
                if (i < j if last else j-i == y-x):
                    t, x, y = 2*t+1, i, j
                else:
                    t, x, y = 2*t, x-i, y-j
            return t-self.n+self.a

        active = list(self._boxes(l, r, lo, hi))
        if not active:
            return None
        a = extreme(*active[0], False)
        b = extreme(*active[-1], True)
        m = sum(y-x for _, x, y in active)
        return a, b, m, (b-a)//(m-1) if m > 1 else 0


class Block:
    def __init__(self, keys, a, n):
        self.keys, self.a, self.b = keys, a, a+n
        self.cycle = Catalog(keys, a, n)
        self.bbwt = Catalog(keys, a, n)
        self.job = self._build()

    def _build(self):
        stack = []
        for i in range(self.a, self.b):
            f = i, i+1
            while stack and self.keys.less(stack[-1], f):
                f = stack.pop()[0], i+1
                yield
            stack.append(f)
            yield
        yield from self.cycle.build([(self.a, self.b)])
        yield from self.bbwt.build(stack)

    def advance(self):
        for _ in range(2*((self.b-self.a).bit_length()+1)):
            if next(self.job, False) is False:
                self.job = None
                return True
        return False

    def minimum(self, stop, end):
        """Argmin of text[i:end] over i in [self.a, stop)."""
        win = None
        cat = self.cycle
        for l, r, h in bands(self.a, stop):
            q = min((cat.best[t] for t in cat.nodes(l, r)), key=cmp_to_key(self.keys.compare))
            a, b, _, _ = cat.progression(l, r, q, h)
            for i in (a, b):
                if win is None or self.keys.less((i, end), (win, end)):
                    win = i
        return win

    def corrected(self, x, y, factor, q):
        """Reassign starts [x,y) from this block cycle to the supplied cycle."""
        cat = self.cycle
        total = cat.rank(x, y, q)
        for l, r, h in bands(x, y):
            match = cat.progression(l, r, q, h)
            if not match:
                continue
            a, b, m, step = match

            def below(f):
                def test(i):
                    return self.keys.probe((i, *f), q) < 0
                low = test(a)
                if low == test(b):
                    return m if low else 0
                t = first(m, lambda j: test(a+j*step) != low)
                return t if low else m-t

            total += below(factor)-below((self.a, self.b))
        return total


class DequeIndex:
    def __init__(self):
        self.keys = Keys()
        self.l = self.r = self.version = 0
        self.blocks = {}
        self.pending = set()

    def __len__(self):
        return self.r-self.l

    def _edit(self, left, add, c=None):
        if not add and not len(self):
            raise IndexError("empty deque")
        self.version += 1
        if add:
            self.l -= int(left)
            self.r += int(not left)
            self.keys.text[self.l if left else self.r-1] = c
        self.keys.change(self.l, self.r, left, add)
        for k in range(len(self).bit_length()):
            p = 1 << k
            i = self.l if left else self.r-p
            if i % p:
                continue
            if add:
                self.blocks[i, p] = Block(self.keys, i, p)
                self.pending.add((i, p))
            else:
                self.pending.discard((i, p))
                del self.blocks[i, p]
        if not add:
            c = self.keys.text.pop(self.l if left else self.r-1)
            self.l += int(left)
            self.r -= int(not left)
        for tag in tuple(self.pending):
            if self.blocks[tag].advance():
                self.pending.remove(tag)
        if not add:
            return c

    def append(self, c):
        self._edit(False, True, c)

    def appendleft(self, c):
        self._edit(True, True, c)

    def pop(self):
        return self._edit(False, False)

    def popleft(self):
        return self._edit(True, False)

    def _cover(self, x, y):
        def visit(i, p):
            block = self.blocks[i, p]
            if block.job is None:
                yield block
            else:
                yield from visit(i, p//2)
                yield from visit(i+p//2, p//2)

        while x < y:
            p = 1 << ((y-x).bit_length()-1)
            if x:
                p = min(p, x & -x)
            yield from visit(x, p)
            x += p

    def fragment(self, l=0, r=None, circular=False):
        r = len(self) if r is None else r
        if not 0 <= l < r <= len(self):
            raise IndexError((l, r))
        return View(self, self.l+l, self.l+r, circular)


class Stride:
    def __init__(self, keys, f, progression):
        a, b, self.n, step = progression
        self.f = f
        if keys.compare((a, *f), (b, *f)) <= 0:
            self.a, self.step = a, step
        else:
            self.a, self.step = b, -step

    def __len__(self):
        return self.n

    def __getitem__(self, i):
        if not 0 <= i < self.n:
            raise IndexError(i)
        return self.a+self.step*i, *self.f


def bracket(lists, compare, admissible):
    """Two neighbors of a monotone cut, with one predicate call per round."""
    pool = [(v, 0, len(v)) for v in lists if len(v)]
    key = cmp_to_key(compare)
    low = high = None
    while pool:
        mids = [(v[(a+b)//2], v, a, b) for v, a, b in pool]
        mids.sort(key=lambda t: key(t[0]))
        need = (sum(b-a for v, a, b in pool)+1)//2
        for pivot, _, a, b in mids:
            need -= b-a
            if need <= 0:
                break
        ok = admissible(pivot)
        if ok and (low is None or compare(pivot, low) > 0):
            low = pivot
        if not ok and (high is None or compare(pivot, high) < 0):
            high = pivot
        pool = []
        for q, v, a, b in mids:
            if ok and compare(q, pivot) <= 0:
                a = (a+b)//2+1
            elif not ok and compare(q, pivot) >= 0:
                b = (a+b)//2
            if a < b:
                pool.append((v, a, b))
    return low, high


class View:
    def __init__(self, parent, l, r, circular):
        self.parent, self.version, self.keys = parent, parent.version, parent.keys
        self.l, self.r = l, r
        self.parts = list(parent._cover(l, r))
        self.fixed, self.moving = [], []
        if circular:
            self.moving = [(b, b.a, b.b, (l, r)) for b in self.parts]
            return
        winners = []
        for block in self.parts:
            i = block.minimum(block.b, r)
            if not winners or self.keys.less((i, r), (winners[-1], r)):
                winners.append(i)
            else:
                winners.append(winners[-1])
        cross = {}
        for j, x in enumerate(winners[:-1]):
            cut = self.parts[j].b
            if x in cross or self.keys.less((cut, r), (x, r)):
                continue
            ix = first(len(winners), lambda t: winners[t] > x)
            y = r
            if ix < len(winners):
                z = self.parts[ix]
                y = z.a+first(z.b-z.a, lambda t:
                              self.keys.less((z.minimum(z.a+t+1, r), r), (x, r)))
            cross[x] = y
        cuts = sorted(cross.items())
        t = 0
        for b in self.parts:
            left, right = b.a, b.b
            while t < len(cuts) and cuts[t][0] < b.b:
                a, end = cuts[t]
                self.moving.append((b, max(a, b.a), min(end, b.b), (a, end)))
                if a <= b.a:
                    left = min(end, b.b)
                else:
                    right = a
                if end > b.b:
                    break
                t += 1
            if left < right:
                self.fixed.append((b, left, right))

    def _check(self):
        if self.version != self.parent.version:
            raise RuntimeError("view expired after deque edit")

    def less(self, q):
        self._check()
        return (sum(b.bbwt.rank(x, y, q) for b, x, y in self.fixed)
                +sum(b.corrected(x, y, f, q) for b, x, y, f in self.moving))

    def row_rank(self, pos):
        """Number of strictly smaller periodic keys, by local source position."""
        self._check()
        i = self.l+pos
        if not self.l <= i < self.r:
            raise IndexError(pos)
        for block, x, y in self.fixed:
            if x <= i < y:
                cat = block.bbwt
                return self.less(cat.best[cat.n+i-cat.a])
        for _, x, y, f in self.moving:
            if x <= i < y:
                return self.less((i, *f))
        raise AssertionError("uncovered position")

    def key_at(self, j):
        self._check()
        if not 0 <= j < self.r-self.l:
            raise IndexError(j)

        def yes(q):
            return self.less(q) <= j

        lists = [b.cycle.rows for b in self.parts]+[b.bbwt.rows for b, _, _ in self.fixed]
        low, high = bracket(lists, self.keys.compare, yes)
        extra = []
        for anchor in (low, high):
            if anchor is None:
                continue
            extra.append([anchor])
            for b, x, y, f in self.moving:
                for l, r, h in bands(x, y):
                    p = b.cycle.progression(l, r, anchor, h)
                    if p:
                        extra.append(Stride(self.keys, f, p))
        found, _ = bracket(extra, self.keys.compare, yes)
        assert found is not None
        return found

    def access(self, j):
        i, a, b = self.key_at(j)
        return self.keys.text[i-1 if i != a else b-1]

    def _bucket(self, c):
        self._check()
        a = b = 0
        for block in self.parts:
            v = block.cycle.rows
            a += first(len(v), lambda i: self.keys.text[v[i][0]] >= c)
            b += first(len(v), lambda i: self.keys.text[v[i][0]] > c)
        return a, b

    def lf(self, j):
        """Map last-column position j to the corresponding first-column position."""
        q = self.key_at(j)
        i, a, b = q
        prev = i-1 if i != a else b-1
        return self.less((prev, a, b))+j-self.less(q)

    def psi(self, j):
        q = self.key_at(j)
        return self.less(shift(q))+j-self.less(q)

    def select(self, c, k):
        a, b = self._bucket(c)
        if not 0 <= k < b-a:
            raise IndexError(k)
        return self.psi(a+k)

    def rank(self, c, end):
        if not 0 <= end <= self.r-self.l:
            raise IndexError(end)
        a, b = self._bucket(c)
        if end == self.r-self.l:
            return b-a
        q = self.key_at(end)
        i, x, y = q
        num = self.less((c, q))-a
        if self.keys.text[i-1 if i != x else y-1] == c:
            num += end-self.less(q)
        return num
