"""Reference model for tradeoff.md. No dynamic time claims for this code.

Explicit strings, dense minimizers, and scans over sorted records replace
dynamic synchronizing sets, lexicographic range trees and LCE oracles.
Position i means a start in the block. The query [lo,hi) is a union of
complete local factors. The extension follows the whole block.
"""
from collections import defaultdict
from dataclasses import dataclass

from cycle_rank import first


def intervals(s):
    """Duval, one interval per factor copy."""
    i = 0
    while i < len(s):
        j, k = i+1, i
        while j < len(s) and s[k] <= s[j]:
            k = i if s[k] < s[j] else k+1
            j += 1
        p = j-k
        while i <= k:
            yield i, i+p
            i += p


def repeat(s, size):
    return (s*(size//len(s)+1))[:size]


def sync(w, tau):
    """Leftmost minimizer in one window. May be dense on the full text."""
    return min(range(tau), key=lambda i: w[i:i+2*tau])


def period(w, tau):
    return next((p for p in range(1, tau//3+1) if w[p:] == w[:-p]), None)


def phase(w, p):
    """Canonical root and zero-based starting offset in that root."""
    root = min(w[i:i+p] for i in range(p))
    return root, (-w.index(root)) % p


def agreement(w, root, a):
    return next((j for j, c in enumerate(w) if c != root[(a+j) % len(root)]), len(w))


@dataclass
class Anchor:
    start: int
    end: int
    pos: int
    left: str
    raw: str
    key: str


@dataclass
class Run:
    start: int
    end: int
    left: int
    e: int
    a: int
    low: int
    high: int
    raw_tail: str
    key_tail: str


class Block:
    def __init__(self, text, tau, cap):
        self.text, self.tau, self.cap = text, tau, cap
        self.d = d = 3*tau-1
        assert tau >= 1 and cap > 2*len(text)
        self.owner = []
        self.keys = []
        self.anchors = []
        self.internal = defaultdict(list)
        self.seam = defaultdict(list)
        for l, b in intervals(text):
            f = text[l:b]
            self.owner.extend([(l, b)]*len(f))
            for j in range(len(f)):
                self.keys.append(repeat(f[j:]+f[:j], cap))
            marks, runs = set(), set()
            for i in range(l, b-d+1):
                w = text[i:i+d]
                p = period(w, tau)
                if not p:
                    marks.add(i+sync(w, tau))
                    continue
                x, e = i, i+d
                while x > l and text[x-1] == text[x-1+p]:
                    x -= 1
                while e < b and text[e] == text[e-p]:
                    e += 1
                runs.add((x, e, p))
            for j in marks:
                self.anchors.append(Anchor(l, b, j, text[l:j][::-1], text[j:], self.keys[j]))
            for x, e, p in runs:
                root, start = phase(text[x:e], p)
                a = (start+e-x) % p
                if e < b:
                    self.internal[root].append(Run(l, b, x, e, a, 0, 0,
                                                   text[e:], self.keys[e]))
                else:
                    raw, key = text[b:], self.keys[l]
                    low = agreement(raw, root, a)
                    high = agreement(key, root, a)
                    assert 0 <= low <= high < p
                    self.seam[root].append(Run(l, b, x, e, a, low, high,
                                               raw[low:], key[high:]))
        self.anchors.sort(key=lambda t: (t.key, t.pos))
        for group in self.internal.values():
            group.sort(key=lambda t: (t.key_tail, t.e))
        for group in self.seam.values():
            group.sort(key=lambda t: (t.high+t.a, t.key_tail, t.e-t.a))

    def lists(self, x, lo, hi):
        """Long local crossings. Each output list is already in stable key order."""
        if len(x) < self.d:
            return
        w = x[:self.d]
        p = period(w, self.tau)
        if not p:
            a = sync(w, self.tau)
            left, right = x[:a][::-1], x[a:]
            yield 'anchor', [t.pos-a for t in self.anchors
                             if lo <= t.start < hi and t.end-t.pos >= self.d-a
                             and t.left.startswith(left) and t.raw <= right < t.key]
            return
        root, start = phase(w, p)
        length = agreement(x, root, start)
        c = (length+start) % p
        q = x[length:]
        yield 'internal', [t.e-length for t in self.internal.get(root, ())
                           if lo <= t.start < hi and t.a == c and t.e-t.left >= length
                           and t.raw_tail <= q < t.key_tail]
        # Both continuations at a factor end exit the periodic word below it.
        # An internal run may exit in either direction.
        if q and q[0] > root[c]:
            return
        for offset in (c, c+p):
            out = []
            for t in self.seam.get(root, ()):
                if not lo <= t.start < hi or not 0 <= offset-t.a < p:
                    continue
                k = length+t.a-offset
                if not self.d <= k <= t.e-t.left:
                    continue
                if (t.low+t.a, t.raw_tail) <= (offset, q) < (t.high+t.a, t.key_tail):
                    out.append(t.e-k)
            yield 'seam', out

    def marked(self, ap):
        """Count long residuals on a progression of nested suffixes."""
        if not ap:
            return 0
        b = self.owner[ap[0]][1]
        cut = first(len(ap), lambda j: ap[j] >= b)
        count = first(cut, lambda j: ap[j]+self.d > b)
        rest = ap[cut:]
        if not rest:
            return count

        def long(i):
            return int(self.owner[i][1]-i >= self.d)
        # Last start need not have a full following window of p starts.
        count += long(rest[0])
        if len(rest) > 1:
            count += long(rest[-1])
        if len(rest) > 2:
            count += (len(rest)-2)*long(rest[1])
        return count

    def errors(self, x, lo, hi, extension):
        """Count spurious crossings by bands and monotone progression cuts."""
        total = 0
        b = len(self.text)
        h = self.d
        while h <= min(b, len(x)):
            hits = [i for i in range(max(lo, b-2*h+1, b-len(x)), min(hi, b-h+1))
                    if self.text.startswith(x[:h], i)]
            # Direct scans in place of two monotone binary searches.
            ap = [i for i in hits if self.text[i:] <= x < self.text[i:]+extension]
            if len(ap) > 1:
                assert ap == list(range(ap[0], ap[-1]+1, ap[1]-ap[0]))
            total += self.marked(ap)
            h *= 2
        return total
