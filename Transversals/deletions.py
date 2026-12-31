"""Capped mark supports and a small-deletion query index."""
from bisect import bisect_left
from dataclasses import dataclass


class _Mark:
    __slots__ = ('position', 'best', 'owners')

    def __init__(self, p):
        self.position = p
        self.best = None
        self.owners = []


def _select(keys, k):
    """Zero-based selection on distinct keys."""
    if len(keys) <= 5:
        return sorted(keys)[k]
    medians = [sorted(keys[i:i+5])[2] for i in range(0, len(keys)-4, 5)]
    pivot = _select(medians, len(medians)//2)
    left = [x for x in keys if x < pivot]
    if k < len(left):
        return _select(left, k)
    if k == len(left):
        return pivot
    return _select([x for x in keys if x > pivot], k-len(left)-1)


def _trim(row, cap):
    live = []
    for d, mark in row:
        if mark.best is None:
            live.append(mark)
            mark.best = d
        elif d < mark.best:
            mark.best = d
    if len(live) > cap:
        bound = _select([(m.best, m.position) for m in live], cap-1)
        result = [(m.best,m) for m in live if (m.best,m.position) <= bound]
    else:
        result = [(m.best,m) for m in live]
    for m in live:
        m.best = None
    return result


@dataclass(frozen=True)
class Support:
    start: int
    stop: int
    copies: int
    marks: tuple
    crossings: tuple  # one actual crossing start per mark in the same order
    token: int

    def order(self):
        return self.stop-self.start, self.start


def _earlier(a, b):
    if b is None or (a is not None and a.order() <= b.order()):
        return a
    return b


class Deletions:
    """Supply a BalancedMarks instance and a stream of DISTINCT text positions.

    low contains one record per real edge whose support has size <= budget.
    profile[j] describes a shortest possible failure after at most j deletions.
    """
    def __init__(self, index, marks, budget=1):
        if budget < 0:
            raise ValueError("negative deletion budget")
        self.budget = budget
        cap = budget+1
        g = index.grammar
        rows = [[] for _ in g.pair]
        self.count = 0

        def offer(v, d, mark):
            rows[v].append((d, mark))
            if len(rows[v]) == 2*cap:
                rows[v] = _trim(rows[v], cap)

        for p in marks:
            if not 0 <= p < index.n:
                raise ValueError("mark outside text")
            self.count += 1
            mark = _Mark(p)
            v, pos = index.root, p+1
            while g.pair[v] is not None:
                x, y = g.pair[v]
                if pos < g.width[x]:
                    v = x
                else:
                    pos -= g.width[x]
                    offer(x, pos, mark)
                    v = y
            assert v == 0

        for v in reversed(range(len(g.pair))):
            rows[v] = _trim(rows[v], cap)
            if g.pair[v] is not None:
                x, y = g.pair[v]
                for d, mark in rows[v]:
                    offer(x, d+g.width[y], mark)
                    offer(y, d, mark)

        self.low = []
        self.by_token = [None]*g.terminals
        best = [None]*cap
        private = []
        self._used = []
        for token, size, start, freq in index.targets:
            hits = [m for d, m in rows[token] if d < size]
            if len(hits) < cap:
                crossings = tuple(m.position-d for d, m in rows[token] if d < size)
                a = Support(start, start+size, freq, tuple(m.position for m in hits), crossings, token)
                self.by_token[token] = a
                for m in hits:
                    if not m.owners:
                        self._used.append(m)
                    m.owners.append(len(self.low))
                self.low.append(a)
                best[len(hits)] = _earlier(best[len(hits)], a)
                if len(hits) == 1:
                    m = hits[0]
                    if m.best is None:
                        private.append(m)
                    m.best = _earlier(m.best, a)
        for i in range(1, cap):
            best[i] = _earlier(best[i-1], best[i])
        self.profile = tuple(best)
        self._private = tuple(m.best for m in private)

    def essential(self):
        """One shortest private witness per indispensable mark of an attractor."""
        if self.budget < 1 or self.profile[0] is not None:
            raise ValueError("requires positive budget and a valid attractor")
        return self._private

    def prepare(self):
        """Group sorted supports into a trie. Sort each distinct used mark once."""
        marks = sorted(self._used, key=lambda x:x.position)
        keys = [[] for _ in self.low]
        for j, mark in enumerate(marks):
            for i in mark.owners:
                keys[i].append(j)

        # Partition each group by next symbol, clearing only touched bins.
        by_label = [[] for _ in marks]
        bins = [None]*len(marks)
        self._next, self._answer = [[]], [None]
        todo = [(0, 0, list(range(len(keys))))]
        while todo:
            parent, depth, group = todo.pop()
            touched = []
            for i in group:
                if len(keys[i]) == depth:
                    self._answer[parent] = _earlier(self._answer[parent], self.low[i])
                else:
                    j = keys[i][depth]
                    if bins[j] is None:
                        bins[j] = []
                        touched.append(j)
                    bins[j].append(i)
            for j in touched:
                child = len(self._next)
                self._next.append([])
                self._answer.append(None)
                by_label[j].append((parent,child))
                todo.append((child,depth+1,bins[j]))
                bins[j] = None

        # A global sweep emits every child list in increasing label order.
        for mark, arcs in zip(marks,by_label):
            for parent, child in arcs:
                self._next[parent].append((mark.position,child))
        return self

    def after(self, removed):
        """Shortest failure after deleting these marks. Call prepare() once first."""
        r = sorted(removed)
        if len(r) > self.budget:
            raise ValueError("query exceeds deletion budget")
        answer = None
        todo = [(0,0)]
        while todo:
            parent, lo = todo.pop()
            answer = _earlier(answer, self._answer[parent])
            row = self._next[parent]
            for i in range(lo,len(r)):
                at = bisect_left(row, (r[i],))
                if at < len(row) and row[at][0] == r[i]:
                    todo.append((row[at][1], i+1))
        return answer
