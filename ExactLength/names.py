"""Exact equality names for SLP outputs by simultaneous recompression.

Nonnegative symbols are letters. A negative symbol ~i references rule i.
Rules are in dependency order. A final list of wrapper rules is never
referenced and gives the nonempty outputs to compare.
"""
from collections import defaultdict


def _expose(row, fringe):
    for x in row:
        if x < 0:
            yield from fringe[~x]
        else:
            yield x


def _blocks(rules, inner):
    names, fringe, out = {}, [], []
    for i, row in enumerate(rules):
        parts = []
        for x in _expose(row, fringe):
            a, n = (x, 1) if isinstance(x, int) else x
            if a >= 0 and parts and parts[-1][0] == a:
                parts[-1] = (a, n+parts[-1][1])
            else:
                parts.append((a, n))
        if i < inner:
            assert not parts or (parts[0][0] >= 0 and parts[-1][0] >= 0)
            fringe.append(parts[:1]+([~i] if len(parts) > 2 else [])+
                          (parts[-1:] if len(parts) > 1 else []))
            parts = parts[1:-1]
        out.append([a if a < 0 else names.setdefault((a, n), len(names)) for a, n in parts])
    return out, len(names)


def _cut(rules, inner):
    # Count directed adjacencies across all expanded outputs.
    mult = [int(i >= inner) for i in range(len(rules))]
    for i in reversed(range(len(rules))):
        for x in rules[i]:
            if x < 0:
                mult[~x] += mult[i]
    edges = defaultdict(int)
    first, last = [], []
    for i, row in enumerate(rules):
        prev = head = None
        for x in row:
            a = first[~x] if x < 0 else x
            if head is None:
                head = a
            elif mult[i]:
                assert prev != a
                edges[prev, a] += mult[i]
            prev = last[~x] if x < 0 else x
        first.append(head)
        last.append(prev)
    if not edges:
        return first[inner:], None, None
    return (None, *_partition(edges))


def _flat(rules):
    # On alternate phases charge only pairs explicit in the grammar.
    # A missing edge here is not a stopping criterion for the wrappers.
    edges = defaultdict(int)
    for row in rules:
        for i in range(1, len(row)):
            a, b = row[i-1], row[i]
            if min(a, b) >= 0:
                assert a != b
                edges[a, b] += 1
    return _partition(edges) if edges else (None, None)


def _partition(edges):
    # Greedy undirected cut, then use its heavier direction.
    graph = defaultdict(list)
    for (a, b), freq in edges.items():
        graph[a].append((b, freq))
        graph[b].append((a, freq))
    left, right = set(), set()
    for a, adj in graph.items():
        x = sum(w for b, w in adj if b in left)
        y = sum(w for b, w in adj if b in right)
        (left if x <= y else right).add(a)
    lr = sum(w for (a, b), w in edges.items() if a in left and b in right)
    rl = sum(w for (a, b), w in edges.items() if b in left and a in right)
    assert 4*max(lr, rl) >= sum(edges.values())
    if lr < rl:
        left, right = right, left
    return left, right


def _pairs(rules, inner, size, left, right):
    names, fringe, out = {}, [], []
    for i, row in enumerate(rules):
        parts = list(_expose(row, fringe))
        if i < inner:
            lo = int(bool(parts) and parts[0] in right)
            hi = len(parts)-int(bool(parts) and parts[-1] in left)
            fringe.append(parts[:lo]+([~i] if hi > lo else [])+parts[hi:])
            parts = parts[lo:hi]
        result = []
        for a in parts:
            if a in right and result and result[-1] in left:
                result[-1] = names.setdefault((result[-1], a), size+len(names))
            else:
                result.append(a)
        out.append(result)
    return out


def equal_names(grammar, outputs):
    """Return one integer per output, equal exactly for equal expansions."""
    if not outputs:
        return []
    inner = len(grammar)
    rules = grammar+[[~v] for v in outputs]
    while True:
        rules, size = _blocks(rules, inner)
        answer, left, right = _cut(rules, inner)
        if answer is not None:
            assert None not in answer
            return answer
        rules = _pairs(rules, inner, size, left, right)
        # Recompress the literal part to keep rule sizes linear, even
        # when the first partition only shrinks high-multiplicity items.
        rules, size = _blocks(rules, inner)
        left, right = _flat(rules)
        if left is not None:
            rules = _pairs(rules, inner, size, left, right)


def center_names(graphs):
    """Each entry is (_Index, suffix links, global letter map, reversed?)."""
    rules, outputs = [], []
    for g, links, alphabet, reverse in graphs:
        nodes = range(1, len(g.edges)-1)
        prefix = [None]
        for v in nodes:
            high = {g.depth[u]+d: (u, a, d) for u, a, d in g.inc[v]}
            row = []
            end = g.depth[v]
            while end >= g.minimum[v]:
                u, a, d = high[end]
                row.append(prefix[u] if u else alphabet[a])
                end = g.minimum[u]+d-1
            prefix.append(~len(rules))
            rules.append(row[::-1] if reverse else row)
        whole = [None]*(len(nodes)+1)
        for v in sorted(nodes, key=g.depth.__getitem__):
            q = links[v]
            row = [prefix[v]]+([whole[q]] if q else [])
            whole[v] = ~len(rules)
            rules.append(row[::-1] if reverse else row)
        outputs.extend(~whole[v] for v in nodes)
    keys = iter(equal_names(rules, outputs))
    # ID 0 is the empty center, including for empty documents.
    ids = {}
    return [[0]+[ids.setdefault(next(keys), len(ids)+1) for _ in range(1, len(g.edges)-1)]
            for g, _, _, _ in graphs]
