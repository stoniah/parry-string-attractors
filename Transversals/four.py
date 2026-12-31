"""At most four choices of marks witness every substring-minimal failure."""
from .basis import basis_dense


def witnesses(word):
    """Integer letters in [0,n). A row lists positions in increasing letter order."""
    groups = basis_dense(word)
    if not groups:
        return ()
    positions = [[] for _ in word]
    for i, x in enumerate(word):
        positions[x].append(i)
    covers = [[] for _ in word]
    endpoint = [None] * len(word)
    bind = [None] * len(word)
    for t, group in enumerate(groups):
        stop = 0
        for i, j in group:
            for p in range(max(stop, i), j):
                covers[p].append(t)
                assert len(covers[p]) <= 2
            stop = j
        i, j = group[0]
        x = word[i]
        endpoint[x] = i
        endpoint[word[j-1]] = j-1
        for p in range(i+1, j-1):
            if word[p] == x:
                break  # first gap suffices for a diagonal
            z = word[p]
            if bind[z] is None or j-i < bind[z][2]:
                bind[z] = x, p-i, j-i, t

    neighbors = [[] for _ in groups]

    def conflict(u, v):
        # Parallel edges at different letters are harmless.
        neighbors[u].append(v)
        neighbors[v].append(u)

    for x, row in enumerate(positions):
        if endpoint[x] is None:
            continue
        if bind[x]:
            for v in covers[endpoint[x]]:
                conflict(v, bind[x][3])
            continue
        first = covers[row[0]]
        other = next((covers[p] for p in row if all(t not in first for t in covers[p])), None)
        if other is not None:
            for u in first:
                for v in other:
                    conflict(u, v)
        else:
            assert len(first) == 2
            conflict(*first)
            for u in first:
                avoiding = next(covers[p] for p in row if u not in covers[p])
                for v in avoiding:
                    if v not in first:
                        conflict(u, v)

    degree = list(map(len, neighbors))
    order = [i for i, d in enumerate(degree) if d < 4]
    for u in order:
        for v in neighbors[u]:
            degree[v] -= 1
            if degree[v] == 3:
                order.append(v)
    assert len(order) == len(groups)
    color = [-1] * len(groups)
    for u in reversed(order):
        color[u] = next(c for c in range(4) if all(color[v] != c for v in neighbors[u]))

    rows = []
    for c in range(max(color)+1):
        mark = [-1] * len(word)
        for x, row in enumerate(positions):
            if row and (not bind[x] or endpoint[x] is not None):
                mark[x] = next(p for p in row if all(color[t] != c for t in covers[p]))
        for z, pair in enumerate(bind):
            if pair and endpoint[z] is None:
                x, offset, _, _ = pair
                assert mark[x] >= 0
                mark[z] = mark[x]+offset
                assert word[mark[z]] == z
        rows.append(tuple(p for p in mark if p >= 0))
    return tuple(rows)
