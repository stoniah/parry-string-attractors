"""Run-length recognition and inflation of a fixed run skeleton. See runs.md."""
from collections import Counter
from .linear import Grammar, certify_dense
from .transversals import canonical


def paths(skeleton):
    """Eligible letters by directed path, in first-appearance numbering.

    Return None if the skeleton itself fails. The empty alphabet gives [].
    """
    s = canonical(skeleton)
    if any(x == y for x, y in zip(s, s[1:])):
        raise ValueError('the skeleton must have unequal consecutive letters')
    if not isinstance(certify_dense(s), Grammar):
        return None
    if not s:
        return []
    k = max(s)+1
    f = [0]*k
    for x in s:
        f[x] += 1
    ok = [True]*k
    nxt, prev = [-1]*k, [-1]*k
    for x, y in zip(s, s[1:]):
        if f[x] < f[y]:
            ok[x] = False
        elif f[x] > f[y]:
            ok[y] = False
        else:
            assert nxt[x] in (-1, y) and prev[y] in (-1, x)
            nxt[x], prev[y] = y, x
    result = []
    for x in range(k):
        if ok[x] and (prev[x] < 0 or not ok[prev[x]]):
            path = []
            while x >= 0 and ok[x]:
                path.append(x)
                x = nxt[x]
            result.append(tuple(path))
    assert sum(map(len, result)) == sum(ok)
    return result


def recognize_runs(runs):
    """Input is an iterable of (letter, positive length) maximal runs."""
    lengths = {}
    letters = []
    for c, p in runs:
        if p < 1 or (letters and c == letters[-1]):
            raise ValueError('expected positive maximal runs')
        if lengths.setdefault(c, p) != p:
            return False
        letters.append(c)
    graph = paths(letters)
    if graph is None:
        return False
    allowed = {x for path in graph for x in path}
    large = {i for i, size in enumerate(lengths.values()) if size > 1}
    return large <= allowed and all(x not in large or y not in large
                                    for path in graph for x, y in zip(path, path[1:]))


def inflation_counts(skeleton, extra):
    """Number of accepted inflations by extra length from 0 through extra."""
    if extra < 0:
        raise ValueError('extra length must be nonnegative')
    s = canonical(skeleton)
    graph = paths(s)
    if graph is None:
        return [0]*(extra+1)
    f = Counter(s)
    total = [1]+[0]*extra
    for path in graph:
        skip, take = total, [0]*(extra+1)
        for x in path:
            new = [0]*(extra+1)
            for i in range(f[x], extra+1):
                new[i] = skip[i-f[x]]+new[i-f[x]]
            skip, take = [a+b for a, b in zip(skip, take)], new
        total = [a+b for a, b in zip(skip, take)]
    return total
