"""Independent slot and core checks. Exhaustive work here replaces fast indexes."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import groupby, product
from random import Random

stats = Counter()


@lru_cache(maxsize=60000)
def lyndon(x):
    return all(x < x[i:]+x[:i] for i in range(1, len(x)))


def cfl(w):
    # Repeatedly take the longest Lyndon prefix of the entire remaining word.
    while w:
        j = next(i for i in range(len(w), 0, -1) if lyndon(w[:i]))
        yield w[:j]
        w = w[j:]


def extend(w, length):
    return (w*((length+len(w)-1)//len(w)))[:length]


def runs(factors, h):
    # Keep every duplicate. Return run letters, not just their number.
    rows = [(extend(f[i:]+f[:i], h), f[i-1]) for f in factors for i in range(len(f))]
    return ''.join(k for k, _ in groupby(col for _, col in sorted(rows)))


def schedule(x):
    n = len(x)
    active = {t: [] for t in range(1, n)}
    heavy, path = set(), {}

    def visit(side, l, r, top):
        if r-l == 1:
            return
        candidates = range(l+1, r)
        m = (max(i for i in candidates if lyndon(x[l:i])) if side == 0 else
             min(i for i in candidates if lyndon(x[i:r])))
        for child, (i, j) in enumerate([(l, m), (m, r)]):
            assert lyndon(x[i:j])
            node = (side, i, j)
            if child == int(r-m > m-l):
                heavy.add(node)
                path[node] = top
            else:
                path[node] = node
            if child == side:
                for t in (range(m, r) if side == 0 else range(l+1, m+1)):
                    active[t].append(node)
            visit(side, i, j, path[node])

    for side in range(2):
        visit(side, 0, n, (side, 0, n))
    for t, nodes in active.items():
        by_start = sorted(nodes, key=lambda node: node[1])
        assert [p for _, l, r in by_start for p in range(l, r)] == list(range(n))
        factors = [x[l:r] for _, l, r in sorted(nodes, key=lambda u: (-u[0], u[1]))]
        for power in [1, 3]:
            ref = list(cfl((x[t:]+x[:t])*power))
            assert Counter(ref) == Counter(factors + [x]*(power-1))
            assert runs(ref, 2*n) == runs(factors + [x]*(power > 1), 2*n)
            stats['rotations'] += 1
    return active, heavy, path


def test(x, sizes):
    n = len(x)
    active, heavy, path = schedule(x)
    stats['roots'] += 1
    for b in sizes:
        for a in range(1, n, b):
            end = min(a+b, n)-1
            block = range(a, end+1)
            static = set.intersection(*(set(active[t]) for t in block)) - heavy

            def old(node):
                s, l, r = node
                return r <= a if s == 0 else l >= end

            def crosses(node):
                s, l, r = node
                return l < a-4*b if s == 0 else r > end+4*b

            def signature(t):
                return sorted((0, node) if old(node) else (1, path[node])
                              for node in active[t] if node in heavy
                              and (old(node) or crosses(node)))

            def moving(t, s):
                nodes = [u for u in active[t] if u[0] == s and u in heavy
                         and not old(u) and crosses(u)]
                assert len(nodes) <= 1
                return nodes[0] if nodes else None

            def segment(ts):
                cores = {}
                for s in range(2):
                    chain = [moving(t, s) for t in ts]
                    if not any(chain):
                        continue
                    assert all(chain)
                    left = max(l for _, l, r in chain)
                    c = min(r for _, l, r in chain)
                    tails = [x[c:r]+extend(x[l:r], 3*n) for _, l, r in chain]
                    assert [y[:2*n] for y in tails] == sorted(y[:2*n] for y in tails)
                    cores[s] = set(range(left+1, c-4*b+1))
                    if cores[s] and len(set(chain)) > 1:
                        stats['changing_cores'] += 1
                return cores

            for _, group in groupby(block, signature):
                whole = list(group)
                initial = segment(whole)
                for ts in [whole] + ([whole[1:], whole[:-1]] if len(whole) > 1 else []):
                    cores = segment(ts)
                    assert all(v <= cores[s] for s, v in initial.items())
                    k = b
                    while k < 2*n:
                        slots = defaultdict(list)
                        for t in ts:
                            for node in active[t]:
                                s, l, r = node
                                f = x[l:r]
                                h = node in heavy
                                for p in range(l, r):
                                    i = p-l
                                    if not h:
                                        key = ('light', node, i)
                                        period, offset = f, i
                                    elif p > l and p+2*k <= r:
                                        key = ('interior', p)
                                        period, offset = x, p
                                    else:
                                        shift = r-2*k+1-l if len(f) > 2*k else 0
                                        offset = (i-shift) % len(f)
                                        assert offset < min(2*k, len(f))
                                        key = ('edge', node, offset)
                                        period = f[shift:]+f[:shift]
                                    color = period[offset-1]
                                    word = extend(period[offset:]+period[:offset], 2*k)
                                    assert (color, word) == (f[i-1], extend(f[i:]+f[:i], 2*k))
                                    stats['lookups'] += 1
                                    if node in static or (h and (old(node) or p in cores.get(s, ()))):
                                        slots[key].append((t, color, word))
                        for key, entries in slots.items():
                            assert len({(col, w) for _, col, w in entries}) == 1
                            lo, hi = entries[0][0], entries[-1][0]
                            assert [t for t, _, _ in entries] == list(range(lo, hi+1))
                            stats[key[0]] += 1
                        k *= 2


if __name__ == '__main__':
    for chars, limit in [('ab', 9), ('abc', 6)]:
        for n in range(2, limit+1):
            for w in product(chars, repeat=n):
                word = ''.join(w)
                if lyndon(word):
                    test(word, [1, 2, 3, n])
    rng = Random(7401)
    for motif in ['a', 'ab', 'abcb', 'abaa', 'bcbcbcc']:
        word = 'a'+motif*10+'d'
        test(min(word[i:]+word[:i] for i in range(len(word))), [2, 3, 5])
    for _ in range(40):
        word = ''.join(rng.choices('abcd', k=rng.randrange(18, 60)))
        root = min(word[i:]+word[:i] for i in range(len(word)))
        if lyndon(root):
            test(root, [2, 4])
    print(dict(stats))
    assert stats['changing_cores']
