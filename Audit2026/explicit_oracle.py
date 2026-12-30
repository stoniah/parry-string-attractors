"""Independent finite tests for ExactLength.explicit. Run from the repository root.

PYTHONPATH=. python3 -BP Audit2026/explicit_oracle.py
Use --baseline to require the historical Py_ssize_t failure instead of the fix.
The huge-alphabet probe only checks counts and a lazy sample.
"""
import platform
import sys
from collections import Counter
from itertools import combinations, islice, product
from random import Random

from ExactLength.explicit import ExplicitIndex

SEED = 0xD0312026
rng = Random(SEED)
stats = Counter()
baseline = "--baseline" in sys.argv
assert __debug__, "checks require assertions enabled"


def literal(doc, alphabet, absent):
    """Enumerate factors by all intervals, then apply the two word definitions."""
    f = {doc[i:j] for i in range(len(doc)+1) for j in range(i, len(doc)+1)}
    if absent:
        # Every nonempty minimal absent word has a present prefix.
        return {u + (a,) for u in f for a in alphabet
                if u + (a,) not in f and (u + (a,))[1:] in f}
    # Count distinct real neighbors at all positions, including overlapping ones.
    left, right = {}, {}
    for i in range(len(doc)+1):
        for j in range(i, len(doc)+1):
            x = doc[i:j]
            if i:
                left.setdefault(x, set()).add(doc[i-1])
            if j < len(doc):
                right.setdefault(x, set()).add(doc[j])
    return {w for w in f if len(w) >= 2 and len(left[w[1:-1]]) >= 2
            and len(right[w[1:-1]]) >= 2}


def check(tag, docs, pos, extra=0, modes=(True, False)):
    docs = tuple(map(tuple, docs))
    pos = tuple(pos)
    observed = set().union(*docs)
    sigma = len(observed)
    assert observed == set(range(sigma))
    alphabet = range(sigma+extra)
    wanted = set(pos)
    m = min(len(docs[i]) for i in pos)
    results = []
    for absent in modes:
        try:
            distinct = {d: literal(d, alphabet, absent) for d in set(docs)}
            memberships = [distinct[d] for d in docs]
            gold = set.intersection(*(memberships[i] for i in wanted))
            for i, words in enumerate(memberships):
                if i not in wanted:
                    gold.difference_update(words)
            idx = ExplicitIndex(docs, pos, extra=extra, absent=absent)
            assert idx.pivot in wanted and len(docs[idx.pivot]) == m
            pivot = docs[idx.pivot]
            for length in [None, *range(-1, m+4), 2**63]:
                expected = gold if length is None else {w for w in gold if len(w) == length}
                assert idx.count(length) == len(expected), (length, idx.count(length), len(expected))
                got = set()
                for desc in idx.report(length):
                    if len(desc) == 1:
                        word = tuple(desc)
                    else:
                        a, i, j, b = desc
                        assert 0 <= i <= j <= m, desc
                        word = (a,) + pivot[i:j] + (b,)
                    assert word in expected and word not in got, (length, desc, word)
                    got.add(word)
                assert got == expected, (length, expected-got)
                stats["queries"] += 1
                stats["spelled"] += len(got)
            stats["MAW" if absent else "EBF"] += 1
            if absent:
                for branch in ("direct", "split", "mixed", "tiled"):
                    stats[branch] += getattr(idx, branch, 0)
            results.append(gold)
        except Exception:
            print("replay", tag, docs, pos, extra, absent, flush=True)
            raise
    stats[tag] += 1
    return results


def dense(docs):
    letters = sorted(set().union(*docs))
    return [tuple(letters.index(a) for a in d) for d in docs]


def exhaustive():
    for k, bound in [(1, 7), (2, 4), (3, 2), (4, 1)]:
        words = [w for n in range(bound+1) for w in product(range(2), repeat=n)]
        for docs in product(words, repeat=k):
            for mask in range(1, 1 << k):
                pos = [i for i in range(k) if mask >> i & 1]
                check("exhaustive", dense(docs), pos, 3)


def random_cases():
    for _ in range(300):
        k, s = rng.randrange(1, 12), rng.randrange(1, 11)
        docs = dense([rng.choices(range(s), k=rng.randrange(32)) for _ in range(k)])
        pos = sorted(rng.sample(range(k), rng.randint(1, k)))
        extra = rng.randrange(5)
        gold = check("random", docs, pos, extra)
        rev = check("reverse", [d[::-1] for d in docs], pos, extra)
        assert rev == [{w[::-1] for w in g} for g in gold]
        perm = rng.sample(range(k), k) + [rng.randrange(k), pos[0]]
        copies = [docs[i] for i in perm]
        target = [i for i, j in enumerate(perm) if j in pos]
        assert check("permuted_copies", copies, target, extra) == gold
        tab = list(range(len(set().union(*docs))))
        rng.shuffle(tab)
        tab.extend(range(len(tab), len(tab)+extra))
        rename = lambda w: tuple(tab[a] for a in w)
        assert check("relabel", list(map(rename, docs)), pos, extra) == [set(map(rename, g)) for g in gold]


def stress():
    # q independent large root vetoes and a tiny tail. For q=4 all 16
    # incidence signatures occur. Positive adjacencies can block disjoint cells.
    for q, s in [(4,32), (5,32), (8,32), (9,40), (12,64)]:
        masks = list(range(16))*2 if q == 4 else [rng.randrange(1<<q) for _ in range(s)]
        supports = [[a for a in range(s) if (masks[a] >> i) & 1] for i in range(q)]
        assert len(set(map(tuple, supports))) == q
        for support in supports:
            rng.shuffle(support)
        doc = rng.sample(range(s), s)
        docs = [doc, *supports, [0]]
        before = stats.copy()
        gold, = check("root_tiles", docs, [0], modes=(True,))
        if not baseline:
            assert stats["tiled"] > before["tiled"] and stats["mixed"] > before["mixed"], q
        assert check("root_duplicates", docs + [doc] + supports, [0, len(docs)],
                     modes=(True,)) == [gold]

    # Force a two-digit lookup plus a residual digit by lifting N past 2**16.
    # The positive cell (0,1) has complementary masks and must be blocked.
    masks = [0x555, 0xaaa] + [((a+1)*1093) & 4095 for a in range(62)]
    supports = [[a for a in range(64) if masks[a] >> i & 1] for i in range(12)]
    assert len(set(map(tuple, supports))) == 12
    doc = tuple(range(64))
    small, = check("chunk_short", [doc, *supports], [0], modes=(True,))
    assert (0, 1) not in small
    assert check("chunk_long", [doc]*1024 + supports, range(1024), modes=(True,)) == [small]

    # Isolate a nonempty center. Four disjoint stars, two of each orientation.
    # A common negative occurrence saves one cell through all four stars.
    k = 20
    def encode(left, right):
        return tuple(v for a, b in zip(left, right) for v in (a, 2*k, k+b))

    top = list(range(k))
    p = encode(top, top[1:]+top[:1])
    supports = [[a for a in top if a != skip] for skip in range(1, 13)]
    neg = []
    for t in range(4):
        for j in (1, 2):
            x, y = supports[3*t], supports[3*t+j]
            neg.append(encode(x, y) if t % 2 else encode(y, x))
    docs = [p, *neg, (1, 2*k, k+1)]
    gold, = check("stars", docs, [0], modes=(True,))
    assert (0, 2*k, k) in gold
    changed = list(neg[0])
    changed[2], changed[5] = changed[5], changed[2]
    bad, = check("star_hole", docs + [changed], [0], modes=(True,))
    assert (0, 2*k, k) not in bad
    check("many_negatives", [p] + neg*17, [0])
    check("many_positives", [p]*130 + neg, range(130))
    # A high-degree star has 78 distinct supports opposite its fixed side.
    # Break the shared occurrence (0, marker, k) at either end of the tie.
    k = 14
    p = encode(list(range(k)), [*range(1,k), 0])
    neg = [encode(range(12), [a for a in range(k) if a not in omit])
           for omit in combinations(range(1, k), 2)]
    for reverse in [False, True]:
        orient = lambda w: w[::-1] if reverse else w
        docs = [orient(d) for d in [p, *neg]]
        cell = orient((0, 2*k, k))
        good, = check("degree", docs, [0], modes=(True,))
        assert cell in good
        for j in (1, -1):
            trial = docs.copy()
            changed = list(orient(docs[j]))
            changed[2], changed[5] = changed[5], changed[2]
            trial[j] = orient(changed)
            bad, = check("degree_hole", trial, [0], modes=(True,))
            assert cell not in bad

    for base in [(), (0,), (0,1,0), (0,1,1,0)]:
        check("periodic", [base*20, base*19, base*18], [0, 1], 1)
        assert check("contradiction", [base, base], [0], 2) == [set(), set()]


def asymmetric():
    # Rectangular nonempty center with repeated left or right supports,
    # parallel edges with different realized pairs, and a tiny direct tail.
    for l, r in [(8, 24), (25, 9), (14, 17)]:
        def weave(a, b):
            n = max(len(a), len(b))
            aa = list(a) + rng.choices(a, k=n-len(a))
            bb = list(b) + rng.choices(b, k=n-len(b))
            rng.shuffle(aa)
            rng.shuffle(bb)
            return tuple(c for x, y in zip(aa, bb) for c in (x, l+r, y))

        for _ in range(8):
            left, right = range(l), range(l, l+r)
            a = [rng.sample(left, rng.randrange(l//2, l)) for _ in range(7)]
            b = [rng.sample(right, rng.randrange(r//2, r)) for _ in range(7)]
            edges = [(i,i) for i in range(5)] + [(0,1)]*2
            edges += [(rng.randrange(7), rng.randrange(7)) for _ in range(6)]
            neg = [weave(a[i], b[j]) for i, j in edges]
            docs = [weave(left, right), *neg, weave([0,1], [l,l+1])]
            check("asymmetric", docs, [0], modes=(True,))


def overflow():
    for extra in [sys.maxsize, sys.maxsize+1, 2**80+3]:
        try:
            idx = ExplicitIndex([()], [0], extra=extra)
        except OverflowError:
            assert baseline and extra > sys.maxsize
            stats["historical_overflow"] += 1
            continue
        assert idx.count(1) == idx.count() == extra
        assert idx.count(2) == 0 and list(islice(idx.report(1), 3)) == [(0,), (1,), (2,)]
        stats["large_count"] += 1
    assert stats["historical_overflow"] == (2 if baseline else 0)


if __name__ == "__main__":
    print(platform.python_version(), "seed", SEED, "baseline", baseline, flush=True)
    overflow()
    stress()
    print("stress", dict(stats), flush=True)
    exhaustive()
    random_cases()
    asymmetric()
    print("complete", dict(stats), flush=True)
