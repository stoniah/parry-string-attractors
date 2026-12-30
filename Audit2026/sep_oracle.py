"""Cross-check separately compressed MAW and EBF indexes from raw definitions.

From the project root run PYTHONPATH=. python3 -B Audit2026/sep_oracle.py
No repository helper constructs the graphs or computes expected answers.
Only the mutations read source, compiling isolated variants in memory.
"""
from collections import Counter, defaultdict
from functools import lru_cache
import inspect
from itertools import product
from random import Random
import sys

from ExactLength import prescribed, selected, separate

SEED = 0x5E9A2026
stats = Counter()


@lru_cache(maxsize=2048)
def graph(text, code, reverse):
    """Minimize the trie of padded suffixes, then contract unary states."""
    k = len(code)
    body = text[::-1] if reverse else text
    word = (k,) + tuple(map(code.index, body)) + (k+1,)
    trie = [{}]
    for i in range(len(word)):
        u = 0
        for a in word[i:]:
            if a not in trie[u]:
                trie[u][a] = len(trie)
                trie.append({})
            u = trie[u][a]
    # The unique right marker makes every accepting state a leaf.
    dfa, reps = {}, {}
    for i in reversed(range(len(trie))):
        sig = tuple(sorted((a, reps[v]) for a, v in trie[i].items()))
        reps[i] = dfa.setdefault(sig, len(dfa))
    rights = list(dfa)
    keep = [u for u in reversed(range(len(rights))) if len(rights[u]) != 1]
    ids = {x: i for i, x in enumerate(keep)}
    full = [[] for _ in keep]
    for i, u in enumerate(keep):
        for a, v in rights[u]:
            label = [a]
            while len(rights[v]) == 1:
                b, v = rights[v][0]
                label.append(b)
            full[i].append((tuple(label), ids[v]))
            assert i < ids[v]
    # Verify the full language before discarding the interior labels.
    stack, suffixes = [(0, ())], []
    while stack:
        u, prefix = stack.pop()
        if full[u]:
            stack.extend((v, prefix+label) for label, v in full[u])
        else:
            suffixes.append(prefix)
    assert sorted(suffixes) == sorted(word[i:] for i in range(len(word)))
    return tuple(tuple((s[0], v, len(s)) for s, v in row) for row in full), code, reverse


@lru_cache(maxsize=1024)
def answers(t, sigma):
    # Every MAW has a present prefix followed by one alphabet letter.
    # Its proper factors are covered by the maximal prefix and suffix.
    factors = {t[i:j] for i in range(len(t)+1) for j in range(i, len(t)+1)}
    maw = set()
    left, right = defaultdict(set), defaultdict(set)
    for u in factors:
        if u:
            left[u[1:]].add(u[0])
            right[u[:-1]].add(u[-1])
        for a in range(sigma):
            w = u+(a,)
            if w not in factors and w[1:] in factors:
                maw.add(w)
    ebf = {w for w in factors if len(w) >= 2 and
           len(left[w[1:-1]]) >= 2 and len(right[w[1:-1]]) >= 2}
    return ebf, maw


def verify(index, docs, expected, absent, mask=None, *, ebf_only=False):
    """Test exact and unrestricted lengths, including empty results."""
    details = (type(index).__name__, absent, mask)
    args = () if mask is None else (mask,)
    opts = {} if ebf_only else dict(absent=absent)
    by_length = defaultdict(set)
    for w in expected:
        by_length[len(w)].add(w)
    by_length[None] = expected
    for length in (None, *range(max(map(len, docs))+3)):
        want, seen = by_length[length], set()
        count = index.count(*args, length, **opts)
        assert count == len(want), (details, length, count, len(want))
        for item in index.report(*args, length, **opts):
            if len(item) == 1:
                assert absent
                word = item
            else:
                if mask is None:
                    d = 0
                    a, i, j, b = item
                else:
                    a, d, i, j, b = item
                assert 0 <= d < len(docs) and 0 <= i <= j <= len(docs[d]), item
                word = (a,) + docs[d][i:j] + (b,)
            assert word in want and word not in seen, (details, length, item, word)
            seen.add(word)
        assert want == seen, (details, length, want-seen)
        stats['count_report_pairs'] += 1
        stats['descriptors'] += len(seen)


def trial(docs, flags, extra, rng, targets=None, many=False):
    inputs = []
    for doc, rev in zip(docs, flags, strict=True):
        alphabet = sorted(set(doc))
        rng.shuffle(alphabet)
        edges, code, rev = graph(doc, tuple(alphabet), rev)
        rows = [list(row) for row in edges]
        for row in rows:
            rng.shuffle(row)
        inputs.append((rows, code, rev))
    sigma = len(set().union(*docs)) + extra
    expected = defaultdict(set)
    for kind in (False, True):
        member = defaultdict(int)
        for i, t in enumerate(docs):
            for word in answers(t, sigma)[kind]:
                member[word] |= 1 << i
        for word, mask in member.items():
            expected[kind, mask].add(word)

    if not many:
        idx = separate.SeparateIndex(inputs, extra=extra)
        stats['SeparateIndex'] += 1
        for mask in range(1, 1 << len(docs)):
            for kind in (False, True):
                verify(idx, docs, expected[kind, mask], kind, mask)
    if targets is None:
        targets = range(1, len(docs)+1)
    for p in targets:
        mask = (1 << p)-1
        if not many or len(docs)-p <= 10:
            idx = prescribed.Prescribed(inputs, p, extra=extra)
            stats['Prescribed'] += 1
            for kind in (False, True):
                verify(idx, docs, expected[kind, mask], kind)
        for lengths in (None, (2, 4, 5, 5, 9, 17), ()):
            idx = selected.Selected(inputs, p, lengths)
            stats['Selected'] += 1
            words = expected[False, mask]
            if lengths is not None:
                words = {w for w in words if len(w) in lengths}
            verify(idx, docs, words, False, ebf_only=True)
    return expected


def run(raw, flags, extra, rng, targets=None, many=False, reflect=False):
    letters = sorted(set().union(*raw))
    docs = tuple(tuple(map(letters.index, t)) for t in raw)
    try:
        regular = trial(docs, flags, extra, rng, targets, many)
        if reflect:
            reverse = trial(tuple(t[::-1] for t in docs), tuple(not f for f in flags),
                            extra, rng, targets, many)
            assert {k: {w[::-1] for w in v} for k, v in regular.items()} == reverse
            stats['reversals'] += 1
    except Exception as error:
        error.add_note(repr((docs, flags, extra, targets, many, reflect)))
        raise


def mutations():
    """Each mutant must disagree on a query passed by its original."""
    tests = [
        (separate, separate.SeparateIndex, 'skip = c if m == mask else None',
         'skip = None', ((0, 1, 1, 1),), True),
        (prescribed, prescribed.Prescribed, 'elif f == inter:',
         'elif False:', ((0,), (0, 0)), True),
        (selected, selected.Selected, 'level[u] < floor',
         'level[u] <= floor', ((0, 1),), False),
    ]
    for module, target, original, changed, docs, kind in tests:
        source = inspect.getsource(module)
        assert source.count(original) == 1
        namespace = {'__name__': module.__name__}
        exec(compile(source.replace(original, changed), '<mutation>', 'exec'), namespace)
        inputs = [graph(t, tuple(sorted(set(t))), False) for t in docs]
        sigma = len(set().union(*docs))
        want = answers(docs[0], sigma)[kind].copy()
        for doc in docs[1:]:
            want -= answers(doc, sigma)[kind]
        args = (inputs,) if module == separate else (inputs, 1)
        kwargs = dict(mask=1) if module == separate else {}
        kwargs['ebf_only'] = module == selected
        verify(target(*args), docs, want, kind, **kwargs)
        mutant = namespace[target.__name__](*args)
        try:
            verify(mutant, docs, want, kind, **kwargs)
        except AssertionError:
            pass
        else:
            raise AssertionError(('surviving mutant', original))
        print('detected', module.__name__, original, '=>', changed, docs)


def main():
    assert __debug__, 'run without optimization'
    rng = Random(SEED)
    print(sys.version.split()[0], 'seed', hex(SEED))
    mutations()
    stats.clear()
    for d, limit in ((2, 4), (3, 2)):
        words = [w for n in range(limit+1) for w in product(range(2), repeat=n)]
        for docs in product(words, repeat=d):
            for flags in product((False, True), repeat=d):
                run(docs, flags, 2, rng)
                stats['exhaustive_%d' % d] += 1
        print(dict(stats), flush=True)
    for _ in range(100):
        d, sigma = rng.randint(2, 6), rng.randint(1, 7)
        docs = [tuple(rng.choices(range(sigma), k=rng.randint(0, 45))) for _ in range(d)]
        run(docs, rng.choices((True, False), k=d), rng.randrange(5), rng,
            targets=(1, d), reflect=True)
        stats['random'] += 1
    # Long unary stretches, unequal periods, wide natural columns, and
    # opposite orientations for repeated positives. Last two use wide masks.
    family = [
        (['a'*64, 'a'*64, 'a'*40, 'b'+'a'*48], (1, 2, 3, 4)),
        (['aba'*25, 'aba'*25, 'ab'*36, 'aba'*9+'b'+'aba'*8], (1, 2, 3)),
        ([tuple(range(35))*2, tuple(range(35))*2, tuple(range(34))], (1, 2)),
        (['aabaaba']*2 + ['baaa', 'a', 'aaaa', 'b', '', 'abab', 'bb', 'baa', 'aa', 'ab'], (2,)),
        (['ababa']*70 + ['bb', 'aa'], (70,)),
        (['ababa'] + ['aa', 'bb']*35, (1,)),
    ]
    for docs, targets in family:
        run(docs, [bool(i % 2) for i in range(len(docs))], 3, rng, targets,
            many=len(docs) > 6, reflect=True)
        stats['families'] += 1
    print('PASS', dict(stats))


if __name__ == '__main__':
    main()
