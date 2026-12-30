"""Black-box checks of the pinned DynamicBWT model or its working-tree repair.

No suffix handling, k-mer count, update planning, or verification routine is
imported from the target. The target module is loaded only as a test subject.
Run from the root of a full checkout, with assertions enabled.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
from subprocess import check_output
import sys
from types import ModuleType

PIN = '8b4ed35e61150421ddb1f35dd9f5d742b9e74452'
TARGET = 'DynamicBWT/index.py'
SEED = 374280


def subject(code):
    mod = ModuleType('_audit_subject')
    sys.modules[mod.__name__] = mod
    exec(compile(code, TARGET, 'exec'), mod.__dict__)
    return mod.Index


def words(sigma, n):
    for k in range(n+1):
        for a in product(sigma, repeat=k):
            yield ''.join(a)


def common(a, b):
    return next((i for i in range(min(len(a), len(b))) if a[i] != b[i]),
                min(len(a), len(b)))


def ordered(text):
    w = text+'$'
    return sorted(w[i:]+w[:i] for i in range(len(w)))


def expected(text):
    rows = ordered(text)
    out = ''.join(w[-1] for w in rows)
    tags = []
    for i, c in enumerate(out):
        j = out.rfind(c, 0, i)
        b = common(rows[i-1], rows[i]) if i and c != out[i-1] else -1
        g = common(rows[j], rows[i]) if 0 <= j < i-1 else -1
        tags.append((c, b, g))
    distinct = [len({text[i:i+l] for i in range(len(text)-l+1)})
                for l in range(1, len(text)+1)]
    maximum = max((Fraction(v, i+1) for i, v in enumerate(distinct)), default=Fraction(0))
    return tags, distinct, maximum


def check(t, text, pinned, stats):
    tags, d, value = expected(text)
    assert tags == [(r.label, r.boundary, r.gap) for r in t.rows], 'record'
    assert t.output == ''.join(x[0] for x in tags), 'BWT'
    assert t.runs == 1+sum(x[1] >= 0 for x in tags), 'runs'
    assert [t.distinct(i) for i in range(1, len(text)+3)] == d+[0, 0], 'counts'
    assert t.delta == value, 'delta'
    # Test the optimization oracle itself. The answer at the final slope
    # can survive errors in the ordinates at all other slopes.
    q = t.curve.scale
    for z in (0, q, 2*q, 5*q, -q, int(value*q)+q):
        scores = [q*((d[i-1] if i <= len(d) else len(d)+1-i)+i-1)-z*i
                  for i in range(1, t.limit+1)]
        got, i = t.curve.support(z)
        assert got == scores[i-1] == max(scores), 'support'
        stats['supports'] += 1
    if text:
        assert 1 <= t.witness <= len(text) and d[t.witness-1] == t.witness*value, 'witness'
    elif pinned:
        # Keep the original API flaw visible on every reproduction.
        assert t.witness == 1
        stats['empty_extended_witness'] += 1
    else:
        assert t.witness is None
        stats['empty_no_witness'] += 1
    stats['states'] += 1
    stats['lengths'] += len(text)+2


def edit(t, x, parts, depth, pinned, stats):
    y = ''.join(p if isinstance(p, str) else x[p[0]:p[1]] for p in parts)
    seq = list(t.output)
    old = {row: t.s.sa[i] for i, row in enumerate(t.rows)}
    erase, put = t.edit(parts, depth=depth)
    for i, c in erase:
        assert seq.pop(i) == c
    for i, c in put:
        seq.insert(i, c)
    assert ''.join(seq) == t.output
    stats['relabeled_sources'] += sum(old[row] != t.s.sa[i]
                                        for i, row in enumerate(t.rows) if row in old)
    check(t, y, pinned, stats)
    stats['edits'] += 1
    return y


def contexts(xs, stats):
    n = sum(map(len, xs))
    prev = n
    charges = Counter()
    for d in range(2*n+2):
        votes = defaultdict(Counter)
        keys = {}
        for j, s in enumerate(xs):
            for i, label in enumerate(s):
                u = ''.join(s[(i+1+t) % len(s)] for t in range(d))
                votes[u][label] += 1
                keys[j, i] = u
        # Tie breaking reverses from one depth to the next.
        modes = {u: max(sorted(t, reverse=bool(d % 2)), key=t.get) for u, t in votes.items()}
        errs = 0
        for (j, i), u in keys.items():
            if xs[j][i] != modes[u]:
                charges[j, (i+d) % len(xs[j])] += 1
                errs += 1
        assert errs <= prev
        assert max(charges.values(), default=0) <= n.bit_length()-1
        # Equivalent to 2*(d+1)*errs <= n log2(n), using integers only.
        assert 2**(2*(d+1)*errs) <= n**n
        prev = errs
        stats['context_depths'] += 1
    stats['partitions'] += 1


def all_contexts(limit, stats):
    for s in words('ab', limit):
        if not s:
            continue
        for mask in range(1 << (len(s)-1)):
            ends = [0]+[j for j in range(1, len(s)) if mask & (1 << (j-1))]+[len(s)]
            contexts([s[i:j] for i, j in zip(ends, ends[1:])], stats)
    for xs in (['abc', 'bca', 'bcabca', 'cab'], ['abc', 'acc', 'adc', 'aec'],
               ['aaaa', 'a', 'aa', 'aa', 'aaa'], ['abab', 'abab', 'ba', 'b', 'c']):
        contexts(xs, stats)


def adaptive(t, x, stats):
    rows = ordered(x)
    costs = []
    for d in range(1, len(rows)+2):
        groups = defaultdict(list)
        for i, row in enumerate(rows):
            groups[row[:d]].append(i)
        found = set(t.exceptions(d))
        for group in groups.values():
            votes = Counter(rows[i][-1] for i in group)
            kept = [rows[i][-1] for i in group if i not in found]
            assert len(set(kept)) == 1 and len(kept) == max(votes.values())
        costs.append(len(found))
    for k in (1, 2, 5):
        d, removed = t._plan(k)
        assert k*d+len(removed) <= 4*min(k*(i+1)+v for i, v in enumerate(costs))
        stats['plans'] += 1


def span(l, r):
    return [(l, r)] if l < r else []


def cases(x):
    n = len(x)
    for i in range(n+1):
        for c in 'ab':
            yield span(0, i)+[c]+span(i, n), 'insert'
            if i < n and x[i] != c:
                yield span(0, i)+[c]+span(i+1, n), 'substitute'
        if i < n:
            yield span(0, i)+span(i+1, n), 'delete'
    # Every block move is an adjacent swap of two nonempty intervals.
    for i in range(n):
        for j in range(i+1, n):
            for k in range(j+1, n+1):
                yield span(0, i)+[(j, k), (i, j)]+span(k, n), 'move'


def exhaustive(Index, extra, pinned, stats):
    for alphabet, limit in [('ab', 7 if extra else 5), ('abc', 4 if extra else 3)]:
        for x in words(alphabet, limit):
            start = Index(x, len(x)+1)
            check(start, x, pinned, stats)
            adaptive(start, x, stats)
            for i, (parts, name) in enumerate(cases(x)):
                idx = Index(x, len(x)+1)
                edit(idx, x, parts, (1, None, 2, 3)[i % 4], pinned, stats)
                stats[name] += 1
            q = expected(x)[1:]
            assert expected(x[::-1])[1:] == q
            assert expected(x.translate(str.maketrans('abc', 'ZYA')))[1:] == q
            assert expected(x+x)[2] >= q[1]
            stats['metamorphic'] += 3


def stress(Index, extra, pinned, stats):
    rng = Random(SEED)
    for start in ('a'*95, 'ab'*56, 'abacaba'*17, 'abc'*30+'ac'*12,
                  ''.join(rng.choices('abcdefg', k=150))):
        x = start
        t = Index(x, 200)
        for step in range(80 if extra else 18):
            n = len(x)
            ends = sorted({0, n, *(rng.randrange(n+1) for _ in range(7))})
            pieces = list(zip(ends, ends[1:]))
            if pieces and step % 3 == 2:
                pieces.pop(rng.randrange(len(pieces)))
            if step % 5 == 0:
                pieces = [(i, i+1) for i in range(n)]
            rng.shuffle(pieces)
            pieces.insert(rng.randrange(len(pieces)+1),
                          ''.join(rng.choices('abcdef', k=min(200-n, rng.randrange(1, 12)))))
            x = edit(t, x, pieces, rng.choice([None, 1, 2, 5, 23]), pinned, stats)
            stats['batches'] += 1
        edit(t, x, [], 1, pinned, stats)
        edit(t, '', [start], 1, pinned, stats)


def probe_check(limit, stats):
    # Test the reduction using comparisons of finite suffixes in the
    # temporary texts. No LCE, substring index or dynamic oracle assumed.
    for s in words('ab', limit):
        for j in range(1, len(s)):
            for i in range(j):
                for h in range(1, len(s)-j+1):
                    def less(letter):
                        tmp = s[:j+h]+letter+s[j+h:]+'$'
                        return tmp[i:] < tmp[j:]
                    assert (less('0') != less('z')) == (s[i:i+h] == s[j:j+h])
                    stats['probes'] += 1
                    stats['overlap'] += i+h > j


def mutations(src):
    changes = [
        ('missing-gap', 'if c in last:', 'if False and c in last:'),
        ('next-equal', 'self._touch(t)', 'pass'),
        ('adjacent', 'self._touch(i)\n        for t', 'pass\n        for t'),
        ('keep-exceptions', 'remove = set(self.exceptions(depth))', 'remove = set()'),
        ('wrong-moment', 'return val+self.scale*self.left.moment', 'return val-self.scale*self.left.moment'),
        ('low-resolution', '2*self.limit**2', '1'),
    ]
    for name, old, new in changes:
        assert src.count(old) == 1, name
        Index = subject(src.replace(old, new))
        for x in (['abbbaaabbbbbababa'] if name == 'low-resolution' else words('ab', 7)):
            try:
                if name == 'low-resolution':
                    parts = ['initial state']
                    check(Index(x, len(x)+1), x, True, Counter())
                    continue
                for parts, _ in cases(x):
                    edit(Index(x, len(x)+1), x, parts, 1, True, Counter())
            except AssertionError as failure:
                print(name, repr(x), parts, str(failure))
                break
        else:
            raise AssertionError('no failure: '+name)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--original', action='store_true')
    parser.add_argument('--extended', action='store_true')
    flags = parser.parse_args()
    pinned = check_output(['git', 'show', PIN+':'+TARGET], text=True)
    stats = Counter()
    Index = subject(pinned if flags.original else Path(TARGET).read_text())
    all_contexts(7 if flags.extended else 5, stats)
    probe_check(10 if flags.extended else 7, stats)
    exhaustive(Index, flags.extended, flags.original, stats)
    stress(Index, flags.extended, flags.original, stats)
    print('independent checks', dict(stats))
    mutations(pinned)


if __name__ == '__main__':
    main()
