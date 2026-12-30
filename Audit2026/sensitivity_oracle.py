"""Independent finite regression tests for the pinned sensitivity manuscripts.

Pass the path to the archive root. The optional target modules construct
instances or supply results. Expected values are computed below from words.
"""
from collections import Counter
from itertools import product, groupby
from pathlib import Path
from random import Random
import sys


def d(words, j):
    return len({w[i:i+j] for w in words for i in range(len(w)-j+1)}) if j else 0


def coeff(words, j):
    return d(words, j-1)-2*d(words, j)+d(words, j+1)


def changes(before, after):
    return {i: x for i in range(1, max(map(len, before+after))+2)
            if (x := coeff(after, i)-coeff(before, i))}


def linear(text, sentinel=False):
    w = text+'$'*sentinel
    return ''.join(t[-1] for t in sorted(w[i:]+w[:i] for i in range(len(w))))


def lcs(a, b):
    # Bit-parallel representation of the row increments in the LCS table.
    masks = {x: sum(1 << i for i, y in enumerate(b) if y == x) for x in set(b)}
    row = 0
    for x in a:
        union = masks.get(x, 0) | row
        row = union & ~(union-((row << 1) | 1))
    return row.bit_count()


def runs(w):
    return sum(1 for _ in groupby(w))


def decorated(w):
    w += '$'
    order = sorted(range(len(w)), key=lambda i: w[i:])
    out = []
    for r, i in enumerate(order):
        def common(j):
            k = 0
            while w[i+k] == w[j+k]:
                k += 1
            return k

        label = w[i-1]
        previous = [s for s in range(r) if w[order[s]-1] == label]
        left = common(order[r-1]) if r and w[order[r-1]-1] != label else -1
        back = common(order[previous[-1]]) if previous and previous[-1] < r-1 else -1
        out.append((label, left, back))
    return out


def replay(x, pieces, thresholds):
    y = ''.join(v if isinstance(v, str) else x[v[0]:v[1]] for v in pieces)
    a, b = decorated(x), decorated(y)
    remove, put = plan.script(x, pieces, thresholds, trace)
    assert len(remove)+len(put) >= len(a)+len(b)-2*lcs(a, b)
    for i in remove:
        a.pop(i)
    for i, row in put:
        a.insert(i, row)
    assert a == b, (x, y, pieces, thresholds)
    stats['scripts'] += 1


def cuts(text, l, c, r, index):
    locations = {}
    for i in range(l, r):
        for j in range(i+1, r+1):
            locations.setdefault(text[i:j], []).append((i, j))
    target = {(c-a[0][0], a[0][1]-c) for a in locations.values()
              if all(i < c < j for i, j in a)}
    for scale in [None, 1, r-l+1]:
        boxes = index.strips(l, c, r, scale)
        got = [(x, y) for a, b, d0, e in boxes
               for x in range(a+1, b+1) for y in range(d0+1, e+1)]
        assert len(set(got)) == len(got) and set(got) == target
        stats['cut queries'] += 1
    a, b = text[l:c], text[c:r]
    others = [text[:l], text[r:]]
    delta = changes([a, b]+others, [a+b]+others)
    assert corners.join_changes(a, b, others) == delta
    stats['joins'] += 1


def witnesses():
    for h, levels, bundles in [(4, 1, 1), (8, 1, 2), (4, 2, 1), (16, 1, 1)]:
        for pad in (0, 37):
            x, y, edits = bw.instance(h, levels, bundles, pad)
            assert all(w < w[i:] for w in (x, y) for i in range(1, len(w)))
            assert [i for i in range(len(x)) if x[i] != y[i]] == edits
            gains = []
            for sentinel in (False, True):
                a, b = linear(x, sentinel), linear(y, sentinel)
                diff = len(a)+len(b)-2*lcs(a, b)
                gains.append(runs(b)-runs(a))
                assert 0 < gains[-1] <= 2*diff
                stats['BW pairs'] += 1
            assert gains[0] == gains[1]
    for extra in (0, 7):
        w = corners.witness(3, 2800+extra)
        low, predicted = corners.predicted(3, len(w))
        for j in range(low, low+90):
            assert coeff([w], j) == predicted.get(j, 0)
            stats['static coefficients'] += 1


def regression():
    # Minimum h,d,f, guards 64, one record per helper, serial tags 1..5.
    def arm(v, serial):
        bits = ['0']*96
        bits[64+2*v] = '1'
        bits[90:] = ''.join(x+'0' for x in format(serial, '03b'))
        return ''.join(bits)

    def docs(first, pad, split):
        pairs = [(x, 3-x) for x in range(4)]
        pairs.insert(0 if first else 4, (3, 3))
        records = []
        for i, (x, y) in enumerate(pairs, 1):
            marker = '01|1100' if split and (x, y) == (3, 3) else '011100'
            records.append(arm(x, i)[::-1]+marker+arm(y, i))
        return ('0'*pad+'01111110'.join(['']+records+[''])).split('|')

    w, = docs(False, 0, False)
    for start in [628, 631]:
        core = w[start:start+140]
        assert [i for i in range(len(w)) if w.startswith(core, i)] == [start, start+206]
    assert [(w[i-1], w[i+140]) for i in (628, 834)] == [('0', '0'), ('1', '0')]
    for first in (False, True):
        for pad in (0, 33, 34, 35):
            x, y = docs(first, pad, True), docs(first, pad, False)
            assert coeff(x, 141) == int(first and pad == 34)
            assert coeff(y, 141) == -2
            stats['split orders'] += 1
    # Compile three single-line mutations in isolated module dictionaries.
    # No on-disk changes. Require wrong output, not merely a failed import.
    from types import ModuleType
    source = Path(plan.__file__).read_text()
    for change, replacement, kind in [
            ('bisect_right(self.at, r)', 'bisect_left(self.at, r)', 'projection'),
            ('gap = s.depth(last[c], r)', 'gap = -1', 'gap'),
            ('in candidates | deep if', 'in candidates if', 'deep')]:
        assert source.count(change) == 1
        trial = ModuleType('mutant')
        exec(compile(source.replace(change, replacement), '<mutant>', 'exec'), trial.__dict__)
        if kind == 'projection':
            assert trial.Projection([1, 2]).select(1) != plan.Projection([1, 2]).select(1) == 3
        else:
            x, parts, y = ('', ['aba'], 'aba') if kind == 'gap' else ('baa', [(0, 3), 'a'], 'baaa')
            remove, put = trial.script(x, parts, (1, 2))
            out = decorated(x)
            for i in remove:
                out.pop(i)
            for i, t in put:
                out.insert(i, t)
            assert out != decorated(y)
        stats['mutants caught'] += 1
    replay('baa', [(0, 3), 'a'], (1, 2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    root = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
    sys.path[:0] = [str(root), str(root/'DynamicBWT'), str(root/'BBWT/notes')]
    import batch_script as plan
    import bw_witness as bw
    import corners
    from DynamicBWT.cut_queries import CutQueries
    stats, trace = Counter(), Counter()
    rng = Random(231231)
    regression()
    witnesses()
    for alphabet, limit in [('ab', 7), ('abc', 5)]:
        for n in range(1, limit+1):
            for t in product(alphabet, repeat=n):
                w = ''.join(t)
                idx = CutQueries(w)
                for c in range(1, n):
                    cuts(w, 0, c, n, idx)
                    replay(w, [(c, n), (0, c)], (1, n+1))
                for i in range(n):
                    parts = ([(0, i)] if i else [])+['b' if w[i] == 'a' else 'a']
                    if i+1 < n:
                        parts.append((i+1, n))
                    replay(w, parts, (1, 3))
    for j in range(280):
        n = rng.randrange(8, 63)
        w = ''.join(rng.choices('aabc', k=n)) if j % 3 else ('aba'*n)[:n]
        l, c, r = sorted(rng.sample(range(n+1), 3))
        cuts(w, l, c, r, CutQueries(w))
        parts = [piece for piece in [(r, n), (l, c), 'ab', (0, l)] if piece[0] != piece[1]]
        for scale in [None, (1, 3), (2, n), (3, 4)]:
            replay(w, parts, scale)
    print(sys.version.split()[0], 'seed 231231', dict(stats), 'trace', dict(trace))
