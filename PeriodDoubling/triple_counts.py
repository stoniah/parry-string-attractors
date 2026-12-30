"""Finite parts of the proof in triples.md and independent finite tests.
Run with Python 3.11+ and assertions enabled. No third-party dependencies.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from factors import SEEDS, bit, factors, requirements, signatures
from triples import supports, third_choices, triple_count

START = (48, 8, 6, 44)
# Three times the coefficients of h*k^2, h*k, h, (-2)^k, 1.
COEFFS = ((18, 108, 132, 0, 6),
          (36, 192, 180, 8, 19),
          (36, 210, 228, 2, 22),
          (36, 234, 318, 14, 7))
WITNESS = ((6, 10), (4, 12), (6, 14), (10, 14))


def count(row, k):
    """Number of minimum triples with both flanks maximal. Rows indexed from 0."""
    a, b, c, e, f = COEFFS[row]
    n = 2**k*(a*k*k+b*k+c) + (-2)**k*e + f
    assert n % 3 == 0
    return n // 3


def core_lemma(w, left, right):
    """Verify interval containment for all required parent words of length >= 2.

    Each entry of left or right is the number of excluded endpoint letters
    of w, using -1 for an extra letter. Index 0 uses no padding, index 1
    uses the requested positive padding on that side.
    """
    padded = '0'+w+'0'
    occurs = {}
    core = set()
    for a, b in product(range(2), repeat=2):
        for i in range(left[a], len(w)-right[b]):
            for j in range(i+1, len(w)-right[b]):
                s = padded[i+1:j+2]
                if '0' not in s:
                    continue
                key = (s, a, b)
                occurs.setdefault(key, []).append((i, j))
                if i >= a and j < len(w)-b:
                    core.add(key)
    for v, intervals in occurs.items():
        if v in core:
            continue
        assert any(z[1] <= v[1] and z[2] <= v[2] and
                   all(any(i <= u <= t <= j for i, j in intervals)
                       for u, t in occurs[z]) for z in core), (w, left, right, v)


def top_cells(row):
    """Represent h >= 4 by h = 4. Positions are absolute sample quarters.
    Include all cells from the two outer blocks, even those outside the word.
    """
    p, w = START[row], SEEDS[row]
    c = len(w)
    start, stop = 4*(p-2), 4*(p+c+1)
    left, right = start+2, stop-2
    padded = '0'+w+'0'
    tests = {}
    for a, b in product((0, 2, 3), repeat=2):
        lo, hi = (left+a+3)//4, (right-b)//4
        for i in range(lo, hi+1):
            for j in range(i, hi+1):
                s = padded[i-p+1:j-p+2]
                if '0' not in s or (s == '0' and a == b == 0):
                    continue
                key = (s, a, b)
                tests.setdefault(key, set()).update(range(4*i-a, 4*j+b+1))
    # One bit per test. A triple must cover them all.
    sig = {i: 0 for i in range(start, stop)}
    for index, support in enumerate(tests.values()):
        for i in support:
            sig[i] |= 1 << index
    full = (1 << len(tests))-1
    result = []
    for i, j, l in combinations_with_replacement(sig, 3):
        if sig[i] | sig[j] | sig[l] == full:
            assert 4*p <= i < j < l <= 4*(p+c-1)
            result.append((i, j, l))
    return result


# A type (t,u) describes one mark. At a grid point t=0 use u=0,1,2
# for a zero in a triple, an isolated zero, or a one. In an open gap
# t=1,2,3 specifies below, at or above midpoint. u encodes 00,01,10.
def encode(x):
    q, t = divmod(x, 4)
    if t:
        return t, 2*bit(q)+bit(q+1)
    return 0, (2 if bit(q) else bit(q-1)*bit(q+1))


def refine(t, u):
    if t == 0:
        return [(0, 0 if u == 2 else 2)]
    if t == 2:
        return [(0, int(u == 0))]
    v = 2*int(u != 2) if t == 1 else int(u != 1)
    return [(g, v) for g in (1, 2, 3)]


def children(s):
    # Keep multiplicities when sorting. Coordinates remain distinguished.
    return [tuple(sorted(z)) for z in product(*(refine(*x) for x in s))]


def accepts(s, scale):
    if not any(u == 0 for t, u in s):
        return False
    if scale == 1 or any(t == 0 and u < 2 for t, u in s):
        return True
    return (scale >= 4 and any(t >= 2 and u != 1 for t, u in s)
            and any(t in (1, 2) and u != 2 for t, u in s))


def terminal(s):
    result = 0
    for z in children(s):
        if any(t in (1, 3) for t, u in z) or not accepts(z, 2):
            continue
        last, = children(z)
        result += int(accepts(last, 1))
    return result


def columns():
    """Compute E, TE, ..., T^6 E and prove a dependence on every state."""
    states = list(combinations_with_replacement(product(range(4), range(3)), 3))
    assert len(states) == 364
    edges = {s: [z for z in children(s) if accepts(z, 4)] for s in states}
    cols = [{s: terminal(s) for s in states}]
    for _ in range(6):
        cols.append({s: sum(cols[-1][z] for z in edges[s]) for s in states})
    # Coefficients in ascending degree for X(X-1)(X+2)(X-2)^3.
    coeff = [1]
    for root in (0, 1, -2, 2, 2, 2):
        coeff = [u-root*v for u, v in zip([0]+coeff, coeff+[0])]
    for s in states:
        assert sum(c*col[s] for c, col in zip(coeff, cols)) == 0
    return cols


# Six variables (constant, U, V, W, X, Y) as in the note.
MATRIX = ((1, 0, 0, 0, 0, 0),
          (1, 2, 0, 0, 0, 0),
          (2, 0, 0, 1, 0, 0),
          (1, 4, 4, 0, 0, 0),
          (1, 3, 2, 0, 0, 0),
          (4, 0, 0, 4, 4, 2))
INITIAL = ((254, 244, 88, 48, 16, 8),
           (433, 400, 144, 96, 32, 16),
           (482, 456, 168, 96, 32, 16),
           (585, 528, 160, 116, 32, 16))


def combine(pairs):
    return tuple(sum(c*t[i] for c, t in pairs) for i in range(6))


def reduced_basis(cols):
    # For states with recognized first two values, prove the assigned
    # coefficient row is preserved by the exact transition, symbolically.
    basis = {}
    for i, key in enumerate(((1, 1), (1, 3), (0, 3), (1, 5), (1, 4), (0, 12))):
        basis[key] = tuple(int(i == j) for j in range(6))
    basis[0, 0] = (0,)*6
    basis[0, 6] = (0, 0, 2, 0, 0, 0)
    rows = {s: basis[key] for s in cols[0] if (key := (cols[0][s], cols[1][s])) in basis}
    for s, row in rows.items():
        assert sum(row[i] for i in (0, 1, 3, 4)) == terminal(s)
        actual = combine([(1, rows[z]) for z in children(s) if accepts(z, 4)])
        assert actual == combine(list(zip(row, MATRIX)))
    assert len(rows) == 340
    return rows


def word(row, h):
    p, s = START[row], SEEDS[row]
    return ''.join(str(bit(i)) for i in range((p-2)*h+2, (p+len(s)+1)*h-1))


def proof():
    cols = columns()
    basis = reduced_basis(cols)
    tabs = [(i, i+j) for i in (-1, 0) for j in (0, 1)]
    for row, w in enumerate(SEEDS):
        p = START[row]
        assert w == w[::-1] == word(row, 1)
        assert bit(p-1) == bit(p+len(w)) == 0
        assert {v for v in factors(len(w)+2) if v[1:-1] == w} == {'0'+w+'0'}
        for left, right in product(tabs, repeat=2):
            core_lemma(w, left, right)
        cells = top_cells(row)
        initial = Counter(tuple(sorted(map(encode, z))) for z in cells)
        assert combine([(n, basis[s]) for s, n in initial.items()]) == INITIAL[row]
        for k, col in enumerate(cols, 2):
            assert sum(n*col[s] for s, n in initial.items()) == count(row, k)
        for k in (0, 1):
            assert triple_count(word(row, 2**k))[0] == count(row, k)

        # A triple lost when the first letter is removed. Check its
        # top cells, opposite bits, and the missed support in the parent.
        a, b = WITNESS[row]
        assert (4*p, 4*(p+a), 4*(p+b)+1) in cells
        assert bit(p) != bit(p+a)
        v = '000' if w[0] == '0' else '01'
        intervals = [(i, i+len(v)-1) for i in range(len(w)+2-len(v))
                     if (w+'0').startswith(v, i)]
        assert intervals and all(i >= 1 and not i <= a <= j and
                                 not i <= b < j for i, j in intervals)
        # With positive left padding h-2, an occurrence starting
        # one sample after b begins at b*h+2, beyond the last mark.
        small = word(row, 2)
        mask = (1 << 2) | (1 << (2+2*a)) | (1 << (3+2*b))
        assert all(mask & z for z in requirements(small, 0, 0))
        assert not all(mask & z for z in requirements(small, 1, 0))
        print('Row', row+1, 'top triples', len(cells), 'counts',
              [count(row, k) for k in range(9)])
    print('64 endpoint cases and all 364 vector coordinates verified')


def directly(w):
    # Sorted triples via all substring support masks, independent of the
    # scale decomposition. Coordinates start at zero in this test only.
    for i, j, choices in third_choices(w, supports(w)):
        while choices:
            low = choices & -choices
            yield i, j, low.bit_length()-1
            choices -= low


def quarter(m, d):
    q, r = divmod(m, d)
    t = 0 if r == 0 else 1 if 2*r < d else 2 if 2*r == d else 3
    return 4*q+t


def check_paths(row, h, triples):
    # Reconstruct a legal path for every directly found optimum.
    top = set(top_cells(row))
    first = (START[row]-2)*h+2
    for marks in triples:
        cells = tuple(quarter(first+i, h) for i in marks)
        assert cells in top
        types = tuple(map(encode, cells))
        d = h
        while d > 1:
            d //= 2
            nxt = tuple(encode(quarter(first+i, d)) for i in marks)
            assert all(y in refine(*x) for x, y in zip(types, nxt))
            assert accepts(nxt, d)
            types = nxt


def regression(max_k):
    cases = 0
    for row in range(4):
        for k in range(max_k+1):
            h = 2**k
            w = word(row, h)
            layers = {}
            for i, j in product(range(2*h-1), repeat=2):
                v = w[i:len(w)-j]
                got = {(a+i, b+i, c+i) for a, b, c in directly(v)}
                if k <= 2:
                    sig, target = signatures(v, 0, 0)
                    assert got == {(a+i, b+i, c+i) for a, b, c in combinations(range(len(v)), 3)
                                   if sig[a] | sig[b] | sig[c] == target}
                if i:
                    assert got <= layers[i-1, j]
                if j:
                    assert got <= layers[i, j-1]
                if i == j == 0:
                    assert len(got) == count(row, k)
                    if h >= 4:
                        check_paths(row, h, got)
                else:
                    assert 0 < len(got) < count(row, k)
                layers[i, j] = got
                cases += 1
    print('Direct triple sets and extension tests on', cases, 'distinct factors')


def compare_supports():
    def compare(w):
        result = []
        for r in sorted(requirements(w, 0, 0), key=int.bit_count):
            if not any((t & r) == t for t in result):
                result.append(r)
        assert set(result) == set(supports(w)), w

    for n in range(1, 11):
        for letters in product('01', repeat=n):
            compare(''.join(letters))
    for n in range(1, 65):
        for w in factors(n):
            compare(w)
    print('Compared minimal supports on all binary words through 10 and D factors through 64')


def large_counts():
    for row in range(4):
        for k in range(4, 8):
            w = word(row, 2**k)
            got, m = triple_count(w)
            assert got == count(row, k)
            print('Row', row+1, 'length', len(w), 'triples', got, 'supports', m)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser()
    parser.add_argument('--extended', action='store_true', help='check all trims through h=8')
    parser.add_argument('--large', action='store_true', help='direct counts on maximal flanks through h=128')
    args = parser.parse_args()
    proof()
    regression(3 if args.extended else 1)
    if args.extended:
        compare_supports()
    if args.large:
        large_counts()
