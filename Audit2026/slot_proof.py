"""One marked edge at every length. Requires islpy==2026.2.2.

Run with assertions enabled. Here a is the marker, b the recurring minimum
and c,d,e the ordered letters of the high word that exceed b.
"""
from collections import defaultdict
from functools import reduce
from itertools import permutations, product
import argparse
import sys
import islpy as isl
from exposure import B

# Direction, reference (0 = start, i = just before the i-th exceptional
# symbol in z), and offset from that reference.
RULES = {
    'c': 'B02',
    'cc': 'B01', 'cd': 'B01', 'dc': 'I00',
    'ccc': 'B3-1',
    'ccd': 'B01', 'cdc': 'I32', 'dcc': 'B3-1 B03 I22',
    'cdd': 'B2-2 B3-1 B30', 'dcd': 'I32', 'ddc': 'B30',
    'cde': 'I32', 'ced': 'B3-1', 'dce': 'I30 B00',
    'dec': 'I32', 'ecd': 'B20', 'edc': 'B30',
}
TYPES = ('c', 'cc', 'cd', 'ccc', 'ccd', 'cdd', 'cde')


def decode(sig, gaps):
    assert len(gaps) == len(sig)+1
    return ''.join('b'*x+c for x, c in zip(gaps, sig+' '))[:-1]


def encode(w):
    gaps, sig = [0], ''
    for x in w:
        if x == 'b':
            gaps[-1] += 1
        else:
            sig += x
            gaps.append(0)
    return sig, tuple(gaps)


def vec(seq):
    return '[' + ','.join(map(str, seq)) + ']'


def coords(n):
    return ['x'+str(i) for i in range(n)]


def forms(sig):
    return sorted({''.join(w) for w in permutations(sig)})


def orders(n):
    for g in product(range(n+1), repeat=n):
        if set(g) | {0} == set(range(max(g)+1)):
            yield g


def piece(sig, g, transform=B):
    """Graph on one weak order in the original, linear gap coordinates."""
    x = coords(len(g))
    s, h0 = encode(transform(decode(sig, g)))
    predicates = []
    by = {0: '0'}
    for xi, level in zip(x, g):
        if level in by:
            predicates.append(xi+'='+by[level])
        else:
            by[level] = xi
    out = list(map(str, h0))
    for j in range(1, max(g)+1):
        gap = by[j]+'-'+by[j-1]
        predicates.append(by[j]+'>'+by[j-1])
        s1, h1 = encode(transform(decode(sig, [q+(q >= j) for q in g])))
        assert s == s1
        for i, (l, r) in enumerate(zip(h0, h1)):
            if r != l:
                out[i] += f'{r-l:+d}*({gap}-1)'
    return s, isl.Map('{'+vec(x)+'->'+vec(out)+': '+' and '.join(predicates)+'}')


def union(pieces):
    return reduce(lambda a, b: a.union(b), pieces).coalesce()


def maps(abc, transform=B):
    groups = defaultdict(list)
    for s in forms('a'+abc):
        for g in orders(len(s)+1):
            t, p = piece(s, g, transform)
            groups[s, t].append(p)
    raw = sum(map(len, groups.values()))
    expected = {1: 26, 2: 150, 3: 1082}
    assert raw == expected[len(abc)] * len(forms('a'+abc))
    result = {k: union(v) for k, v in groups.items()}
    print(abc, raw, 'cells,', len(result), 'label pairs', flush=True)
    return result


def shift(s):
    """Shift the first character to the end of B(U)."""
    x = coords(len(s)+1)
    for t, out, test in [(s, ['x0-1']+x[1:-1]+[x[-1]+'+1'], 'x0>0'),
                         (s[1:]+s[0], x[1:]+['0'], 'x0=0')]:
        yield t, isl.Map('{'+vec(x)+'->'+vec(out)+':'+test+'}')


def project(s):
    """Map U=DaC to the linear gaps of CD and the cut length |C|."""
    i = s.index('a')
    x = coords(len(s)+1)
    gaps = x[i+1:-1]+[x[-1]+'+x0']+x[1:i+1]
    cut = str(len(s)-i-1)+'+'+'+'.join(x[i+1:])
    return s[i+1:]+s[:i], isl.Map('{'+vec(x)+'->'+vec(gaps+[cut])+'}')


def marked_graph(b):
    groups = defaultdict(list)
    for (s, t), p in b.items():
        for u, r in shift(t):
            groups[s, u].append(p.apply_range(r))
    return {k: union(v) for k, v in groups.items()}


def exposed_marked(f):
    """All W with S(W) exposed, including words with zero b's by convention."""
    result = defaultdict(list)
    for (s, t), r in f.items():
        _, p = project(s)
        a = coords(len(s)+1)
        e = isl.Set('{'+vec(a)+': x0=0 or '+a[-2]+'=0}')
        result[t].append(e.apply(p.reverse()).apply(r))
    return {s: union(v) for s, v in result.items()}


def good(b, e, op):
    """W with S(op(W)) exposed. For I, take the B image of e."""
    groups = defaultdict(list)
    for (s, t), p in b.items():
        if op == 'I':
            groups[t].append(e[s].apply(p))
        else:
            assert op == 'B'
            groups[s].append(e[t].apply(p.reverse()))
    return {s: union(v) for s, v in groups.items()}


def cut_formula(k, n):
    i = int(k[1])
    offset = int(k[2:])
    if i == 0:
        return str(offset)
    assert 1 <= i < n
    return '+'.join(coords(i))+f'{i-1+offset:+d}'


def candidates(z, f):
    for (s, t), r in f.items():
        w, p = project(s)
        if w == z:
            yield t, p.reverse().apply_range(r)


def family(graph, g):
    def region(expr):
        return isl.Set('{[x0,x1,x2,x3,x4]: '+expr+'}')

    lower = region('x0=2 and x1=1 and x2>=5 and x3>=5')
    for op, condition in [('I', 'x4=2 or (x4=3 and x3%3=1)'),
                          ('B', 'x4=x2+2 and x2>=x3+5')]:
        valid = union(s.intersect_domain(lower).intersect_range(g[op][t]).domain()
                      for t, s in graph)
        want = lower.intersect(region(condition))
        assert want.is_equal(valid), (op, want.subtract(valid), valid.subtract(want))
        print('two-gap identity', op, flush=True)


def prove(z, graph, g):
    n = len(z)+1
    x = coords(n)
    # The leading double minimum has its own uniform proof.
    todo = isl.Set('{'+vec(x)+': '+','.join(x)+'>=0 and x0=1 and '+x[-1]+'>0}')
    for k in RULES[z].split():
        spec = isl.Set('{'+vec(coords(n+1))+': x'+str(n)+'='+cut_formula(k, n)+'}')
        part = todo.add_dims(isl.dim_type.set, 1).intersect(spec)
        for t, s in graph:
            p = s.intersect_domain(part)
            if p.is_empty():
                continue
            hit = p.intersect_range(g[k[0]][t]).domain().project_out(isl.dim_type.set, n, 1)
            todo = todo.subtract(hit).coalesce()
            if todo.is_empty():
                break
        if todo.is_empty():
            break
    assert todo.is_empty(), (z, todo.sample_point())
    print('covered', z, RULES[z], flush=True)


def solve(abc, transform=B):
    b = maps(abc, transform)
    f = marked_graph(b)
    e = exposed_marked(f)
    g = {op: good(b, e, op) for op in 'IB'}
    for z in forms(abc):
        graph = list(candidates(z, f))
        if z == 'cdd':
            family(graph, g)
        prove(z, graph, g)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    parser = argparse.ArgumentParser()
    parser.add_argument('types', nargs='*')
    args = parser.parse_args()
    print('Python', sys.version.split()[0], 'islpy', isl.__version__, isl.isl_version())
    assert set(RULES) == {z for s in TYPES for z in forms(s)}
    for abc in args.types or TYPES:
        if abc not in TYPES:
            parser.error('unknown content')
        solve(abc)
