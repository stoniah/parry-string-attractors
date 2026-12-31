"""Finite audit of slot_proof.py, using exposure.py for the direct side.

Each cut keeps the five inputs of B needed for both paths. This tests the
actual symbolic operations on restricted cells, not completeness of maps(),
the proof of interpolation, or the underlying BBWT oracle.
"""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import product
import sys
import islpy as isl
import exposure as d
import slot_proof as p

if not __debug__:
    raise SystemExit("Enable assertions")

counts, killed = Counter(), {}


def mutant(name, wrong, right, witness):
    if wrong != right:
        killed.setdefault(name, witness)


def point(xs):
    return isl.Set('{' + p.vec(xs) + '}')


@lru_cache(maxsize=8192)
def cell(u):
    s, x = p.encode(u)
    levels = sorted({0, *x})
    t, r = p.piece(s, tuple(levels.index(i) for i in x))
    r = r.intersect_domain(point(x))
    v, y = p.encode(d.B(u))
    assert t == v and r.range().is_equal(point(y)), u
    return (s, t), r


def check(z):
    counts['vertices'] += 1
    want = {label for label, y in d.slots(z) if d.exposed(y)}
    sig, x = p.encode(z)
    actual = set()
    for j in range(len(z)+1):
        counts['cuts'] += 1
        u = z[j:]+'a'+z[:j]
        w = d.marked(z, j)
        t, y = p.encode(w)
        # Each B edge on the two paths, including the inverse stages of S.
        b = defaultdict(list)
        for word in sorted({u, w, d.I(w), d.I(d.R(d.I(w))), d.I(d.R(d.B(w)))}):
            key, r = cell(word)
            b[key].append(r)
        b = {k: p.union(rs) for k, rs in b.items()}
        f = p.marked_graph(b)
        pair = point((*x, j))
        images = [(a, pair.apply(r)) for a, r in p.candidates(sig, f)]
        live = [(a, r) for a, r in images if not r.is_empty()]
        assert len(live) == 1 and live[0][0] == t and live[0][1].is_equal(point(y)), (z, j)
        e = defaultdict(lambda: isl.Set.empty(point(y).get_space()), p.exposed_marked(f))
        for op in 'IB':
            g = p.good(b, e, op)
            if t in g and not point(y).is_disjoint(g[t]):
                actual.add(op+str(j))
        mutant('right_shift', d.R(d.B(u)), w, (z,j))
        if j in (0, len(z)):
            mutant('swap_end_cuts', d.marked(z, len(z)-j), w, (z,j))
        a = d.S(w)
        mutant('cut_as_last_gap', a[0]!='b' or j==0, d.exposed(a), (z,j))
    assert actual == want, (z, actual ^ want)
    mutant('swap_IB', {('I' if k[0]=='B' else 'B')+k[1:] for k in actual}, want, z)
    if z.startswith('bb'):
        assert 'I2' in actual
    else:
        pos = [0]+[i for i,c in enumerate(z) if c!='b']
        chosen = []
        for k in p.RULES[sig].split():
            i = int(k[1])
            j = pos[i]+int(k[2:])
            cut = isl.Set('{'+p.vec(p.coords(len(x)+1))+': x'+str(len(x))+'='+p.cut_formula(k,len(x))+'}')
            assert point(x).add_dims(isl.dim_type.set,1).intersect(cut).is_equal(point((*x,j)))
            assert 0 <= j <= len(z)
            chosen.append(k[0]+str(j))
            if i:
                mutant('one_based_P', k[0]+str(j+1) in actual, k[0]+str(j) in actual, (z,k))
        assert set(chosen) & actual, (z, chosen)
        if len(chosen) == 3:
            mutant('omit_last_rule', bool(set(chosen[:-1]) & actual), True, z)
        counts['attempt_'+str(1+next(i for i,k in enumerate(chosen) if k in actual))] += 1
    return actual


def run():
    print(sys.version.split()[0], 'islpy', isl.__version__)
    for s in sorted(p.RULES):
        for inner in product(range(2),repeat=len(s)-1):
            check('b'+''.join(c+'b'*n for c,n in zip(s,(*inner,1))))
        if len(s)==3:
            for a,b,c in [(8,0,8),(3,11,3),(0,9,1),(4,5,7)]:
                check('b'+s[0]+'b'*a+s[1]+'b'*b+s[2]+'b'*c)
    # Ensure both three-entry rules need the third option on this corpus.
    for z in ('bdbbcbcb', 'bcbbdbbbdb'):
        check(z)
    assert counts['attempt_3'] >= 2
    for q,r in product(range(5,9),range(5,15)):
        got = check('bbcbd'+'b'*r+'d'+'b'*q)
        pred = {'I2'} | ({'I3'} if q%3==1 else set()) | ({'B'+str(r+2)} if r>=q+5 else set())
        assert got == pred, (r,q,got,pred)
        mutant('threshold_4',r>=q+4,'B'+str(r+2) in got,(r,q))
        mutant('threshold_6',r>=q+6,'B'+str(r+2) in got,(r,q))
        mutant('mod_r',r%3==1,'I3' in got,(r,q))
        mutant('offset_q',{'B'+str(q+2)} if r>=q+5 else set(),{k for k in got if k[0]=='B'},(r,q))
        counts['family_'+str(len(got))] += 1
    print(dict(counts), 'cell evaluations', cell.cache_info().misses)
    print('mutant witnesses', killed)
    assert len(killed)==10


if __name__ == '__main__':
    run()
