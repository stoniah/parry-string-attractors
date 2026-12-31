"""Brute-force universal coverage and extrema on restricted growth words."""
from random import Random
from itertools import product
from collections import Counter
import sys
rng=Random(601301)
def canonical(n,w='',k=0):
    if len(w)==n:
        yield w
        return
    for a in range(k+1):
        yield from canonical(n,w+chr(97+a),max(k,a+1))
def one_register(ext):
    seen={}
    for x,y,d,c in ext:
        if x!=y or d>c or seen.setdefault(x,d)!=d:
            return False
    return True
def every(ext):
    return all(x==y for x,y,_,_ in ext) and all(max(d for d,_ in g)==min(c for _,c in g) for g in groups(ext))
def groups(ext):
    grouped={}
    for x,y,d,c in ext:
        grouped.setdefault(x,[]).append((d,c))
    return list(grouped.values())
mutants={}
stats=Counter()
def check(w):
    n=len(w)
    f=Counter()
    cover={}
    for i in range(n):
        for j in range(i+1,n+1):
            t=w[i:j]
            f[t]+=1
            cover[t]=cover.get(t,0)|((1<<j)-(1<<i))
    masks=[cover[x] for x in set(w)]
    ok=all(any(m&b==m for m in masks) for b in cover.values())
    if n<=8:
        assert ok==all(all(sum(marks)&b for b in cover.values()) for marks in product(*[[1<<i for i,y in enumerate(w) if y==x] for x in set(w)]))
    rec=[(t[0],t[-1],f[t[:-1]]-c,c) for t,c in f.items() if len(t)>=2 and c<min(f[t[:-1]],f[t[1:]])]
    diag=all(x==y for x,y,_,_ in rec)
    gs=groups(rec)
    extrem=[(max(d for d,c in g),min(c for d,c in g)) for g in gs]
    assert ok==(diag and all(d<=c for d,c in extrem))==every(rec), (w,rec,ok)
    dup=rec+[r for r in rec for i in range(rng.randrange(4))]
    rng.shuffle(dup)
    assert every(dup)==ok==one_register(dup)==one_register(rec)
    tests={'drop-diag':all(d==c for d,c in extrem),'one-per-record':diag and all(d<=c and c%d==0 for x,y,d,c in rec),'flat-drop':diag and all(len(set(d for d,c in g))==1 for g in gs),'one-global':diag and (not rec or max(d for x,y,d,c in rec)<=min(c for x,y,d,c in rec)),'strict':diag and all(d<c for d,c in extrem)}
    for name,val in tests.items():
        if val!=ok: mutants.setdefault(name,(w,rec,ok))
    stats['words']+=1
    stats['accepted']+=ok
    stats['diagonal_failure']+=diag and not ok
    stats['recs']+=len(rec)
    stats['dup_recs']+=len(dup)
for n in range(11):
    for w in canonical(n): check(w)
print(sys.version, stats,mutants,flush=True)
for _ in range(500):
    n=rng.randrange(11,80)
    k=rng.randrange(1,9)
    check(''.join(chr(97+rng.randrange(k)) for _ in range(n)))
for u in ('','b','bb','bcb','bcbb'):
    for p,q in product(range(1,13),repeat=2): check(u+('a'+u)*p+'z'+u+('a'+u)*q)
print(stats,mutants)
