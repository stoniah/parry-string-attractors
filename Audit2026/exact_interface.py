"""Reproduce the two narrowly scoped interface objections."""
from itertools import product
from ExactLength.index import LengthIndex
from ExactLength.collection import CollectionIndex
symbols=(0,float('nan'),float('nan'))
ident={id(x):i for i,x in enumerate(symbols)}
def check(cls,v,rev,maw=True):
    s=tuple(symbols[i] for i in v)
    idx=cls(s,reverse=rev)
    got=[]
    for n in range(2,len(v)+2):
        got.extend((ident[id(a)],)+v[i:j]+(ident[id(b)],) for a,i,j,b in idx.report(n,absent=maw))
    fac={v[i:j] for i in range(len(v)) for j in range(i+1,len(v)+1)}
    want={p+(b,) for p in fac for b in set(v) if p+(b,) not in fac and (p+(b,))[1:] in fac}
    if not maw:
        want={w for w in fac if len(w)>=2
              and sum((a,)+w[1:-1] in fac for a in set(v))>=2
              and sum(w[1:-1]+(b,) in fac for b in set(v))>=2}
    return sorted(got)==sorted(want)
cases=bad=ebfbad=0
for n in range(8):
    for v in product(range(3),repeat=n):
        for rev in (False,True):
            cases+=1
            bad+=not check(LengthIndex,v,rev)
            ebfbad+=not check(LengthIndex,v,rev,False)
print("identity alphabet",cases,"MAW discrepancies",bad,"EBF discrepancies",ebfbad)
if "--original" in __import__("sys").argv:
    assert (bad,ebfbad)==(6280,2892)
else:
    assert bad==ebfbad==0
e=[[(1,3,5),(0,2,1),(2,3,1)],[(0,3,2),(2,3,1)],[(0,1,1),(2,3,1)],[]]
try:
    CollectionIndex(e,documents=1)
except (TypeError, ValueError) as exc:
    print('non-topological IDs',exc)
else:
    raise AssertionError
p=[0,2,1,3]
e2=[[(a,p[t],d) for a,t,d in e[v]] for v in p]
assert list(CollectionIndex(e2,documents=1).report(1))==[(0,0,2,0)]
print('topologically relabeled IDs recovered the unique four-letter MAW')
g=[[(0,1,2),(1,1,1)],[]]
assert list(CollectionIndex(g,documents=1,extra=1).report(1))==[(0,)]
print('first extra letter uses code 0, also used in the padded input graph')
