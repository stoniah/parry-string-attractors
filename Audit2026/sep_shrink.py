"""Literal reconstruction checks and optimized Python regression. Run from repository root."""
from ExactLength.names import _blocks, _pairs, _cut, _flat, equal_names
from itertools import product,groupby
from random import Random
from collections import Counter
seed=602419
rng=Random(seed)
stats=Counter()

def expand(G):
    out=[]
    for row in G:
        out.append(tuple(a for x in row for a in ((x,) if x>=0 else out[~x])))
    return out

def lit(G):
    return sum(x>=0 for row in G for x in row)

def refs(G):
    return sum(x<0 for row in G for x in row)

def same(A,B):
    assert len(A)==len(B)
    d,e={},{}
    for a,b in zip(A,B):
        assert d.setdefault(a,b)==b and e.setdefault(b,a)==a

def test(G,ids):
    n=len(G)
    g=G+[[~i] for i in ids]
    orig=expand(g)[n:]
    same(orig, equal_names(G,ids))
    R,V=refs(g),len(g)
    stats['instances']+=1
    stats['outputs']+=len(ids)
    while True:
        A=lit(g)
        old=expand(g)[n:]
        oldpot=sum(map(len,old))-len(ids)
        for flat in (False,True):
            before=expand(g)[n:]
            g,sz=_blocks(g,n)
            T=lit(g)
            assert refs(g)<=R
            after=expand(g)[n:]
            ref=[[(x,len(list(j))) for x,j in groupby(w)] for w in before]
            assert list(map(len,ref))==list(map(len,after))
            same([x for row in ref for x in row],[x for row in after for x in row])
            if flat:
                edges=[[x,y] for row in g for x,y in zip(row,row[1:]) if x>=0 and y>=0]
                assert len(edges)>=T-R-V and all(x!=y for x,y in edges)
                assert T<=A+6*R
                if not edges:
                    stats['flat_skip']+=1
                    continue
                l,r=_flat(g)
                hit=sum(x in l and y in r for x,y in edges)
                assert 4*hit>=len(edges)
                stats['flat_hit']+=hit
            else:
                end,l,r=_cut(g,n)
                if end is not None:
                    assert after==[(x,) for x in end]
                    same(orig,end)
                    return
            stats['flat_pass' if flat else 'expanded_pass']+=1
            g=_pairs(g,n,sz,l,r)
            assert refs(g)<=R
            now=expand(g)[n:]
            expected=[]
            for w in after:
                k=0
                while k<len(w):
                    if k+1<len(w) and w[k] in l and w[k+1] in r:
                        expected.append((w[k],w[k+1]))
                        k+=2
                    else:
                        expected.append((w[k],))
                        k+=1
            same(expected,[x for w in now for x in w])
            if flat:
                assert lit(g)<=T+2*R-hit
        assert 4*lit(g)<=3*A+27*R+V
        assert 4*(sum(map(len,expand(g)[n:]))-len(ids))<=3*oldpot

for k in range(1,4):
    for base in product(range(2),repeat=k):
        for j in range(1,5):
            for row in product((-1,0,1),repeat=j):
                word=expand([base,row])[1]
                test([base,row,word],[0,1,2,1])
for _ in range(2000):
    G=[]
    for i in range(rng.randint(1,11)):
        G.append([rng.randrange(-i,4) for j in range(rng.randint(1,6))])
    G.append(expand(G)[-1])
    test(G,list(range(len(G)))+[0,len(G)-2])
print(seed,stats)

from pathlib import Path
src=Path('ExactLength/ebf_ov.py').read_text()
def build(code,opt):
    ns={}
    exec(compile(code,'<ebf_ov>', 'exec',optimize=opt),ns)
    return ns['compressed'],ns['instance'],ns['joined']
a,ins,join=build(src,0)
b,_,_=build(src,1)
c,_,_=build(src,2)
witness=([(1,1)],1)
assert a(*witness)==b(*witness)==c(*witness) and len(a(*witness)[0][0])==4
total=0
for m,dim in [(1,0),(1,1),(2,2),(3,1)]:
    for t in product(range(1<<dim),repeat=m*2):
        width,docs=ins(list(t[:m]),list(t[m:]),dim)
        for doc in docs+[join(docs)]:
            total+=1
            assert a(doc,width)==b(doc,width)==c(doc,width)
print('optimizer parity',total)

import inspect
muttext=inspect.getsource(_pairs).replace('parts[0] in right','parts[0] in left')
ns=dict(_pairs.__globals__)
exec(muttext,ns)
good=_pairs
_pairs=ns['_pairs']
try:
    test([[0,0,1],[~0,~0],[0,0,1,0,0,1]],[1,2])
except AssertionError:
    print('wrong pop side detected')
else:
    raise Exception('mutant survived')
finally:
    _pairs=good
