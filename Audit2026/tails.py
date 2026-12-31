"""Independent continuation-language regressions for Transversals.compact._outside."""
from itertools import product
from random import Random
from collections import Counter
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from Transversals.compact import _Index

rng=Random(31122026)
stats=Counter()

def build(w):
    # Characterize states by their finite right language directly (no suffix trie).
    k=len(set(w))
    W=(k,)+w+(k+1,)
    follow={}
    for i in range(len(W)):
        for j in range(i,len(W)+1):
            follow.setdefault(W[i:j],set()).add(W[j:])
    states={frozenset(s) for s in follow.values()}
    def succ(s):
        return {c:frozenset(t[1:] for t in s if t and t[0]==c) for c in set(t[0] for t in s if t)}
    states=sorted(states,key=lambda s:max(map(len,s)),reverse=True)
    explicit=[s for s in states if len(succ(s))!=1]
    code={s:i for i,s in enumerate(explicit)}
    def loc(s):
        h=0
        while s not in code:
            s=next(iter(succ(s).values())); h+=1
        return code[s],h
    rows=[]
    for s in explicit:
        row=[]
        for c,r in succ(s).items():
            v,h=loc(r)
            row.append((c,v,h+1))
        rng.shuffle(row);rows.append(row)
    return W,rows,{s:loc(s) for s in states},follow

class Row(list):
    work=0
    def __iter__(self):
        for x in super().__iter__():
            Row.work+=1
            yield x

class Checked(_Index):
    def _char(self,i):
        self.pulls+=1
        return super()._char(i)

def run(w):
    W,edges,loc,follow=build(w)
    graph=[Row(row) for row in edges]
    ind=Checked(graph)
    ind.inc=[Row(row) for row in ind.inc]
    e=sum(map(len,edges))
    stats['words']+=1
    for A,a in loc.items():
        for B,b in loc.items():
            if not B<A:continue
            for skip in [None]+sorted({x[0] for x in A if x}):
                accept=[len(x) for x in A-B if x[0]!=skip]
                if not accept:continue
                Row.work=0;ind.pulls=0
                t=ind._outside(a,b,skip)
                assert t in accept,(w,A,B,a,b,skip,t)
                assert ind.pulls<=2 and Row.work<=5*e
                stats['outside']+=1
                stats['char_'+str(ind.pulls)]+=1
                stats['max_per_mille_e']=max(stats['max_per_mille_e'],1000*Row.work//e)
    for i in range(len(W)):
        for j in range(i+1,len(W)+1):
            Row.work=0
            c,r=ind._slice(i,j)
            for x,m in enumerate(c):
                assert m==W[i:j].count(x)
                assert ((i<=r[x]<j and W[r[x]]==x) if m else r[x]==-1)
            assert Row.work<=4*e
            stats['slice']+=1

if __name__=='__main__':
    print(sys.version)
    W,edges,loc,follow=build((0,1,0,1))
    A,B=[loc[frozenset(follow[x])] for x in [(0,),(0,1,0)]]
    print('contract',edges,A,B)
    assert _Index(edges)._outside(A,B,0)==4
    for n in range(10):
        for w in product(range(2),repeat=n):
            if w and min(w)!=0:continue
            run(w)
    for _ in range(50):
        w=list(range(4))+[rng.randrange(4) for _ in range(15)]
        rng.shuffle(w); run(tuple(w))
    print(stats)
