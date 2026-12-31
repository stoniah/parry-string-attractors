"""Audit on literal factors. No project helpers in graph construction or oracle."""
from itertools import combinations
from collections import defaultdict, Counter
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from Transversals.centroid import BalancedMarks
from Transversals.deletions import Deletions

def data(w):
    n=len(w)
    k=len(set(w))
    t=(k,)+w+(k+1,)
    N=len(t)
    occ=defaultdict(list)
    for i in range(N):
        for j in range(i+1,N+1): occ[t[i:j]].append(j)
    reps={tuple(range(N)):()}
    for x,ends in occ.items():
        key=tuple(ends)
        if key not in reps or len(reps[key])>len(x): reps[key]=x
    succ={s:{t[e] for e in s if e<N} for s in reps}
    states=sorted((s for s in reps if len(succ[s])!=1),key=lambda s:(min(s),s))
    ids={s:i for i,s in enumerate(states)}
    edges=[[] for s in states]
    targets=set()
    for i,s in enumerate(states):
        for c in sorted(succ[s]):
            x=reps[s]+(c,)
            if c<k: targets.add(x)
            h=tuple(occ[x])
            d=1
            while h not in ids:
                h=tuple(e+1 for e in h)
                d+=1
            edges[i].append((c,ids[h],d))
            assert i<ids[h]
    def make(x,ends):
        L=len(x)
        return L,ends[0]-L-1,len(ends),frozenset(p for end in ends for p in range(end-L-1,end-1))
    records={x:make(x,y) for x,y in occ.items() if max(x)<k}
    return BalancedMarks(edges),records,targets

def canon(a):
    if a is None: return
    return (a.stop-a.start,a.start,a.copies,frozenset(a.marks))
def best(a): return min(a,default=None)
def powers(S,b):
    for i in range(min(len(S),b)+1):
        for X in combinations(S,i):
            yield frozenset(X)
def words(n,w=()):
    if len(w)==n: yield w
    else:
        for i in range(max(w,default=-1)+2):
            yield from words(n,w+(i,))
rng=Random(62013)
cnt=Counter()
def check(w,M,b,data,cls=Deletions):
    index,A,T=data
    D=cls(index,iter(M),b)
    for a in D.low:
        assert D.by_token[a.token] is a
        d=a.stop-a.start
        assert len(a.marks)==len(set(a.marks))==len(a.crossings)
        for p,start in zip(a.marks,a.crossings):
            assert 0<=start<=p<start+d<=len(w)
            assert w[start:start+d]==w[a.start:a.stop]
    S=frozenset(M)
    F={x:(l,i,f,U&S) for x,(l,i,f,U) in A.items()}
    assert sorted(map(canon,D.low))==sorted(F[x] for x in T if len(F[x][-1])<=b),'low'
    assert list(map(canon,D.profile))==[best(a for a in F.values() if len(a[-1])<=i) for i in range(b+1)],'profile'
    if b and D.profile[0] is None:
        Q={p:best(a for a in F.values() if a[-1]=={p}) for p in S}
        assert sorted(map(canon,D.essential()))==sorted(a for a in Q.values() if a),'essential'
        cnt['essential']+=1
    D.prepare()
    for R in powers(M,min(b,3 if len(w)>6 else b)):
        assert canon(D.after(R))==best(a for a in F.values() if a[-1]<=R),'after'
        cnt['queries']+=1
    cnt['builds']+=1

if __name__=='__main__':
    source=Path('Transversals/deletions.py').read_text()
    for old,new in [('d < size','d <= size'),('d+g.width[y]','d'),('cap = budget+1','cap = max(1,budget)'),('elif d < mark.best','elif d > mark.best')]:
        ns={}
        exec(source.replace(old,new),ns)
        try:
            for n in range(7):
                for w in words(n):
                    z=data(w)
                    for M in powers(range(n),n):
                        for b in range(3):check(w,list(M),b,z,ns['Deletions'])
        except (AssertionError,IndexError) as err: print('mutant killed',old,new,w,M,b,str(err))
        else: raise AssertionError(('survived',old,new))
    cnt.clear()
    for n in range(7):
        for w in words(n):
            z=data(w)
            cnt['words']+=1
            for M in powers(range(n),n):
                M=list(M)
                rng.shuffle(M)
                for b in sorted({0,1,2,len(M)}): check(w,M,b,z)
    print('exhaustive',cnt)
    cnt.clear()
    for n in [12,26,40]:
        for w in [(0,)*n,tuple(i%2 for i in range(n)),tuple(range(n))]+[tuple(rng.randrange(3) for _ in range(n)) for i in range(5)]:
            z=data(w)
            cnt['words']+=1
            for b in [1,2,4,8]:
                M=rng.sample(range(n),rng.randrange(n+1))
                check(w,M,b,z)
                check(w,M[::-1],b,z)
    print('larger',cnt)
