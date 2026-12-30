"""Run from the root with PYTHONPATH=. See exact.md."""
import random
from itertools import product
from collections import defaultdict, Counter
from ExactLength import target, tiles
from ExactLength.collection import CollectionIndex
from ExactLength.index import _Ranges
from pathlib import Path
from ExactLength import index, collection
assert all(Path(mod.__file__).parent==Path("ExactLength").resolve() for mod in (target,tiles,index,collection))
rng=random.Random(231207)
stats=Counter()
costs=Counter()
original_keys=tiles.Tiles.keys
original_common=tiles.Tiles.common
def measure_keys(self,mask,*,column=False):
    costs['calls']+=1
    for k in original_keys(self,mask,column=column):
        costs['keys']+=1
        yield k
def measure_common(self,row,column):
    costs['common']+=1
    return original_common(self,row,column)
tiles.Tiles.keys=measure_keys
tiles.Tiles.common=measure_common
def masks():
    for r in range(10):
        bits=[1<<(i*3+1) for i in range(r)]
        values=[sum(b for i,b in enumerate(bits) if m>>i&1)|1 for m in range(1<<r)]
        t=tiles.Tiles(sum(bits))
        left=[list(t.keys(x)) for x in values]
        right=[list(t.keys(y,column=True)) for y in values]
        for l in left+right:
            assert len(set(l))==len(l)<=3**((r+3)//4)
        for x,l in zip(values,map(set,left)):
            for y,h in zip(values,right):
                common=l.intersection(h)
                assert len(common)==(x&y==1)
                if common: assert t.common(x,y) in common
                stats['pairs']+=1
def graph(w):
    # Minimize a suffix trie by bottom-up equality of outgoing letters and destinations.
    trie=[{}]
    for i in range(len(w)):
        v=0
        for a in w[i:]:
            if a not in trie[v]:
                trie[v][a]=len(trie);trie.append({})
            v=trie[v][a]
    states={}
    ids={}
    for v in reversed(range(len(trie))):
        key=tuple(sorted((b,ids[z]) for b,z in trie[v].items()))
        ids[v]=states.setdefault(key,len(states))
    out=list(states)
    order=[i for i in reversed(range(len(out))) if i==ids[0] or len(out[i])!=1]
    rank={v:i for i,v in enumerate(order)}
    ans=[]
    for v in order:
        row=[]
        for b,z in out[v]:
            length=1
            while z not in rank:
                z=out[z][0][1]
                length+=1
            row.append((b,rank[z],length))
        rng.shuffle(row)
        ans.append(row)
    return ans
def check(docs,exhaustive):
    # Literal factors and one-letter extensions over dense real and two extra letters.
    abc=sorted(set(sum(docs,())))
    docs=tuple(tuple(abc.index(a) for a in t) for t in docs)
    s=len(abc)
    expected=defaultdict(int)
    for j,t in enumerate(docs):
        factors={t[i:k] for i in range(len(t)+1) for k in range(i,len(t)+1)}
        for x in factors:
            for b in range(s+2):
                y=x+(b,)
                if y not in factors and y[1:] in factors:
                    expected[y]|=1<<j
    full=(1<<len(docs))-1
    targets=range(1,full+1) if exhaustive else sorted(set(expected.values())|{1,2,4,full,1<<(len(docs)-1),rng.randint(1,full)})
    w=(s,)+sum((t+(s+j+1,) for j,t in enumerate(docs)),())
    def spell(u):
        if len(u)==1:return u
        l,i,j,r=u
        assert 0<=i<=j<=len(w)-2
        return (l,)+w[1+i:1+j]+(r,)
    for rev in (False,True):
        g=graph(w[::-1] if rev else w)
        for p in targets:
            costs.clear()
            idx=CollectionIndex(g,documents=len(docs),reverse=rev,extra=2,target=p)
            e=sum(map(len,g))
            bound=3**((len(docs)-p.bit_count()+3)//4)
            costs['batches']=sum(len(seq) for d in idx.table.values() for seq in d.values())
            costs['floor_entries']=sum(len(pair[0]) for pair in idx.rows.values())
            assert costs['calls']<=5*e and costs['keys']<=5*e*bound and costs['common']<=e
            assert costs['batches']<=12*e*bound and costs['floor_entries']<=e*bound
            for k,v in costs.items():stats[k]+=v
            assert idx.lengths==tuple(map(len,docs))
            want={x for x,m in expected.items() if m==p}
            for n in [None]+list(range(max(map(len,docs))+3)):
                ref=Counter(x for x in want if n is None or len(x)==n)
                got=Counter(map(spell,idx.report(p,n)))
                assert got==ref and idx.count(p,n)==sum(ref.values()),(docs,rev,p,n,idx.count(p,n),sum(ref.values()),got-ref,ref-got)
                stats['queries']+=1
            for groups in idx.table.values():
                for length,batches in groups.items():
                    if length>1:
                        for _,batch in batches:
                            assert any(b!=batch.skip for b in batch.right[batch.lo:batch.hi])
                            assert next(idx._letters(batch.left),None) is not None
            stats['indices']+=1
    stats['collections']+=1
def delay():
    for n in range(1,8):
        for vals in product(range(3),repeat=n):
            rmq=_Ranges(vals)
            for i in range(n):
                for j in range(i+1,n+1):
                    for t in range(3):
                        got=[]; gap=0
                        for v in rmq._walk(i,j,t):
                            if v is None:
                                gap+=1;stats['max_skips']=max(stats['max_skips'],gap)
                            else:got.append(v);gap=0
                        assert sorted(got)==[k for k in range(i,j) if vals[k]<=t]
                        stats['walks']+=1
def families():
    words=[v for n in range(3) for v in product(range(2),repeat=n)]
    for n in range(1,4):
        for docs in product(words,repeat=n):yield docs, True
    for _ in range(140):
        d=rng.randint(6,13)
        s=rng.randint(2,5)
        yield tuple(tuple(rng.choices(range(s),k=rng.randrange(12))) for _ in range(d)), False
    for d in (6,10,14):
        yield ((0,1)*7,(1,0)*7)+((0,0,1)*5,)*(d-2),False
        yield tuple((0,)*i for i in range(d)),False
if __name__=='__main__':
    masks();print('masks',stats,flush=True)
    samples=list(families())
    for item in samples:check(*item)
    print('end-to-end',stats,flush=True)
    delay();print('delay',stats,flush=True)
    source=Path(target.__file__).read_text()
    for before in ('holes[w].append(rank[w, b])','balance[w] -= count','count, c)'):
        assert before in source
        exec(source.replace(before,'count, None)' if before.startswith('count') else 'pass'),target.__dict__)
        try:
            for item in samples[:399]+[(((0,0,1),(0,0,1,2)),True)]+samples[399:]: check(*item)
        except Exception as e: print('caught',before,type(e).__name__,str(e)[:160],flush=True)
        else:raise AssertionError(before)
