"""Audit the link argument for all possible continuation choices.
Run with python3 -B Audit2026/oc_links.py from the repository root.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from inspect import getsource
from Transversals.containment import _recover

def mutant(old,new):
    src=getsource(_recover)
    assert src.count(old)==1
    ns={}
    exec(src.replace(old,new),ns)
    return ns["_recover"]
mutants=[mutant(", after[v])",", 0)"), mutant("links[v] = active[g.minimum[v]-1]","links[v] = u"), mutant("g.minimum[v]-1]","g.minimum[v]]")]
from random import Random
from collections import Counter, defaultdict
from Transversals.containment import OccurrenceIndex
import sys
rng=Random(761147)
s=Counter()
witness={}

def canon(n,w=(),k=0):
    if n==0:
        yield w
        return
    for a in range(k+1):
        yield from canon(n-1,w+(a,),max(k,a+1))

def build(w):
    k=len(set(w))
    x=(k,)+w+(k+1,)
    N=len(x)
    # Group only explicit substrings by their literal sets of end positions.
    ends=defaultdict(set)
    for i in range(N):
        for j in range(i+1,N+1): ends[x[i:j]].add(j)
    ends[()]=set(range(N))
    letters=lambda E:{x[p] for p in E if p<N}
    classes=defaultdict(list)
    for pat,E in ends.items():
        if len(letters(E))!=1: classes[frozenset(E)].append(pat)
    E=sorted(classes,key=lambda e:(max(map(len,classes[e])),rng.random()))
    V=list(range(len(E)))
    loc={e:i for i,e in enumerate(E)}
    P=[min(classes[e],key=len) for e in E]
    S=[max(classes[e],key=len) for e in E]
    assert S[0]==() and S[-1]==x
    rows=[[] for v in V]
    for v in V:
        for b in letters(E[v]):
            pat=P[v]+(b,)
            while frozenset(ends[pat]) not in loc:
                c,=letters(ends[pat])
                pat+=(c,)
            z=loc[frozenset(ends[pat])]
            rows[v].append((b,z,len(pat)-len(P[v])))
        rng.shuffle(rows[v])
    q=[None]+[loc[frozenset(ends[p[1:]])] for p in P[1:-1]]+[None]
    return x, E, V, P, S, rows, q

def check(w):
    x, E, V, P, S, rows, q = build(w)
    index=OccurrenceIndex(rows)
    assert index.links==q
    for i,mut in enumerate(mutants):
        try: caught=mut(index.graph)!=q
        except (KeyError,TypeError): caught=True
        if caught:
            s['mutant'+str(i)]+=1
            witness.setdefault('mutant'+str(i),w)
    s['words']+=1
    s['edges']+=index.m
    # Enumerate ALL placements through the sink (one per literal end).
    # Get each next record by the actual path of the next suffix.
    for v in V[1:-1]:
        assert S[q[v]]==P[v][1:]
        s['internal']+=1
        records=set()
        for end in E[v]:
            s['placements']+=1
            prev,nextpos=end-len(P[v]),end-len(P[v])+1
            def walk(i):
                starts={0:i}
                u=0
                while u!=V[-1]:
                    (b,z,L),=[edge for edge in rows[u] if edge[0]==x[i]]
                    i+=L
                    starts[z]=i
                    u=z
                return starts
            left=walk(prev)
            right=walk(nextpos)
            assert left[v]==end
            # First Z after v that both paths reach at same text offset.
            path=list(left)
            common=[z for z in path[path.index(v)+1:] if left[z]==right.get(z)]
            z=common[0]
            r=list(right)[list(right).index(z)-1]
            records.add(r)
            h=path.index(z)-path.index(v)-1
            if h:
                s['inherited']+=1
                s['max_h']=max(h,s['max_h'])
            if r==0: s['source_records']+=1
            if q[v]!=r: s['strict']+=1
            assert S[r]==x[nextpos:right[r]]
            assert right[q[v]]==end and right[r]>=end and right[z]>end
            if h and q[v]!=0:
                witness.setdefault('replace inherited record by root',(w,v,h,r,q[v]))
            if r!=q[v]: witness.setdefault('use record as link',(w,v,h,r,q[v]))
            if h and q[v]!=r and q[v]!=0: witness.setdefault('inherited strict nonroot',(w,v,h,r,q[v]))
        if len(records)>1: s['multiple_records']+=1

if __name__=='__main__':
    print(sys.version)
    for n in range(9):
        for w in canon(n): check(w)
    print('canonical',dict(s),witness)
    for n in (16,24,32,49):
        for k in (1,2,3,7):
            check(tuple(i%k for i in range(n)))
            for _ in range(6):
                a=[rng.randrange(k) for _ in range(n)]
                d={b:i for i,b in enumerate(sorted(set(a)))}
                check(tuple(d[b] for b in a))
    print('all',dict(s),witness)
