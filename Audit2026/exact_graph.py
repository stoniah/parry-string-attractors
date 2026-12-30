"""Audit dependencies by literal end sets, no graph builders imported."""
from itertools import product, combinations_with_replacement
from collections import defaultdict
import sys, random, inspect
from ExactLength import collection as C
from Transversals.compact import _Index
from Transversals.containment import _recover
rng=random.Random(30122026)
stats=defaultdict(int)
mut={}
for name,old,new in [('dropinherit',', after[v])',', None)'),('dropnext','g.minimum[u]+length-1','g.minimum[u]+length'),('wrongdepth','g.minimum[v]-1','g.depth[v]-1')]:
    temp={}
    assert old in inspect.getsource(_recover)
    exec(inspect.getsource(_recover).replace(old,new),temp)
    mut[name]=temp['_recover']
def trial(docs):
    ds=tuple(tuple(s) for s in docs)
    d=len(ds)
    alph=sorted(set().union(*map(set,ds)))
    sig=len(alph)
    marker=list(range(sig,sig+d+1))
    rng.shuffle(marker)
    s=(marker[0],)+sum((tuple(alph.index(a) for a in doc)+(marker[i+1],) for i,doc in enumerate(ds)),())
    rev=bool(rng.randrange(2))
    if rev:s=s[::-1]
    n=len(s)
    colors=[-1]*n
    p=0
    for j in (reversed(range(d)) if rev else range(d)):
        for _ in ds[j]:
            p+=1
            colors[p]=j
        p+=1
    ends=defaultdict(set)
    for i in range(n):
        for j in range(i+1,n+1): ends[s[i:j]].add(j)
    ends[()]=set(range(n+1))
    table=defaultdict(list)
    for word,z in ends.items(): table[tuple(sorted(z))].append(word)
    succ=lambda w:{s[j] for j in ends[w] if j<n}
    nodes=[sorted(ws,key=len) for ws in table.values() if len(succ(ws[0]))!=1]
    nodes.sort(key=lambda ws:len(ws[-1]))
    where={w:i for i,ws in enumerate(nodes) for w in ws}
    graph=[]
    for i,ws in enumerate(nodes):
        row=[]
        x=ws[-1]
        assert list(map(len,ws))==list(range(len(ws[0]),len(x)+1))
        for b in sorted(succ(x)):
            y=x+(b,)
            while y not in where:
                (c,)=succ(y)
                y+=(c,)
            row.append((b,where[y],len(y)-len(x)))
        rng.shuffle(row)
        graph.append(row)
    stats['graphs']+=1
    stats['edges']+=sum(map(len,graph))
    g=_Index(graph)
    actual=_recover(g)
    expected=[None]+[where[ws[0][1:]] for ws in nodes[1:-1]]+[None]
    assert actual==expected
    for name,f in list(mut.items()):
        try:ok=f(g)==expected
        except (KeyError,TypeError):ok=False
        if not ok:
            print('killed',name,'padded text',s,flush=True)
            del mut[name]
    lengths,ending=C._sink_documents(g,d,sig,rev)
    assert lengths==tuple(map(len,ds))
    for v,ws in enumerate(nodes[1:],1):
        assert g.depth[v]==len(ws[-1]) and g.minimum[v]==len(ws[0]) and g.initial[v]==ws[0][0]
        if v+1<len(nodes):assert nodes[expected[v]][-1]==ws[0][1:]
        partition=[]
        for u,b,t in g.inc[v]:
            for w in nodes[u]:
                j=len(w)+t
                assert ws[j-len(ws[0])][:len(w)+1]==w+(b,)
                partition.append(j)
                if v+1==len(nodes) and (u or b<sig):
                    assert 1<<colors[n-j]==ending[u,b]
        assert sorted(partition)==list(map(len,ws))
    stats['nodes']+=len(nodes)
    stats['internal']+=len(nodes)-2
for n in range(8):
    for w in product(range(2),repeat=n):
        for d in range(1,4):
            for cut in combinations_with_replacement(range(n+1),d-1):
                p=(0,)+cut+(n,)
                trial([w[i:j] for i,j in zip(p,p[1:])])
for _ in range(400):
    k=rng.randrange(1,7)
    trial([tuple(rng.randrange(k) for _ in range(rng.randrange(14))) for _ in range(rng.randrange(1,10))])
print(sys.version,dict(stats),'survivors',list(mut))

assert not mut
