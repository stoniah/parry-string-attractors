"""Literal suffix languages against the actual code, including python -O."""
from itertools import product
from random import Random
from ExactLength.ebf_ov import compressed, instance, joined


def verify(blocks,w):
    edges,alphabet,_=compressed(blocks,w)
    k=len(alphabet)
    text=[k]
    for a,l in blocks:
        text.append(alphabet.index(a))
        text.extend(range(l))
    text.append(k+1)
    n=len(text)
    # Derive suffix automaton directly by partitioning residual suffix tails.
    states={}
    def branch(left):
        key=tuple(sorted(left))
        if key in states:return
        target={}
        states[key]=target
        if key==((),):return
        for c in set(t[0] for t in key):
            nxt=[t[1:] for t in key if t[0]==c]
            width=1
            while nxt[0] and len(set(t[0] for t in nxt))==1:
                nxt=[t[1:] for t in nxt]
                width+=1
            target[c]=(tuple(sorted(nxt)),width)
            branch(nxt)
    suffixes=tuple(sorted(tuple(text[i:]) for i in range(n)))
    branch(suffixes)
    if len(edges)!=len(states): raise ValueError(blocks,w,len(edges),len(states))
    visited={}
    def walk(v,key):
        if v in visited:
            if key!=visited[v]:raise ValueError('unsound merge')
            return
        visited[v]=key
        if sorted(c for c,_,_ in edges[v])!=sorted(states[key]):raise ValueError('wrong initials')
        for c,u,d in edges[v]:
            kk,dd=states[key][c]
            if dd!=d or u<=v:raise ValueError('wrong label length or topology')
            walk(u,kk)
    walk(0,suffixes)
    if len(visited)!=len(states): raise ValueError('unreachable')
exhaustive=0
for w in range(1,4):
    for lens in product(range(w+1),repeat=2):
        for size in range(1,7):
            for letters in product(range(2),repeat=size):
                if max(lens[a] for a in letters)!=w:continue
                verify([(w+a,lens[a]) for a in letters],w)
                exhaustive+=1
rng=Random(311226)
for j in range(200):
    m=rng.randrange(1,5)
    d=rng.randrange(1,4)
    a,b=([rng.randrange(1<<d) for _ in range(m)] for _ in range(2))
    w,docs=instance(a,b,d)
    for doc in docs:verify(doc,w)
    verify(joined(docs),w)
print('exhaustive',exhaustive,'OV random 200, all local graphs and joint graph passed')
varied=0
for size in range(1,5):
    for blocks in product(product((4,5),range(4)),repeat=size):
        w=max(length for _,length in blocks)
        if w:
            verify(blocks,w)
            varied+=1
verify([(10**12,1),(10**12,0),(10**12+1,1)],1)
print("variable assignments",varied,"and one sparse external alphabet")
