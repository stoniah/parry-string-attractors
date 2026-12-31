"""Direct support comparisons with the frozen flanks implementation."""
from bisect import bisect_left
from collections import defaultdict
from itertools import product
from random import Random
import flanks as f
seq = '0'
while len(seq)<2400:
    seq=''.join('01' if c=='0' else '00' for c in seq)
rng=Random(31129)
orig=f.bisect_right
for h in (1,2,4,8,16,32):
    checked=detected=fine=positions=0
    for i,(p,c) in enumerate([(48,17),(8,17),(6,21),(44,25)]):
        m,end=2*h-2,(c-1)*h
        start=p*h-m
        w=seq[start-1:start+end+2*m]
        assert len(w)==2*m+end+1
        if h<=2:
            supports=defaultdict(int)
            for l in range(len(w)):
                for r in range(l,len(w)):
                    supports[w[l:r+1]]|=(1<<(r+1))-(1<<l)
            assert all(any(v & ((1<<a)|(1<<b))==0 for v in supports.values())
                       for a,b in product(range(len(w)), repeat=2))
            if h==1:
                continue
            assert all(any(v & ((1<<a)|(1<<b)|(1<<e))==0 for v in supports.values())
                       for a,b,e in product(range(len(w)), repeat=3)
                       if a<b<e and (a<m or e>m+end))
        groups=defaultdict(list)
        for l in range(len(w)):
            for r in range(l,len(w)):
                s=w[l:r+1]
                word,pos,d=s,start+l,1
                while d<h and '1' in word:
                    word=word[pos%2::2].translate(str.maketrans('01','10'))
                    pos,d=(pos+1)//2,2*d
                span=(((1<<(r+1))-(1<<l))>>m)&((1<<(end+1))-1)
                groups[d,s].append((m-l,r-m-end,span))
        def minimal(vals):
            result=[]
            for v in sorted(vals,key=int.bit_count):
                if not any((t&v)==t for t in result):
                    result.append(v)
            return set(result)
        def actual(x,y):
            vals=defaultdict(set)
            for (d,s),group in groups.items():
                mask=None
                for a,b,v in group:
                    if a<=x and b<=y:
                        mask=(mask or 0)|v
                if mask is not None:
                    vals[d].add(mask)
            return {d:minimal(vs) for d,vs in vals.items()}
        def mark(d,a):
            q,r=divmod(a,d)
            q0=p*h//d
            ctx=tuple(map(int,seq[q-3:q+3]))
            t=max(v for v in f.cuts(d,x,y) if v<=r)
            return min(4,q-q0), min(4,q0+end//d-q), ctx, t
        def computed(x,y):
            pos,masks=f.top_tests(i,h,x,y)
            pos=[v-p*h for v in pos]+[end+1]
            return {sum((1<<b)-(1<<a) for j,(a,b) in enumerate(zip(pos,pos[1:])) if v>>j&1) for v in masks}
        runs=product(range(m+1),repeat=2) if h<=8 else (list(product((0,h-1,h,m),repeat=2))+[(rng.randrange(m+1),rng.randrange(m+1)) for _ in range(10)])
        for x,y in runs:
            expected=actual(x,y)
            assert computed(x,y)==expected[h],(h,i,x,y)
            checked+=1
            f.bisect_right=bisect_left
            detected += computed(x,y)!=expected[h]
            f.bisect_right=orig
            d=h
            marks=[mark(d,p*h+t) for t in range(end+1)]
            while d>1:
                d//=2
                step=f.Step(d,x,y)
                nxt=[mark(d,p*h+t) for t in range(end+1)]
                masks=[0]*len(step.tests)
                for t,(old,new) in enumerate(zip(marks,nxt)):
                    scores=[score for candidate,score in step.refine(old) if candidate==new]
                    assert len(scores)==1
                    bits=scores[0]
                    while bits:
                        mask=bits&-bits
                        masks[mask.bit_length()-1]|=1<<t
                        bits-=mask
                assert minimal(set(masks))==expected[d],(h,i,x,y,d)
                marks=nxt
                fine+=1
                positions+=end+1
    print(h,checked,detected,fine,positions,flush=True)
