"""Expanded checks for the two hand routes, independent of the gap code."""
if not __debug__:
    raise RuntimeError("Enable assertions")
from itertools import permutations, combinations
import random,sys
def bwt(s):
    rows=[]
    n=len(s)
    i=0
    while i<n:
        j,k=i+1,i
        while j<n and s[k]<=s[j]:
            k=(i if s[k]<s[j] else k+1)
            j+=1
        period=j-k
        while i<=k:
            f=s[i:i+period]
            i+=period
            for z in range(period):
                r=f[z:]+f[:z]
                rows.append(((r*(2*n//period+1))[:2*n],r[-1]))
    return ''.join(c for _,c in sorted(rows))
def inverse(s):
    psi=sorted(range(len(s)),key=s.__getitem__)
    letters=''.join(sorted(s))
    seen=set()
    out=''
    for i in range(len(s)):
        if i not in seen:
            f=''
            while i not in seen:
                seen.add(i)
                f+=letters[i]
                i=psi[i]
            out=f+out
    assert bwt(out)==s
    return out
def gap(s,c):
    i=s.index(c)+1
    t=(s+s)[i:]
    return len(t)-len(t.lstrip('p'))
def cut(s,c,x):
    i=s.index(c)+1+x
    assert gap(s,c)>=x
    return s[i%len(s):]+s[:i%len(s)]
def gaps(s):
    return [gap(s,c) for c in 'abcd']
def triple(s):
    return any('p' not in (s+s)[i:i+3] for i in range(len(s)))
def reverse(s):
    steps=0
    while gaps(s).count(0)<3:
        gs=gaps(s)
        alt=(gs.count(0)==2 and not triple(s))
        choices=[]
        for c,h in zip('abcd',gs):
            if h:
                t=cut(s,c,h-1)
                block=t[1:].split('p')[0]
                if not alt or 'd' not in block:
                    choices.append((len(block),block,t))
        j,block,t=max(choices)
        s=inverse(t)
        assert all(gap(s,c)==0 for c in block)
        if alt: assert triple(s)
        steps+=1
        assert steps<=4
    return steps
def crossing(s):
    gs=gaps(s)
    A=max(gs)
    c='abcd'[gs.index(A)]
    assert min(gs)==0
    best=A
    last=None
    for x in range(A+1):
        res=bwt(cut(s,c,x))
        E=[i for i,y in enumerate(res) if y!='p']
        if last:
            assert all(0<=cur-old<=4-i for i,(cur,old) in enumerate(zip(E,last))), (s,x,E,last)
        last=E
        a,b,_,_=sorted(gaps(res),reverse=True)
        best=min(best,a-b)
    return best
def word(perm,gs): return ''.join(c+'p'*h for c,h in zip(perm,gs))
def parts(k):
    for i,j,z in combinations(range(k+3),3):
        yield (i,j-i-1,z-j-1,k+2-z)
hist=[0]*5
cross=0
print(sys.version,flush=True)
for k in range(13):
    for letters in permutations('bcd'):
        for gs in parts(k):
            s=word(('a',*letters),gs)
            hist[reverse(s)]+=1
            if min(gs)==0:
                crossing(s)
                cross+=1
print('k=0..12, reverse steps histogram',hist,'crossing monotonicity checks',cross,flush=True)
rng=random.Random(2775)
maxdiff=0
for rep in range(500):
    k=rng.randrange(41,151)
    i,j=sorted(rng.choices(range(k+1),k=2))
    gs=[0,i,j-i,k-j]
    rng.shuffle(gs)
    s=word(rng.sample('abcd',4),gs)
    reverse(s)
    best=crossing(s)
    assert best<=3,(s,best)
    maxdiff=max(maxdiff,best)
print('random k=41..150, 500 trials, largest best spread',maxdiff)
from fractions import Fraction as Q
def reduce(s,probe=False):
    def order(w):
        return sorted(((gap(w,c),c) for c in 'abcd'), reverse=True)
    def cost(w): return w.count('p')-max(gaps(w))
    def shorten(w,index,x):
        return bwt(cut(w,order(w)[index][1],x))
    def drop(w):
        return shorten(w,0,min(gaps(w)))
    def stage(w):
        (A,_),(b,_),(c,_),(d,_)=order(w)
        if d: return drop(w),1
        if b-c>=2 and c>=4:
            return drop(shorten(w,0,2)),2
        steps=0
        if c>=4:
            w=shorten(w,0,0)
            steps+=1
            prev=(w[-1] if w[-1]!='p' else w.rstrip('p')[-1])
            i=[x[1] for x in order(w)].index(prev)
        else:
            i=0
        w=shorten(w,i,7)
        steps+=1
        if min(gaps(w))<=2:
            prev=w.rstrip('p')[-1]
            i=[x[1] for x in order(w)].index(prev)
            w=shorten(w,i,4)
            steps+=1
        return drop(w),steps+1
    def exact_round(A,B):
        def f(x):
            a,b,g=sorted((abs(x-B),2*min(x,B),A-x),reverse=True)
            return a-b-2*min(2*(b-g),3*g)
        lo=Q(0)
        hi=next(x for x in sorted([Q(A,3),Q(A+B,2),Q(A-2*B),Q(A)]) if x>=0 and A-x==max(abs(x-B),2*min(x,B)))
        assert f(lo)>=0 and f(hi)<=0
        while round(lo)!=round(hi):
            x=(lo+hi)/2
            if hi-lo<1:
                x=Q(2*min(round(lo),round(hi))+1,2)
                return round(lo) if f(x)<=0 else round(hi)
            v=f(x)
            if v==0: return round(x)
            if v>0: lo=x
            else: hi=x
        return round(lo)
    if probe:
        out,n=stage(s)
        assert cost(out)<cost(s) and n<=4
        return n
    w=shorten(s,0,order(s)[1][0])
    for x in range(order(w)[0][0]+1):
        cand=shorten(w,0,x)
        if order(cand)[0][0]-order(cand)[1][0]<=3:
            w=cand
            break
    else: raise AssertionError
    w=shorten(w,2,order(w)[3][0])
    (A,_),(B,_),(c,_),(d,_)=order(w)
    assert c<=3 and d<=2
    w=shorten(w,0,max(c,exact_round(A,B)))
    w=shorten(w,0,(order(w)[0][0]+order(w)[1][0])//2)
    w=shorten(w,0,order(w)[1][0])
    assert cost(w)<=363
    mx=cost(w)
    cnt=6
    while cost(w)>30:
        out,n=stage(w)
        assert cost(out)<cost(w) and n<=4
        w=out
        cnt+=n
    return mx,cnt
rng=random.Random(2776)
pairs=[]
for i in range(200):
    k=rng.randrange(41,301)
    a,b,c=sorted(rng.choices(range(k+1),k=3))
    gs=[a,b-a,c-b,k-c]
    rng.shuffle(gs)
    s=word(rng.sample('abcd',4),gs)
    pairs.append(reduce(s))
print('200 random routes k=41..300, max H after 6, max calls',max(x for x,y in pairs),max(y for x,y in pairs))
stages=[0]*5
for g in [(16,16,15,0),(16,16,16,0),(16,15,15,1),(28,28,3,0),(29,29,2,0),(30,30,1,0),(31,31,0,0),(18,17,14,0),(27,27,4,0),(99,32,31,0),(90,40,4,0)]:
    for perm in permutations('abcd'):
        for gaps4 in sorted(set(permutations(g))):
            stages[reduce(word(perm,gaps4),True)]+=1
print('single reduction probes counted by number of calls',stages)
# Deliberate mutant. Change the start of the inverse input to the first
# exception, omitting the compulsory single p. Check the first gap failure.
def mutant():
    for k in range(2,7):
        for perm in permutations('bcd'):
            for gs in parts(k):
                if gs.count(0)>=3: continue
                s=word(('a',*perm),gs)
                for c,h in zip('abcd',gs):
                    if h:
                        t=cut(s,c,h)
                        block=t.split('p')[0]
                        v=inverse(t)
                        if any(gap(v,z)>0 for z in block):
                            return s,t,block,v
witness=mutant()
assert witness
print('mutant witness, source/cut/block/inverse',witness)
