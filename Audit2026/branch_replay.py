if not __debug__:
    raise RuntimeError("Enable assertions")
from branch_check import bb,inv,rot,decompose
from itertools import product
from functools import lru_cache
from collections import Counter
T={'I':inv,'B':bb}
@lru_cache(None)
def circular(w):
    x,g,u=decompose(w); return x,(g[0]+u,)+g[1:]
@lru_cache(None)
def unpack(w,r):
    x,g=circular(w); q=len(g)
    j=sum(a!='a' for a in w[:r]) % q
    v=rot(w,r); h=decompose(v)[1][0]
    assert 0<=h<=g[j]
    # obtain linear word from abstract circle and cut; no offset info used
    u=rot(x,j); t=rot(g,j)
    y='a'*h+u[0]+''.join('a'*l+a for l,a in zip(t[1:],u[1:]))+'a'*(t[0]-h)
    assert y==v
    return j,h
@lru_cache(None)
def periodic(w):
    return any(rot(w,i)==w for i in range(1,len(w)))
def cases(w,pat,rs=(),ws=()):
    if not pat:
        yield rs,ws+(w,)
        return
    for r in range(len(w)):
        yield from cases(T[pat[0]](rot(w,r)),pat[1:],rs+(r,),ws+(w,))
@lru_cache(None)
def terminal(w,m):
    return next((r for r in range(len(w)) if rot(w,r).startswith('a'*m)),None)
def audit(z,m,pat,c):
    n=len(z)+m
    s=pat.index('II')+1 if 'II' in pat else len(pat)
    for rs,ws in cases('a'*m+z,pat):
        c['paths']+=1
        end=terminal(ws[-1],m)
        if end is None:continue
        c['successful']+=1
        if any(periodic(w) for w in ws): c['periodic_path']+=1
        rs=rs+(end,); v=rot(ws[-1],end)
        for i in range(s): unpack(ws[i],rs[i])
        for i in range(len(pat)-1,s-1,-1):
            shift=(-rs[i+1])%n
            unpack(v,shift)
            assert rot(v,shift)==ws[i+1]
            v=T['I' if pat[i]=='B' else 'B'](rot(v,shift))
            assert v==rot(ws[i],rs[i])
        j,h=unpack(ws[s],rs[s]);x,g=circular(ws[s])
        assert (rot(x,j),rot(g,j))==circular(v)
        if periodic(v): c['periodic_meeting']+=1
        if s<len(pat): c['with_right_half']+=1
c=Counter()
for q in range(1,4):
    for z in map(''.join,product('bc',repeat=q)):
        for pat in map(''.join,product('IB',repeat=4)):
            if pat=='IIBB':continue
            for m in range(1,4):audit(z,m,pat,c)
    print(q,c,flush=True)
