if not __debug__:
    raise RuntimeError("Enable assertions")
# Standalone attack on branch.md. Character-level BBWT oracle, no project imports.
from functools import lru_cache
import random,itertools,collections,sys
random.seed(2707841)
mutation=sys.argv[1] if __name__=="__main__" and len(sys.argv)>1 else None
assert mutation in (None,"slack","tie","vanish")
stats=collections.Counter()
def rot(w,i): return w[i:]+w[:i]
def cfl(w):
    # longest Lyndon prefix by directly checking rotations
    while w:
        for i in range(len(w),0,-1):
            t=w[:i]
            if all(t < rot(t,j) for j in range(1,i)): break
        yield t
        w=w[i:]
@lru_cache(None)
def bb(w):
    # compare periodic rows over length 2n
    rr=[]
    for f in cfl(w):
        for j in range(len(f)):
            t=rot(f,j)
            rr.append(((t*(2*len(w)//len(f)+1))[:2*len(w)], t[-1]))
    return ''.join(ch for key,ch in sorted(rr))
@lru_cache(None)
def inv(w):
    p=sorted(range(len(w)),key=w.__getitem__)
    seen=set(); v=[]
    for i in range(len(w)):
        if i not in seen:
            s=''
            while i not in seen:
                seen.add(i);i=p[i];s+=w[i]
            v.append(s)
    r=''.join(v[::-1])
    assert bb(r)==w
    return r
@lru_cache(None)
def decompose(w):
    ix=[i for i,x in enumerate(w) if x!='a']
    return ''.join(w[i] for i in ix), tuple(i-j-1 for i,j in zip(ix,[-1]+ix)),len(w)-1-ix[-1]
@lru_cache(None)
def tokens(w):
    x,g,u=decompose(w); q=len(g)
    raw=tuple(zip((-v for v in g),x))
    C=[];P=[]
    for f in cfl(raw):
        for i,(_,a) in enumerate(f):
            C.append((a,(rot(f,i+1)*(q*q))[:q*q],len(C)))
            P.append(f[i-1][1])
    o=sorted(range(q),key=lambda j:(-g[j],C[j]))
    e=[sum(g[s]>=g[j] and C[s]<C[j] for s in range(q)) for j in o]+[q]
    if mutation=="tie":e=[sum(g[s]>=g[j] and C[s][:2]<C[j][:2] for s in range(q)) for j in o]+[q]
    assert all(v<=i for i,v in enumerate(e))
    c=[b-a-1 for a,b in zip(e,e[1:])]
    return ''.join(P[i] for i in o),o,c
def add(a,b,z=0): return tuple(x+y+(z if not j else 0) for j,(x,y) in enumerate(itertools.zip_longest(a,b,fillvalue=0)))
def mul(a,n): return tuple(x*n for x in a)
def sub(a,b): return add(a,mul(b,-1))
def active(a): return any(a[1:])
def val(a,vs):return sum(x*y for x,y in zip(a,vs))
def cmp_signature(a):return tuple(sorted(set(a)).index(x) for x in a)
def path(m,z,pattern,policy,override=None):
    slack=[]
    def sig(a):
        b=[0]+sorted(a); slack.extend(y-x for x,y in zip(b,b[1:]));return cmp_signature(a)
    q=len(z); x=z; G=[(0,1)]+[(0,)]*(q-1); order=list(range(q)); vs=[1,m]; data=[]
    def var(y):
        v=(0,)*len(vs)+(1,);vs.append(y);return v
    def V(a):return val(a,vs)
    def J(G,o):
        return sum(active(sub(G[i], G[o[j+1]] if j+1<len(o) else (0,))) for j,i in enumerate(o))
    def S(G): return sum(map(active,G))
    for k,(op,(j,numer,denom)) in enumerate(zip(pattern,policy)):
        idx=rot(list(range(q)),j)
        g=[G[i] for i in idx]
        split=V(g[0])*numer//denom if override is None else override[len(vs)]
        assert 0<=split<=V(g[0])
        leading=var(split); u=sub(g[0],leading);g[0]=leading
        x=rot(x,j); w=''.join('a'*V(r)+a for r,a in zip(g,x))+'a'*V(u)
        data.append((j,x,sig([V(t) for t in g]+[V(u)])))
        if op=='B':
            # stable order of retained gaps; insert new leading piece BEFORE all tied retained entries
            o=sorted([0]+[(i-j)%q for i in order if i!=j],key=lambda i:-V(g[i]))
            y,actual,c=tokens(w)
            assert all(V(g[i])==V(g[h]) for i,h in zip(o,actual))
            if any(active(sub(g[i],g[h])) for i,h in zip(o,actual)):stats['expression_permuted']+=1
            L=[g[i] for i in o]+[(0,)]
            d=[add(mul(sub(a,b),i+1),(v,)) for i,(a,b,v) in enumerate(zip(L,L[1:],c))]
            G=[add(u,d[-1])]+d[:-1];x=y
            assert S(G)<=J(g,o)+1
            order=sorted(range(q),key=lambda i:(-V(G[i]),-i))
            out=bb(w)
            assert decompose(out)==(y,(V(u),)+tuple(map(V,d[:-1])),V(d[-1]))
        else:
            d=g[1:]+[u];u=g[0]
            out=inv(w); x,p,_=decompose(out); y,o,c=tokens(out)
            assert y==decompose(w)[0]
            data.append((x,sig(p)))
            L=(0,);G=[None]*q
            for i in reversed(range(q)):
                b=V(d[i])-c[i]
                assert b>=0 and b%(i+1)==0
                t=b//(i+1)
                L=add(L,var(t) if active(d[i]) and (mutation!="vanish" or V(d[i])>0) else (t,))
                G[o[i]]=L
            assert tuple(map(V,G))==p and V(u)==decompose(out)[2]
            G[0]=add(G[0],u)
            order=sorted([i for i in o if i!=0]+[0],key=lambda i:-V(G[i]))
            assert J(G,order)<=S(d)+2
        y,p,t=decompose(out); expected=[p[0]+t]+list(p[1:]); vv=[V(z) for z in G]
        assert y==x and vv==expected and sum(vv)==m
        assert all(0<=v<=m for v in vs)
        data.append((x,sig(vv),tuple(order)))
        stats['operations']+=1
    success=None
    if max(vv)==m:success=rot(x,vv.index(m))
    return (tuple(data),success),vs,G,slack
def run(z,pattern,pol):
    last={}
    for m in range(1,11):
        key,v,G,l=path(m,z,pattern,pol)
        if key in last:
            old,H,r=last[key]
            assert G==H
            h=m-old[1]
            if all(0<=b-a<=h for a,b in zip(old,v)) and (mutation=="slack" or all(a<=b for a,b in zip(r,l))):
                target=[b+7*(b-a) for a,b in zip(old,v)]
                k,u,H,_=path(target[1],z,pattern,pol,target)
                assert k==key and u==target and H==G, (z,pattern,pol,old,v,target,key,k,u,H,G)
                stats['extensions']+=1
                if key[1]:stats['suffix_extensions']+=1
        last[key]=v,G,l
        stats['samples']+=1
if __name__=="__main__":
    for q in range(1,7):
        for z in map(''.join,itertools.product('bc',repeat=q)):
            for pat in ('IBIB','BIBI','IBBIB','BBIBI'):
                for _ in range(2):
                    pol=[(random.randrange(q),random.randrange(5),4) for x in pat]
                    run(z,pat,pol)
        print(q,stats,flush=True)
