"""Standalone tiny-instance adversarial oracle. Run with Python 3.11+, assertions on."""
import itertools as it, random, functools, platform
from collections import Counter, defaultdict
assert __debug__
seed=318062
rng=random.Random(seed)
counts=Counter()
mutants={}
def caught(key, example): mutants.setdefault(key,example)
def expand(Q):
    return tuple(a for c,k in Q for a in (c,*range(1,k+1)))
@functools.lru_cache(maxsize=256)
def ebfs(Q):
    # All real, two-sided occurrences. Also count witnesses with only one real endpoint.
    T=expand(Q)
    left,right=defaultdict(set),defaultdict(set)
    cells=set()
    for i in range(len(T)+1):
        for j in range(i,len(T)+1):
            X=T[i:j]
            if i: left[X].add(T[i-1])
            if j<len(T): right[X].add(T[j])
            if i and j<len(T): cells.add(T[i-1:j+1])
    return frozenset(C for C in cells if len(left[C[1:-1]])>1 and len(right[C[1:-1]])>1)
def case(A,B,d,m,Lmin=1,graphs=False,bad=False):
    n=len(A)
    g=(n+m-1)//m
    L=Lmin
    while m**L<g: L+=1
    w=m+1
    z,y,u,h,f=range(w+1,w+6)
    a=lambda i:w+6+i
    digit=lambda t,l:w+6+2*m+l*m+(t//m**(L-1-l))%m
    def tag(t): return tuple(digit(t,l) for l in range(L))
    def block(c,t,k): return ((c,0),)+tuple((x, k if l==L-1 else 0) for l,x in enumerate(tag(t)))
    rows=[(r%m,r//m,A[r%n]) for r in range(m*g)]
    def doc(cols,bit=0):
        R=sum((block(a(i),t,w) for i,t,x in rows if not bit or x&bit),())
        Z=sum((block(b,t,w) for t in range(g) for b in (z,y)),())
        S=sum((block(u,t,j) for t in range(g) for j,x in enumerate(cols,1) if not bit or x&bit),())
        return R+Z+((h,0),)+S+((f,0),)
    P=doc([0]*m)
    G=P[:P.index((h,0))+1]
    F=tuple((x+m if a(0)<=x<a(m) else x,k) for x,k in P)
    all_ans=set()
    oracle=lambda i,t,j:(a(i),)+tag(t)+tuple(range(1,j+2))
    for base in range(0,n,m):
        cols=B[base:base+m]
        cols=tuple(cols)+(cols[0],)*(m-len(cols))
        D=[doc(cols,1<<k) for k in range(d)]
        expected={oracle(i,t,j) for i,t,x in rows for j,b in enumerate(cols,1) if not x&b}
        actual=ebfs(P).difference(*map(ebfs,[G,F]+D))
        assert actual==expected,(A,B,m,base,actual^expected)
        assert all(L+3<=len(x)<=L+m+2 for x in actual)
        all_ans.update(actual)
        counts["batches"]+=1
        if bad:
            for name,guards in [('drop G1',[F]),('drop G2',[G])]:
                if ebfs(P).difference(*map(ebfs,guards+D))!=expected: caught(name,(A,B,m))
            if ebfs(P[:-1]).difference(*map(ebfs,[G,F]+D))!=expected: caught("drop f",(A,B,m))
            if ebfs(P).difference(*map(ebfs,[G,F]+[t[:-1] for t in D]))!=expected: caught("drop coordinate f",(A,B,m))
        if graphs:
            docs=[P,G,F]+D
            sep=lambda i:((w+7+2*m+L*m+i,0),)
            for i,Q in enumerate(docs):
                edges=graph(sep(i)+Q+sep(i+1),w)
                if i==0: assert edges>=g*m
            joint=sum((sep(i)+Q for i,Q in enumerate(docs)),())+sep(len(docs))
            assert graph(joint,w)>=g*m
    assert bool(all_ans)==any(x&b==0 for x in A for b in B)
    counts["instances"]+=1
    counts["max_digits"]=max(counts["max_digits"],L)
def graph(Q,w):
    # Validate manuscript construction by complete suffix languages. Deliberately slow.
    T=expand(Q)
    assert min(T)>=1 and max(k for _,k in Q)==w
    assert min(c for c,_ in Q)>w
    p=[0]
    for c,k in Q: p.append(p[-1]+1+k)
    s=len(Q)
    A=tuple((c,-k) for c,k in Q)
    order=sorted(range(s),key=lambda i:A[i:])
    assert order==sorted(range(s),key=lambda i:T[p[i]:])
    if order!=sorted(range(s),key=lambda i:Q[i:]): caught("ascending lengths",Q[:8])
    def lcp(i,j):
        d=0
        while Q[i+d]==Q[j+d]: d+=1
        b=p[i+d]-p[i]
        if Q[i+d][0]==Q[j+d][0]: b+=1+min(Q[i+d][1],Q[j+d][1])
        return b
    class State:
        def __init__(self): self.edges={}
    sink=State()
    def trie(V):
        root=State()
        # Construct by branching on adjacent LCP minima and expanding labels for checking.
        def fill(node,I,d):
            lo=0
            for r in range(1,len(I)+1):
                if r<len(I) and lcp(I[r-1],I[r])>d: continue
                J=I[lo:r]
                lo=r
                if len(J)==1: nd=len(T)-p[J[0]]; child=sink
                else:
                    nd=min(lcp(i,j) for i,j in zip(J,J[1:]))
                    assert nd>d
                    child=State()
                    fill(child,J,nd)
                lab=T[p[J[0]]+d:p[J[0]]+nd]
                assert lab and lab not in node.edges
                node.edges[lab]=child
        fill(root,V,0)
        return root
    root=trie(order)
    for k in range(w,0,-1):
        st=trie([i for i in order if i and Q[i-1][1]==k])
        if k<w: st.edges[k+1,]=nxt
        root.edges[k,]=st
        nxt=st
    keys={}
    @functools.lru_cache(None)
    def language(v):
        if v==sink: return frozenset([()])
        assert len({e[0] for e in v.edges})==len(v.edges)>0
        L=frozenset(e+x for e,u in v.edges.items() for x in language(u))
        if len(v.edges)>1:
            key=(len(L),min(map(len,L)))
            assert keys.setdefault(key,L)==L
        return L
    assert language(root)==frozenset(T[i:] for i in range(len(T)))
    E=sum(len({x[0] for x in L}) for L in keys.values())
    counts["graphs"]+=1
    counts["max_expanded"]=max(len(T),counts["max_expanded"])
    assert E<=10*(s+w)
    return E
if __name__=="__main__":
    print(platform.python_version(),seed,flush=True)
    for n,d,m in [(1,1,2),(2,2,2),(3,2,2),(3,2,3),(5,1,2)]:
        for i,v in enumerate(it.product(range(1<<d),repeat=2*n)):
            case(v[:n],v[n:],d,m,graphs=i%491==0,bad=True)
            counts["exhaustive"]+=1
    print(counts,mutants,flush=True)
    for i in range(80):
        n=rng.randrange(2,13)
        m=rng.randrange(2,min(6,n)+1)
        d=rng.randrange(1,6)
        A,B=[[rng.randrange(1<<d) for j in range(n)] for _ in range(2)]
        case(A,B,d,m,graphs=i<4)
        case(A[::-1],B[::-1],d,m,Lmin=2)
        case([x*2 for x in B],[x*2 for x in A],d+1,m)
    for n,m,d in [(9,2,1),(17,2,1),(6,3,3),(5,5,0)]:
        for x,y in it.product([0,2**d-1],repeat=2): case([x]*n,[y]*n,d,m)
    for sz in range(1,5):
        for V in it.product(it.product((4,5),range(4)),repeat=sz):
            w=max(k for _,k in V)
            if w: graph(((6,0),)+V+((7,0),),w); counts["tiny_skeletons"]+=1
    assert len(mutants)==5
    print(counts,mutants,ebfs.cache_info())
