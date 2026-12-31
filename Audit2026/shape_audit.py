"""Independent finite audit of Transversals counting. No package calls in oracles."""
if not __debug__:
    raise RuntimeError('Assertions must be enabled')

import itertools as I, math, collections, re, pathlib
def enum(k, mutant=False):
    # Enumerate labelled topological orders, unique via root-to-child
    # shortest lexicographic addresses. No DFS postorder or library predicates.
    keys=set()
    rows=[[(a,) for a in range(-1,i)]+list(I.product(range(-1,i),repeat=2)) for i in range(k)]
    for g in I.product(*rows):
        refs=[0]*k
        for row in g:
            for a in set(row) if mutant else row:
                if a>=0:refs[a]+=1
        if 0 in refs[:-1]:continue
        if any(len(r)==2 and r[0]>=0 and len(g[r[0]])==2 and refs[r[0]]==1 for r in g):continue
        order=[k-1]
        for u in order:
            for a in g[u]:
                if a>=0 and a not in order:order.append(a)
        key=tuple(tuple(order.index(a) if a>=0 else -1 for a in g[u]) for u in order)
        if key not in keys:
            keys.add(key)
            yield g

def val(g,x):
    it=iter(x)
    a={-1:1}
    for i,r in enumerate(g):
        a[i]=a[r[0]]*next(it) if len(r)==1 else a[r[0]]+a[r[1]]
    return a[len(g)-1]

def cube(t,f):
    return min(tuple(f(tuple(x[i] for i in p)) for x in I.product((0,1), repeat=t))
               for p in I.permutations(range(t)))
def read_table():
    for line in pathlib.Path('Transversals/shapes.md').read_text().splitlines():
        if not re.match(r'^\| [0-4] \|',line):continue
        t=int(line[2])
        for form,m in re.findall(r'([+a-d0-9]+):(\d+)',line):
            terms=[]
            for term in form.split('+'):
                c,vs=re.fullmatch(r'(\d*)([a-d]*)',term).groups()
                assert len(set(vs))==len(vs)
                terms.append((int(c or 1),tuple(ord(v)-97 for v in vs)))
            def f(x, terms=terms):return sum(c*math.prod(x[i] for i in vs) for c,vs in terms)
            yield t,f,int(m)
def hist(t,f,limit,low=3):
    out=collections.Counter()
    def descend(prefix):
        if len(prefix)==t:
            N=f(prefix)
            if N<=limit:out[N]+=1
            return
        for v in I.count(low):
            if f(prefix+(v,)+(low,)*(t-len(prefix)-1))>limit:break
            descend(prefix+(v,))
    descend(())
    return out

if __name__=='__main__':
    import Transversals.shapes as S
    from Transversals.transversals import binary, ternary
    for k in range(1,7):
        total=sum(1 for _ in enum(k))
        assert total==sum(1 for _ in S.shapes(k))
        print(k,total,flush=True)
    for k,fun,limit in [(2,binary,1500),(3,ternary,700),(4,S.quaternary,250)]:
        out=collections.Counter()
        cubes=collections.Counter()
        for g in enum(k):
            t=sum(len(r)==1 for r in g)
            f=lambda x:val(g,x)
            out.update(hist(t,f,limit))
            cubes[cube(t,f)]+=1
        for N in range(1,limit+1):assert out[N]==fun(N-1)
        print('k, Nmax, distinct',k,limit,len(cubes))
    doc={cube(t,f):m for t,f,m in read_table()}
    assert len(doc)==44 and doc==cubes
    for (t,terms),m in S.table():
        def f(x):return sum(c*math.prod(x[ord(v)-97] for v in vs) for vs,c in terms)
        assert cubes[cube(t,f)]==m
        truth=hist(t,f,250)
        for N in range(1,251):assert truth[N]==S._solutions(t,terms,N)
    print('table and rows pass')
    assert all(S.quaternary(n)==v for n,v in [(10,57),(100,1001),(10**9,42082105993)])
    assert (len(list(enum(2))),len(list(enum(2,True))))==(7,6)
    print('mutating duplicate references: counts for k=2',len(list(enum(2))),len(list(enum(2,True))))
    for limit in range(0,100):
        mutant=2*sum(limit//b-2 for b in range(3,math.isqrt(limit)+1))
        if mutant!=S._hyperbola(limit):
            assert (limit,S._hyperbola(limit),mutant)==(9,1,2)
            print('omit square subtraction first limit, true, mutant',limit,S._hyperbola(limit),mutant);break
    else: raise AssertionError('mutant survived')

def rgs(n,w=(),k=0):
    if len(w)==n:
        yield w
        return
    for v in range(k+1):
        yield from rgs(n,w+(v,),max(k,v+1))

def direct(w):
    # Literal mark sets. Each uncovered gap contributes no requirement.
    symbols=sorted(set(w))
    positions=[[i for i,y in enumerate(w) if y==x] for x in symbols]
    spans=[(i,j,w[i:j]) for i in range(len(w)) for j in range(i+1,len(w)+1)]
    need={t for _,_,t in spans}
    for marks in I.product(*positions):
        hit=set()
        for i,j,t in spans:
            if any(i<=p<j for p in marks):hit.add(t)
        if hit!=need:return False
    return True

def covered(w):
    spans={}
    for i in range(len(w)):
        for j in range(i+1,len(w)+1):
            spans.setdefault(w[i:j],set()).update(range(i,j))
    return all(set(w)-{w[i] for i in range(len(w)) if i not in s} for s in spans.values())

def leading(k,n):
    # Materialize run lengths and separators directly, merge renamings.
    q=(k+1)//2
    chunks=[[(i,)*l for l in range(2,n+1)] for i in range(q)]
    words=set()
    for target in (range(q) if k%2==0 else [-1]):
        menus=chunks[:]
        if target!=-1:
            menus[target]=[]
            for l in range(2,n+1):
                for p in range(2,n+1):
                    a=(target,)*l
                    if l+(l+1)*p>n:break
                    menus[target].append(a+((2*q,)+a)*p)
        def walk(i,w):
            if i==q:
                if len(w)==n:
                    assert covered(w)
                    labels={}
                    key=tuple(labels.setdefault(x,len(labels)) for x in w)
                    assert key not in words
                    words.add(key)
                return
            for z in menus[i]:
                v=w+((q+i,) if i else ())+z
                if len(v)+3*(q-i-1)<=n:walk(i+1,v)
        walk(0,())
    expected=(math.comb(n-2*q,q-1) if n>=3*q-1 else 0) if k%2 else q*sum(
        math.comb(n-u*v-2*q+2,q-2) for u in range(3,n+1) for v in range(3,n+1)
        if n-u*v-2*q+2>=q-2)
    assert len(words)==expected
    return len(words)

if __name__=='__main__':
    print('empty word, direct, zero-alphabet histogram',direct(()),S.counts(0,0)[0])
    words=0
    for n in range(1,10):
        histo=collections.Counter()
        for w in rgs(n):
            words+=1
            if direct(w):histo[len(set(w))]+=1
        for k,fun in [(2,binary),(3,ternary),(4,S.quaternary)]:
            assert histo[k]==fun(n)
    print('direct literal transversal RGS words',words)
    print('leading family words k,nmax,total')
    for k,nmax in [(3,20),(4,30),(5,18),(6,21),(7,21),(8,21)]:
        print(k,nmax,sum(leading(k,n) for n in range(k,nmax+1)))
