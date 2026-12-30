"""31 Dec 2026 UTC+05. Independent rectangular refinement check.
Run python3 -B Audit2026/rectangular_check.py

Conditional on the monotone chain and O(d sqrt(K)) local size. At scale
d there are O(1+sqrt(K)/d) tiles because all their split parents meet a
single monotone chain. Without this hypothesis the following sum can fail.
V counts raw incidences, polylogs suppressed. Enumerate light products
when left degree <= d^(2-p), charging V d^(2-p) to right incidences.
Sort and coalesce signed events per heavy vector, omitting endpoints at d,
without clearing d slots per vector. Each inner index has <=2d nonzeros.
Next-fit capacities floor(d^p), 4d² mean every nonfinal batch charges at
least Ω(d²) raw incidences to width or to >2d² nonzeros. Thus O(1+V/d²)
batches. Local time Õ(d^r + V d^(r-2)), r=max(4-p,1+p+1/(4p)+δ).
Per scale Õ(sqrt(K) d^(r-1)+K d^(r-2)), geometric to Õ(K^(r/2)).
Balanced catalog tree and windows preserve this up to logs. DFS space
Õ(K) including sparse incidence storage, output and ancestors. Choose
rational p near (3+sqrt(7))/4 and sufficiently small fixed rational δ>0
for exponent (13-sqrt(7))/8+ε including logs. External theorem checked
at https://arxiv.org/pdf/2610.30054v1#page=31 Cor.4.17 and p.2, exact
tensor rank over Q. Fixed base b with integer b^p follows along powers of
the denominator's degree with arbitrarily small exponent slack.

Pad d to B=b^h. For each of R^(h-s) top paths, s=floor(2h/(1+p)),
rescan sparse entries and decode all B² outputs, using high digits as
coefficient addresses. Low dimensions use b^s by b^(ps) space. Since
R>=b^(1+p) by flattening, B²=O(R^s) with a base-dependent constant.
Ordinary DFS below s takes Õ(R^s) time with geometric peak space O(B²).
Top paths expand the tensor power by multilinearity. Clearing fixed
denominators yields ΔAB, giving Δ^h at the root. All partial sums are
polynomial in the global size since encoder and decoder growth per level
is constant, with only one scalar product on each path. Divide exactly
before adding each batch. This is an existence proof. No practical fast
rectangular implementation follows. Tests below use two 2x2 Strassen
products in a 2x4 by 4x2 identity with nontrivial scaling Δ=30.
"""
from random import Random
from itertools import product
from sys import version
print(version)
terms = [
 ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
 ((0,0,1,1),(1,0,0,0),(0,0,1,-1)),
 ((1,0,0,0),(0,1,0,-1),(0,1,0,1)),
 ((0,0,0,1),(-1,0,1,0),(1,0,1,0)),
 ((1,1,0,0),(0,0,0,1),(-1,1,0,0)),
 ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
 ((0,1,0,-1),(0,0,1,1),(1,0,0,0))]
ops=[]
for x,y,z in terms:
    for t in (0,1):
        a=[2*x[i*2+k%2] if k//2==t else 0 for i in range(2) for k in range(4)]
        b=[3*y[(k%2)*2+j] if k//2==t else 0 for k in range(4) for j in range(2)]
        ops.append((a,b,[5*v for v in z]))
def dense(a,b,s):
    if s==0:return [a[0]*b[0]]
    n=2**(s-1)
    m=n*n
    c=[0]*(4*m)
    for x,y,z in ops:
        aa=[sum(x[u*4+v]*a[(u*n+i)*4*m+v*m+k] for u,v in product(range(2), range(4)) if x[u*4+v]) for i,k in product(range(n),range(m))]
        bb=[sum(y[u*2+v]*b[(u*m+k)*2*n+v*n+j] for u,v in product(range(4),range(2)) if y[u*2+v]) for k,j in product(range(m),range(n))]
        cc=dense(aa,bb,s-1)
        for i,j in product(range(2*n),repeat=2):
            c[i*2*n+j]+=z[(i//n)*2+j//n]*cc[(i%n)*n+j%n]
    return c
def stream(A,B,h,mutate=False):
    s=2*h//3
    d,n=2**h,2**s
    C=[0]*(d*d)
    for path in product(ops,repeat=h-s):
        def coef(i,j,axis):
            u,v=[(2,4),(4,2),(2,2)][axis]
            f=1
            for t,op in enumerate(path):
                q=h-t-1
                w=op[axis][((i//u**q)%u)*v+(j//v**q)%v]
                f*=abs(w) if mutate and axis==2 else w
            return f
        a,b=[0]*n**3,[0]*n**3
        for i,k,v in A:a[(i%n)*n*n+k%(n*n)]+=v*coef(i,k,0)
        for k,j,v in B:b[(k%(n*n))*n+j%n]+=v*coef(k,j,1)
        c=dense(a,b,s)
        for i,j in product(range(d),repeat=2):
            C[i*d+j]+=coef(i,j,2)*c[(i%n)*n+j%n]
    return C
rng=Random(31120)
for h,reps in enumerate((2,12,10,3,1)):
    d=2**h
    detected=0
    for _ in range(reps):
        A=[(rng.randrange(d),rng.randrange(d*d),rng.randint(-11,11)) for _ in range(2*d*d)]
        B=[(rng.randrange(d*d),rng.randrange(d),rng.randint(-11,11)) for _ in range(2*d*d)]
        C=[0]*d**2
        for i,k,u in A:
            for l,j,v in B:
                if k==l:C[i*d+j]+=u*v*30**h
        assert stream(A,B,h)==C
        if h<=2:detected+=stream(A,B,h,True)!=C
    print('depth',h,'cases',reps,'mutant failures',detected if h<=2 else 'untested',flush=True)
    if 1<=h<=2:assert detected
