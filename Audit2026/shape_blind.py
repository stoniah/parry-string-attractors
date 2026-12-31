if not __debug__:
    raise RuntimeError('Assertions must be enabled')

from collections import Counter
from itertools import product, permutations

def canonical(g):
    ids={0:0}; out=[]
    def visit(i):
        if i not in ids:
            out.append(tuple(map(visit,g[i-1])))
            ids[i]=len(out)
        return ids[i]
    visit(len(g))
    return tuple(out)
def allgraphs(k, g=(), roots=frozenset()):
    j=len(g)+1
    if j>k:
        indeg=Counter(i for row in g for i in row)
        if all(not (len(row)==2 and row[0] and len(g[row[0]-1])==2 and indeg[row[0]]==1) for row in g):
            yield canonical(g)
        return
    for arity in [1,2]:
        for row in product(range(j),repeat=arity):
            newroots=(roots.difference(row))|{j}
            if len(newroots)<=k-j+1: yield from allgraphs(k,g+(row,),newroots)

def polynomial(g):
    v=[Counter({():1})]; nr=0
    for row in g:
        if len(row)==1:
            v.append(Counter({m+(nr,):z for m,z in v[row[0]].items()}));nr+=1
        else:v.append(v[row[0]]+v[row[1]])
    return min(tuple(sorted((len(m),''.join(sorted(p[x] for x in m)),z) for m,z in v[-1].items())) for p in permutations('abcdef'[:nr]))
def asstr(poly):
    return '+'.join(('' if m and z==1 else str(z))+m for _,m,z in poly)
def accepted(w):
    masks=[0]*(max(w)+1)
    covers={}
    for i,x in enumerate(w):
        masks[x]|=1<<i
        for j in range(i+1,len(w)+1):
            t=w[i:j]
            covers[t]=covers.get(t,0)|((1<<j)-(1<<i))
    return all(any(m & c==m for m in masks) for c in covers.values())
def words(n,w=(0,)):
    if len(w)==n: yield w
    else:
        for i in range(max(w)+2):yield from words(n,w+(i,))
def tau(n):return sum(n%i==0 for i in range(1,n+1))
def binary(n):return 0 if n<2 else 1 if n==2 else tau(n+1)
def ternary(n):
    def D(z,j):return sum(z%i==0 for i in range(j,z))
    return 0 if n<3 else 1 if n==3 else 3+3*(n%2==0)+(n%3==2)+n-4+sum(binary((n+1)//d-1) for d in range(2,n+2) if (n+1)%d==0)+2*D(n,3)+2*D(n+1,4)
def counts(g,N,vals=(1,)):
    if not g:yield vals[-1];return
    first=g[0]
    opts=range(3*vals[first[0]],N+1,vals[first[0]]) if len(first)==1 else [sum(vals[x] for x in first)]
    for val in opts:
        if val<=N:yield from counts(g[1:],N,vals+(val,))
allcounts={}
for k in range(1,7):
    graphs=set(allgraphs(k)); print(k,len(graphs))
    allcounts[k]=Counter(v-1 for g in graphs for v in counts(g,301 if k<=3 else 11))
    if k==4:
        polynomials=Counter(asstr(polynomial(g)) for g in graphs)
        print(len(polynomials),sorted(polynomials.items()))
for n in range(1,301):
    assert allcounts[2][n]==binary(n) and allcounts[3][n]==ternary(n),n
for n in range(1,11):
    t=Counter(1+max(w) for w in words(n) if accepted(w));print(n,t)
    assert all(t[k]==allcounts[k][n] for k in allcounts)
