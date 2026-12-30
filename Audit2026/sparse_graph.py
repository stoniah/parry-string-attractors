"""Independent reference graph with literal periodic rows for all twelve types."""
from itertools import permutations, combinations_with_replacement
from functools import reduce
from operator import or_

if not __debug__:
    raise RuntimeError("Enable assertions")

def canonical(s):
    return min(s[i:]+s[:i] for i,c in enumerate(s) if c==min(s))
def B(s):
    roots=[]
    n=len(s)
    i=0
    while i<n:
        j,k=i+1,i
        while j<n and s[k]<=s[j]:
            k=k+1 if s[k]==s[j] else i
            j+=1
        w=j-k
        while i<=k:
            roots.append(s[i:i+w])
            i+=w
    return ''.join(t[-1] for t in sorted(((w[g:]+w[:g])*(1+2*n//len(w)) for w in roots for g in range(len(w)))))
def states(k,t):
    for x in set(permutations(t)):
        for y in combinations_with_replacement(range(k+1),len(t)-1):
            z=(0,)+y+(k,)
            yield canonical(''.join(c+'b'*(b-a) for c,a,b in zip(x,z,z[1:])))
def graph(k,t):
    T=sorted(set(states(k,t)))
    G={s:set(canonical(B(s[i:]+s[:i])) for i in range(len(s)))|{s} for s in T}
    return G
types=('ccc','aaa','ccd','aac','001','cdd','acc','011','cde','acd','01c','01a')
def diameter(k,t):
    g=graph(k,t)
    n=len(g)
    ids={s:i for i,s in enumerate(g)}
    adj=[{ids[u] for u in g[s]} for s in g]
    todo=[1<<i for i in range(n)]
    full=(1<<n)-1
    d=0
    while min(todo)!=full:
        todo=[reduce(or_,(todo[j] for j in ne)) for ne in adj]
        d+=1
        assert d<=4
    return n,d
cuts=pairs=0
for k in range(1,25):
    rows=[diameter(k,t) for t in types]
    cuts+=sum((k+3)*n for n,d in rows)
    pairs+=sum(n*n for n,d in rows)
    assert rows[-3][1]==max(d for n,d in rows)==(2 if k==1 else 4 if k in {21,22} else 3)
    print(k,[d for n,d in rows],cuts,pairs,flush=True)
assert (cuts, pairs) == (901032, 13169952)
