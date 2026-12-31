"""Brute-force all topological orderings. Deduplicate by BFS identity."""
if not __debug__:
    raise RuntimeError('Assertions must be enabled')

import itertools, sys, pathlib
from Transversals.shape_counts import shape_counts
print(sys.version)
def brute(n):
    if n==0: return [1]
    shapes=set()
    counts=[0]*(n+1)
    choices=[[(i,) for i in range(k)] + list(itertools.product(range(k),repeat=2)) for k in range(1,n+1)]
    for g in itertools.product(*choices):
        degree=[0]*(n+1)
        for slots in g:
            for dest in slots:
                degree[dest]+=1
        if not all(degree[1:n]): continue
        if any(len(s)==2 and s[0] and len(g[s[0]-1])==2 and degree[s[0]]==1 for s in g):continue
        queue=[n]
        key=[]
        for i in queue:
            s=g[i-1]
            for a in s:
                if a and a not in queue:queue.append(a)
            key.append(tuple(1+queue.index(x) if x else 0 for x in s))
        assert len(queue)==n
        key=tuple(key)
        if key not in shapes:
            shapes.add(key)
            counts[sum(len(s)==1 for s in g)]+=1
    return counts

N=6
exact=[brute(n) for n in range(N+1)]
print('coefficients',exact)
for u in range(-3,4):
    a=shape_counts(N,u)
    b=[sum(c*u**j for j,c in enumerate(v)) for v in exact]
    assert a==b,(a,b)
print('checked 7 distinct weight evaluations by size through degree 6')
orig=pathlib.Path('Transversals/shape_counts.py').read_text()
for a,b in [('s*value','value'),('prev[j-1]-cur','prev[j-1]+cur'),('weight*p*p*prev','0*prev'),('else -factor','else factor'),('p = m+1','p = m')]:
    assert a in orig
    namespace={'__name__':'mutant'}
    exec(orig.replace(a,b),namespace)
    for k in range(1,N+1):
        try: count=namespace['shape_counts'](k)[k]
        except ArithmeticError: count='nonintegral'
        if count!=sum(exact[k]):
            print(a,b,'caught at',k,count,'expected',sum(exact[k]))
            break
    else: raise AssertionError('escaped')
print('u=1',shape_counts(20))
