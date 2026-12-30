"""Optional partition search. Example: python3 tile_search.py 4 3 (needs z3-solver)."""
from z3 import *
import sys
n,l=map(int,sys.argv[1:3])
N=1<<n
S=Solver()
def sub(a,b):
    return (a&~b)==0
R=[[Bool('r%d_%d'%(a,b)) if sub(a,b) else False for b in range(N)] for a in range(N)]
C=[[Bool('c%d_%d'%(a,b)) if sub(b,a) else False for b in range(N)] for a in range(N)]
for a in range(N):
    S.add(R[a][a],C[a][a])
    S.add(AtMost(*[x for x in R[a] if x is not False],l))
    S.add(AtMost(*[x for x in C[a] if x is not False],l))
    for b in range(N):
        if sub(a,b) and a!=b:
            S.add(PbEq([(And(R[a][j],C[b][j]),1) for j in range(N) if sub(a,j) and sub(j,b)],1))
S.set(timeout=70000)
res=S.check()
print(n,l,res,flush=True)
if res==sat:
    m=S.model()
    for a in range(N):print(a,*[[i for i,v in enumerate(W[a]) if v is not False and m.eval(v)] for W in (R,C)])
