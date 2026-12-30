if not __debug__:
    raise RuntimeError("Enable assertions")
from itertools import product, permutations
from functools import cmp_to_key
def bb(s):
    rows=[]
    while s:
        for i in range(len(s),0,-1):
            t=s[:i]
            if all(t<t[j:]+t[:j] for j in range(1,i)):break
        rows.extend(t[j:]+t[:j] for j in range(i))
        s=s[i:]
    rows.sort(key=cmp_to_key(lambda a,b: (a+b>b+a)-(a+b<b+a)))
    return ''.join(t[-1] for t in rows)
def tuples(g):
    L,M,N,P=sorted(g,reverse=True)
    for i,j,z in product(range(2), range(3), range(4)):
        v=(L-M-i,2*(M-N)+i-j,3*(N-P)+j-z,4*P+z)
        if min(v)>=0: yield v
n=mut=0
for g in product(range(8),repeat=4):
    if sum(g)>7:continue
    for A in range(g[-1],8-sum(g[:3])):
        s=A-g[-1]
        ok={(*u[:3],u[3]+s) for u in tuples(g)}
        for e in permutations('1234'):
            for p in '05':
                w=''.join(e[i]+p*g[i] for i in range(3))
                w=p*s+w+e[3]+p*g[3] if p=='5' else p*g[3]+w+e[3]+p*s
                out=bb(w)
                if p=='5':out=out[::-1]
                pos=[j for j,x in enumerate(out) if x!=p]
                gaps=tuple(y-x-1 for x,y in zip(pos,pos[1:]+[len(out)+pos[0]]))
                assert gaps in ok,(g,A,p,w,out,gaps,ok)
                if s and gaps not in {(u[0]+s,*u[1:]) for u in tuples(g)}:mut+=1
                n+=1
print(n,mut)
assert (n,mut)==(38016,20208)
