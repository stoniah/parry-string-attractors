"""Independent direct-factor audit, Python 3.10+."""
from itertools import product,groupby
from collections import Counter
import random,sys
def oracle(w):
    # Generate every distinct factor's union of occurrence intervals.
    coverage={}
    for i in range(len(w)):
        interval=0
        for j in range(i,len(w)):
            interval |= 1<<j
            v=w[i:j+1]
            coverage[v]=coverage.get(v,0)|interval
    letter=[[1<<i for i,x in enumerate(w) if x==a] for a in sorted(set(w))]
    constraints={mask for mask in coverage.values() if all(mask&sum(bits)!=sum(bits) for bits in letter)}
    return sum(all(t&m for m in constraints) for t in map(sum,product(*letter)))
def grammar(rows):
    # Strip all occurrences of globally least frequent letter, merging rows.
    while rows:
        counts=Counter(''.join(rows))
        x=min(counts,key=counts.get)
        containing={r for r in rows if x in r}
        if len(containing)>1:return False
        row=next(iter(containing)); pieces=row.split(x)
        if len(pieces)>2 and len(set(pieces))!=1:return False
        rows=[r for r in rows if x not in r]+[r for r in pieces if r]
    return True
def skeleton(w,omit=0):
    runs=[(x,len(list(g))) for x,g in groupby(w)]
    s=''.join(x for x,l in runs)
    lengths=dict(runs);f=Counter(s)
    if omit!=1 and not grammar([s]):return False
    if omit!=2 and any(lengths[x]!=l for x,l in runs):return False
    for x,y in zip(s,s[1:]):
        if omit!=3 and (lengths[x]>1 and f[y]>f[x] or lengths[y]>1 and f[x]>f[y]):return False
        if omit!=4 and lengths[x]>1 and lengths[y]>1:return False
    return True
def rgs(n,w='0',d=1):
    if len(w)==n: yield w
    else:
        for i in range(d+1): yield from rgs(n,w+str(i),max(i+1,d))
def canon(w):
    return w if w[0]=='0' else w.translate(str.maketrans('01','10'))
def predicted(n,eq):
    if not eq:
        h,r=divmod(n,3);P='001'*h
        if r==0:return 2*h*h-h-1,{P,canon(P[::-1])}
        if r==1:return 2*h*h-2,{P+'0',('0'+P[::-1]),canon('1'+P)}
        return 2*h*(h+1),{P+'00'}
    m=n//2;h=m//2
    if m==2:return 2,{'0110'}
    if m<6:return 2*m-1,{'0'*m+'1'*m}
    if m%2:return 2*h*h-2,{'0110'*h+'01'}
    return 2*h*(h-1),{'0011'*h,'0110'*h}
def verify(w):
    c=Counter(w);n=len(w);k=len(c);u=min(c.values());v=max(c.values())
    hits=oracle(w)
    total=1
    for f in c.values():total*=f
    period=len(set(w[:k]))==k and w[k:]==w[:-k]
    if not period and u>=2:
        assert 2*hits*u<=v*total or k==2 and hits*u*u<=(2*u-1)*total,(w,hits,c)
    assert grammar([w])==skeleton(w)==(hits==total),(w,hits)
    return hits,total
def tests(limit):
    print(sys.version)
    mutations={};rng=random.Random(920435)
    count=0
    for n in range(1,10):
        for w in rgs(n):
            hits,total=verify(w);count+=1
            if hits<total:
                for i in range(1,5):
                    if i not in mutations and skeleton(w,i):mutations[i]=w
    assert len(mutations)==4
    print('rgs',count,'deleting each run condition admits',mutations,flush=True)
    for i in range(1000):
        k=rng.randrange(2,6)
        w=''.join(str(rng.randrange(k)) for _ in range(rng.randrange(9,24)))
        h=verify(w)
        assert h==verify(w[::-1])==verify(''.join(str(k-1-int(x)) for x in w))
    print('random 1000 x 3',flush=True)
    for n in range(4,limit+1):
        res=[{},{}]
        for j in range(1,1<<(n-1)):
            w=f'{j:0{n}b}'
            h,_=verify(w)
            res[0].setdefault(h,set()).add(w)
            if w.count('0')*2==n:res[1].setdefault(h,set()).add(w)
        for eq in range(2):
            if eq and n%2 or not eq and n<8:continue
            val=sorted(res[eq])[-2]
            assert (val,res[eq][val])==predicted(n,eq),(eq,n,val,res[eq][val],predicted(n,eq))
        print('binary',n,2**(n-1)-1,flush=True)
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    tests(int(sys.argv[1]))
