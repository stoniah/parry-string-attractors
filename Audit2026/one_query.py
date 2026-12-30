"""Verify the one-count construction by recomputing every group. Python 3."""
from itertools import product
from random import Random

def bits(x,w,top):
    return [top-(x>>i&1) for i in reversed(range(w))]
def code(A,B,q=1,mutate=None):
    k,h=len(A),len(B)
    w=(2*k+3).bit_length()
    v=(h*q-1).bit_length()
    blocks=[]
    for p,row in enumerate([*A,[0]*h,[1]*h,[1]*h,[0]*h,*zip(*B)]):
        side=int(p>=k+2)
        top=6-2*side
        trailer=2-side
        rank=(3*k+5 if side else k+1)-p
        zbits=[12]+bits(p,w,top)+[trailer]
        for z in range(h*q):
            zbits.extend([8-row[z//q],11]+bits(z,v,10)+bits(rank,w,top)
                     +([] if mutate=='repeat' else bits(z,v,top))+[trailer])
        blocks.append(''.join('0'*t+'1' for t in zbits))
    return blocks

def summary(chars):
    if not chars: return None
    return chars[0],chars[-1],sum(x!=y for x,y in zip(chars,chars[1:]))
def join(parts):
    out=None
    for p in parts:
        if p:
            if out is None: out=p
            else: out=(out[0],p[1],out[2]+p[2]+int(out[1]!=p[0]))
    return out

def groups(W,circular=False):
    """Independent literal rotation / suffix oracle grouped by d,c."""
    order=sorted(range(len(W)),key=(lambda i:W[i:]+W[:i]) if circular else (lambda i:W[i:]))
    assert order[0]==0
    assert all(W < W[i:] for i in range(1,len(W)))
    g={}
    last=None
    for i in order:
        e=W.index('1',i)
        d=e-i
        c=W.index('1',e+1)-e-1 if e+1<len(W) else 13
        key=(d,c) if d else (0,0)
        if key!=last and last is not None:
            assert key<last,(key,last)
        last=key
        g.setdefault(key,[]).append(int(W[i-1]))
    return {key:summary(bits) for key,bits in g.items()}
def formula(A,B,i,j,q,left,right):
    k,h=len(A),len(B)
    D=q*h
    w=(D-1).bit_length()
    b0=k+2-i
    b1=j+3
    total=b0+b1
    out={(0,0):(0,0,0),(1,13):(1,1,0),(1,12):(0,1,1),(2,12):(1,1,0)}
    for t in [7,8]:
        out[1,t]=(0,1,2*D-1)
        out[2,t]=(1,1,0)
    for d in range(1,9):
        x=int(d==8)
        out[d,11]=(x,x,0)
    left_rows=[*A,[0]*h,[1]*h]
    right_rows=[[1]*h,[0]*h,*zip(*B)]
    inner=0
    for region in [left_rows[i:],right_rows[:j+3]]:
        inner+=q*sum(a!=b for row,nxt in zip(region,region[1:]) for a,b in zip(row,nxt))
    out[7,11]=(1,1,inner+q*sum(x!=y for x,y in zip(A[i],list(zip(*B))[j])))
    for (d,c),v in left.items():
        if c in [2,5,6]: out[d,c]=v
    for (d,c),v in right.items():
        if c in [1,3,4]: out[d,c]=v
    for d in range(1,12):
        pieces={}
        for z in range(D):
            a=bits(z,w,10)
            for x in range(w):
                pred=a[x-1] if x else 11
                if pred>=d: pieces.setdefault(tuple(a[x:]),[]).append(int(pred==d))
        for c in [9,10]:
            parts=[]
            for key,vals in sorted(pieces.items(),reverse=True):
                if key[0]!=c: continue
                a,b,e=summary(vals)
                parts.append((a,b,e*total+(a!=b)*(total-1)))
            p=join(parts)
            if p: out[d,c]=p
    return out
def check(A,B,q=1,mutate=None,rot=False):
    blocks=code(A,B,q,mutate)
    k=len(A)
    left=[groups(''.join(blocks[i:k+5])) for i in range(k)]
    right=[groups(''.join(blocks[k-1:k+5+j])) for j in range(k)]
    for i in range(k):
        for j in range(k):
            W=''.join(blocks[i:k+5+j])
            actual=groups(W,rot)
            expected=formula(A,B,i,j,q,left[i],right[j])
            if actual==expected and not mutate:
                answer = 1+join([actual[v] for v in sorted(actual, reverse=True)])[2]
                # Cancel the injected cross term to expose the baseline.
                row, col = A[i], tuple(z[j] for z in B)
                base = answer-q*sum(x!=y for x,y in zip(row,col))
                for error in [1-q,q-1]:
                    got = (q*(sum(row)+sum(col))-(answer+error-base)+q)//(2*q)
                    assert got==sum(x*y for x,y in zip(row,col))
            if actual!=expected:
                ks=sorted(set(actual)|set(expected))
                return (i,j,[(key,actual.get(key),expected.get(key)) for key in ks if expected.get(key)!=actual.get(key)])
    return None

if __name__=='__main__':
    rng=Random(827136)
    count=0
    mutation=None
    for k,h in [(1,2),(1,3),(2,2),(2,3)]:
        for cells in product([0,1],repeat=2*k*h):
            A=[cells[h*i:h*(i+1)] for i in range(k)]
            B=[cells[k*h+k*i:k*h+k*(i+1)] for i in range(h)]
            e=check(A,B,rot=(k*h<=4))
            assert e is None, (A,B,e)
            count+=k*k
            if mutation is None:
                e=check(A,B,mutate='repeat')
                if e: mutation=(A,B,e)
        print(k,h,count,mutation,flush=True)
    for _ in range(30):
        k,h=rng.randint(1,4),rng.randint(2,7)
        A=[[rng.randrange(2) for _ in range(h)] for _ in range(k)]
        B=[[rng.randrange(2) for _ in range(k)] for _ in range(h)]
        e=check(A,B,q=rng.randint(1,3))
        assert e is None, (A,B,e)
        count+=k*k
    print('Total',count,'first mutation',mutation)
