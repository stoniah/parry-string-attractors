"""Literal checks of peaks.md, without importing the grid algorithm."""
from itertools import product


def pd(i):
    return ((i & -i).bit_length()-1)%2


def N(w):
    # Literal substring supports. All positions numbered 0..n-1.
    n=len(w)
    minimal=[]
    for size in range(1,n+1):
        supports={}
        mask=(1<<size)-1
        for i in range(n-size+1):
            t=w[i:i+size]
            supports[t]=supports.get(t,0)|(mask<<i)
        for mask in set(supports.values()):
            if all((t & mask)!=t for t in minimal):
                minimal.append(mask)
    count=0
    for i in range(n):
        missing=[s for s in minimal if not (s>>i)&1]
        assert missing
        for j in range(i+1,n):
            candidates=(1<<n)-1
            any_missing=False
            for s in missing:
                if not (s>>j)&1:
                    candidates &= s
                    any_missing=True
                    if not candidates:
                        break
            assert any_missing
            count+=(candidates>>(j+1)).bit_count()
    return count



def peak(values):
    top = max(values.values())
    return top, {p for p, t in values.items() if t == top}


def verify(k, table):
    h = 2**k
    M = 2*h-2
    J = (3*k+12-(-1)**k)*h-17
    G = (1 if k%2 == 0 else 3)*2**(k//2)-1
    C = {(x,y): n+table[0,0]-table[x,0]-table[0,y] for (x,y),n in table.items()}
    assert peak(C) == (J-3*(k%2), {(M-1,M-1)})
    assert all(v == C[y,x] for (x,y),v in C.items())
    assert C[M,M] == J-6*G and C[M,M-1] == J-3*G
    if k == 1:
        return
    x = h//2-1
    assert peak({p:t for p,t in C.items() if sum(p)==M}) == (
        3*(h+2), {(x,M-x),(M-x,x)})
    # Generate the allowed numbers by choosing base-four digits.
    edge = {0} if k%2 == 0 else {0,1,2}
    for bit in range(1 if k%2 == 0 else 2, k, 2):
        edge |= {z+(1<<bit) for z in edge}
    edge.remove(0)
    assert len(edge)==G
    for r in range(2,h+2):
        loss = sum(z<r for z in edge) + (r==h+1)
        value = J-6*(r-2)-3*loss
        assert peak({p:t for p,t in C.items() if sum(p)==2*M-r}) == (
            value, {(M-1,M+1-r),(M+1-r,M-1)})


def extension():
    for k in range(13):
        h=2**k
        M=2*h-2
        for p,c,m in [(48,17,4),(8,17,2),(6,21,4),(44,25,8)]:
            L=(c-1)*h
            d=c-1-m
            w=bytes(pd(i) for i in range(p*h-M,p*h+L+M+1))
            assert w==w[::-1]
            a=w[M:M+m*h+1]
            starts=[]
            pos=w.find(a,M)
            while pos!=-1:
                starts.append(pos-M)
                pos=w.find(a,pos+1)
            assert starts==[0,d*h]
            assert w[:M]==w[d*h:d*h+M]
    print('Directly checked 52 maximal words, k=0..12, all four rows. Passed.')


if __name__ == "__main__":
    extension()
    for k in (1,2,3):
        h = 2**k
        M = 2*h-2
        word = bytes(pd(i) for i in range(8*h-M,24*h+M+1))
        table = {(x,y): N(word[M-x:M+16*h+y+1]) for x,y in product(range(M+1),repeat=2)}
        verify(k, table)
        print("Verified peaks at h =",h,"on",len(table),"words")
