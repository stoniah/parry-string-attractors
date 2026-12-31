"""Independent forward implication of the single-map certificate criterion."""
from pa_blind import masks,hit,product,Counter,T,bits
def lifted(v,mode,z,o,u,repair=True):
    # z and o are zero-based parent indices. Nodes/zero positions are one-based.
    firstnode=int(v[0]=='1')
    def node(i):return firstnode+(u+1)*i-v[:i].count('1')
    ozero=1
    oside=1 if o==0 else 0
    if 'L' in mode:
        if v[0]=='0':oside=1
        else:ozero=u
    if 'R' in mode:
        if v[-1]=='0':oside=0
        else:ozero=1
    if repair:
        if o==0 and z==len(v)-1:oside=1
        if o==len(v)-1 and z==0:oside=0
    return (node(z)+ozero,node(o+oside))
if __name__=='__main__':
    assert __debug__
    cnt=Counter()
    for n in range(2,14):
        for letters in product('01',repeat=n):
            v=''.join(letters)
            if '11' in v or '1' not in v: continue
            cnt['parents']+=1
            es={}
            for mode in (('L','R') if v[0]==v[-1] else ('LR',)):
                E=masks(v,mode)
                for z in range(n):
                    if v[z]!='0':continue
                    for o in range(n):
                        if v[o]!='1' or not hit(E,z+1,o+1):continue
                        cnt['valid_certificates']+=1
                        for u in (2,3,5):
                            if u not in es:es[u]=masks(T(v,u))
                            marks=lifted(v,mode,z,o,u)
                            assert hit(es[u],*marks),(v,mode,z,o,u,marks,T(v,u))
                            cnt['lifted_pairs']+=1
                            if not hit(es[u],*lifted(v,mode,z,o,u,False)):
                                if not cnt['mutant_failures']:print('first uncorrected failure',v,mode,z,o,u,T(v,u),lifted(v,mode,z,o,u,False))
                                cnt['mutant_failures']+=1
    print(cnt)
    assert cnt['mutant_failures']>0
