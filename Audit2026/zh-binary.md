# Independent attack on the binary high suffix lemma

Input is Zheng, [deposited preprint](https://doi.org/10.5281/zenodo.25117531). See §§2–4 pp. 3–6, §7 p. 10. The letter p is unique within the marked word, p < b = min z, and at least one letter exceeds b. Distance counts undirected edges of Γ. This verdict concerns this graph only.

**Verdict.** The proposed proof of δ(z) ≤ 3 for two high letters b < d passes. This bound does not establish a one-edge neighbor, a forward-only bound, or an absolute constant for all alphabets. Zheng §7 reports a one-edge observation over small inputs and asks for a constant over unrestricted alphabets.

* An unexposed z=bVb contains a larger letter in V. If V starts with b, Zheng Lemma 6 applies immediately. If V ends with b, the equality last(I(L))=L[1] applied to L=B(V) yields B(V)[1]=b. By Lemma 3(3), J(bB(V)b)=z. This is a reverse J edge to a word starting with bb, hence δ(z) ≤ 2.
* Suppose V ends in d=max z. In any alphabet assume the largest rotation of pz starts immediately after b. With C=z, D empty, pz is one Lyndon word. Its first row contributes b. The second row begins bp at the final b, strictly preceding every other b-row, and contributes d. The last row contributes b by hypothesis. Thus W=R⁻¹B(pz) begins d and ends bb. For {b,d} the largest rotation must begin with a longest d-run, since entering a run later loses at the first mismatch. Neither neighboring endpoint of z is d. The preceding symbol therefore is b, even if several runs tie in length.
* Since d is maximal, W begins with a singleton d factor. Any such row has periodic extension d^ω and contributes d, including ties. The unique p begins the final Lyndon factor of W, ending bb, so row 1 and the bp row 2 both contribute b. The latter outranks every b-row in other factors, even singleton b. Hence Y=B(W) begins bb and ends d. For L=RY=dbb… we have F=pbb…, and rows 2,3 are stable LF fixed points. In I(L)=D′pC′ the descending order of cycle minima places both singleton b factors immediately before the row-1 factor. Thus S(Y)=C′D′ ends bb. This is a neighbor by (4), taking the edge in reverse. The preceding case gives distance at most two from this neighbor. Minimal length z=bdb works with pz=pbdb and W=dpbb.
* The three-edge witness lifts at cost at most seven transforms by Lemma 5 (cut edge, reverse J, Lemma 6 cut, costing 3+1+3). Low-prefix restoration remains a separate problem. A constant number of B, I and shift operations constructs the witness. A direct suffix-minimum factorization and sorting explicit periodic prefixes of length 2m+2 give a conservative O(m³) comparison implementation with O(m²) storage. No efficient BBWT backend is required for this existence claim.

**Safe extension.** Any cut whose W ends bb and whose B(W) ends in a letter other than b gives the same conclusion. This includes p at that last position. LF rows 2 and 3 are still fixed. Dropping the condition entirely causes a proof failure. With p=a, z=bcbbbdccb, the full cut gives W=ccbabcbdbb and B(W)=bbdbacbccb. Then S(B(W))=bccdbbbcb has neither end doubled nor exposed. A chain from row 1 can force pC′ to end bb without forcing C′D′ to do so. The example challenges this inference only.

**Independent check.** Python 3.11.12, deterministic. Below, every nonexposed word over each listed alphabet containing its smallest symbol b and at least one larger symbol is checked. These are counts of a sufficient witness condition. They do not measure actual distances. A length-20 multiplier covers periodic comparisons of factors in any one tested word because unequal factors of total length at most 15 differ within that sum or have identical periods. Reproduce with `python3` and the code below.

```python
from itertools import product
from collections import Counter
def B(w):
    rows=[]
    while w:
        x=min(w[i:] for i in range(len(w)))
        w=w[:-len(x)]
        for i in range(len(x)):
            r=x[i:]+x[:i]
            rows.append((r*20,r[-1]))
    return ''.join(v for _,v in sorted(rows))
def I(w):
    nxt=sorted(range(len(w)),key=w.__getitem__)
    seen=set()
    out=''
    for i in range(len(w)):
        x=''
        while i not in seen:
            seen.add(i)
            i=nxt[i]
            x+=w[i]
        out=x+out
    return out
def S(y):
    d,c=I(y[-1]+y[:-1]).split('a')
    return c+d
def check(z,k):
    cut=z[k:]
    q=B(cut+'a'+z[:k])
    w=q[1:]+q[0]
    assert S(w)==z
    y=B(w)
    t=S(y)
    if w.endswith('bb') and y[-1]!='b':
        assert t.endswith('bb') or t[-1]>'b'
        return 'Wbb' if w.endswith('bb') else 'Yb'
    return '-'
for A,n in [('bc',14),('bcd',10),('bcde',9)]:
    counts=Counter()
    first={}
    for i in range(1,n-1):
        for v in map(''.join,product(A,repeat=i)):
            if max(v)=='b':continue
            z='b'+v+'b'
            t=check(z,len(z))
            if len(A)==2 and v[-1]!='b':assert t=='Wbb'
            if t=='-' and v[0]>'b' and v[-1]>'b':
                r=[check(z,k) for k in range(1,len(z)) if z[k-1]=='b']
                if set(r)!={'-'}: t='other-cut'
                else:t='uncovered'
            elif t=='-':t='lemma6'
            first.setdefault(t,z)
            counts[t]+=1
    print(A,n,counts,first)

```

| Alphabet | max length | full cut succeeds | additional Lemma 6 | other cut succeeds | unclassified |
|---|---:|---:|---:|---:|---:|
| bc | 14 | 4628 | 3550 | 0 | 0 |
| bcd | 10 | 4412 | 3487 | 315 | 1618 |
| bcde | 9 | 8352 | 6489 | 781 | 6215 |

The first unclassified word in these scans is bcdb. This proof check uses no repository code. No Lean certificate or separate priority claim is implied.
