# Independent review of the slot calculation

31 December 2026. The model requires at least one letter above b. Slots count labeled incidences, even when two targets agree. The claim concerns a single undirected edge in Zheng's auxiliary graph. It gives no bound for forward transforms on their own.

## Why the affine interpolation is exact

Encode a marked word by its non-b skeleton and the successive b-run lengths, including the two ends and all zeros. Fix the weak order of the lengths together with 0. Then the skeleton of the BBWT is constant and each output run length is affine in the input lengths on this cell.

* Write the word as DpC. The last CFL factor is pC, since p occurs once and is strictly least. Strip the trailing b's from D, which are singleton factors. Parse the rest of D into atoms b^i x with x>b. Their encoding is prefix-free, and their lexicographic comparisons depend only on the weak order and the letter order. The CFL factorization over atoms decodes to the CFL factorization over letters. Indeed the proper suffix comparisons at atom boundaries carry over. A suffix starting strictly inside an atom is larger than the suffix starting at that atom, since it has fewer initial b's before a larger letter. The decoded factors are therefore Lyndon and remain nonincreasing.
* Treat pC cyclically, using its trailing b-run as part of the atom ending in p. Rows starting with a non-b letter compare by that letter and then by full cyclic atoms. Across all factors these comparisons use just the weak order. This includes two atoms with unequal run lengths when the shorter ends in p. Equal periodic rows have equal predecessors, since looking one common period ahead identifies both predecessors.
* The b rows fall into three successive groups according to the first non-b letter encountered. Rows b^k p come first in increasing k, followed by singleton b rows, then b^k x with x>b in decreasing k. At fixed k the contributing runs are those of length at least k, ordered by the corresponding non-b rows. A predecessor differs from b only at the full run length. Consequently between consecutive distinct levels u<v (include zero), all intermediate k give exactly v-u-1 copies of the same block of b's. At the positive levels themselves, every label is fixed. The singleton block has a length equal to one of the gap coordinates. These facts also determine the predecessors of the non-b rows by testing whether their gap is zero.
* Thus a cell with positive levels 1 through l in its minimal representative needs exactly l+1 evaluations. Increasing every level from j onward by one increases just one successive difference by one. The resulting finite differences give every coefficient of the affine function in the independent variables (successive difference minus one). Zero levels never move. Testing the skeleton only at these points would be insufficient without the argument above.

## Set algebra and labels

Let F(DpC) be the left shift of B(DpC), and P(DpC)=(CD,|C|). F is bijective. P is bijective onto word and valid cut pairs. At marker skeleton index i, the lengths for C start at gap i+1, the last and first gaps merge, and |C| includes every letter after p. This also handles empty D or C. The left shift transfers one b between extreme gaps when possible, and otherwise moves the first skeleton letter to the end and appends a zero gap.

The exposed-word predicate on P's output is zero first or last **gap**, skipping the final cut coordinate. Its preimage under P mapped forward by F is exactly E, the set of U with S(U) exposed. Therefore the successful W sets are B(E) for I slots and the preimage of E under B for B slots. Pull these back through F and push through P before intersecting with the specified cut. Projection away from the cut is valid only after that intersection. To certify the entire slot set, retain this coordinate and check both differences. Type 1 cannot expose a closed word in either direction by the final singleton b argument in the hand review.

The i-th high occurrence (numbered from 1) has zero-based position P_i equal to the sum of the first i gaps plus i-1. Thus the literal left offsets and each P_i offset in the tested table specify the number of characters taken into C. For the family bbcbd b^r d b^q the four gaps are (2,1,r,q) and the extra coordinate is the cut. In particular B(r+2) has no q in its index. All weak orders of the three high occurrences reduce to 1+3+3+6 patterns, including both choices of multiplicity for the two distinct letters. The table for one initial b must be combined with the separate double-minimum route.

## Hand derivation and checks

The h=2 argument in the independent hand review survives the edge cases. A tie x=y puts the x row first in W because b^r p beats b^q x even for r<q. When q=0 in the ordinary branch, a=1 and y comes from the x row. Then d=0 and the jump to c−1 directly bypasses T. For t=q and a=0, k=0 and the same parity argument still applies. In the exceptional s=0 and x>y branch the listed LF cycle visits every row. In all branches the criterion with an external cycle uses the absence of singleton b factors, since a factor ending with b can only be the singleton b.

A separate Python 3.11.12 oracle below uses Duval factorization, the comparison of concatenations in both orders, and direct LF rather than inverse LF. No repository imports. Run the block with assertions enabled. On the 256 pairs 5≤r,q≤20 it found respectively 128, 110 and 18 words with one, two and three exposing marked slots, with exact labels as predicted. At (9,5) and (10,5) the second slot appears at the claimed threshold. At (11,7) and (12,7) the count changes from two to three. On all 2,922 short table inputs the first success was attempt one, two or three respectively 2,809, 100 or 13 times. Finite tests alone give no unbounded conclusion.

```python
from functools import cmp_to_key
from collections import Counter
import itertools, random
def B(w):
    rows = []
    i = 0
    while i < len(w):
        j,k = i+1,i
        while j<len(w) and w[k]<=w[j]:
            k = i if w[k]<w[j] else k+1
            j+=1
        while i<=k:
            t=w[i:i+j-k]
            rows.extend(t[r:]+t[:r] for r in range(len(t)))
            i+=j-k
    rows.sort(key=cmp_to_key(lambda x,y:(x+y>y+x)-(x+y<y+x)))
    return ''.join(t[-1] for t in rows)
def I(w):
    c=Counter(w)
    start={x:sum(n for y,n in c.items() if y<x) for x in c}
    lf=[]
    for x in w:
        lf.append(start[x])
        start[x]+=1
    free=set(range(len(w)))
    result=''
    while free:
        j=min(free)
        while j in free:
            free.remove(j)
            result=w[j]+result
            j=lf[j]
    return result
def target(z,j,op):
    y=B(z[j:]+'a'+z[:j])
    v=op(y[1:]+y[:1])
    d,c=I(v[-1:]+v[:-1]).split('a')
    out=c+d
    assert sorted(out)==sorted(z)
    return out[0]!='b' or out[-1]!='b'
def exact(r,q):
    z='bbcbd'+'b'*r+'d'+'b'*q
    a={(op.__name__,j) for j in range(len(z)+1) for op in (I,B) if target(z,j,op)}
    d={('I',2)}
    if q%3==1:d.add(('I',3))
    if r>=q+5:d.add(('B',r+2))
    assert a==d,(r,q,a,d)
    return len(a)
print(Counter(exact(r,q) for r,q in itertools.product(range(5,21),repeat=2)))
for r,q in [(10,5),(9,5),(12,7),(11,7),(57,52),(52,57),(115,110)]:print(r,q,exact(r,q))
def slots_small():
    for sig,cuts in {
      'c':'B2','cc':'B1','cd':'B1','dc':'I0',
      'ccc':'Bv-1','ccd':'B1','cdc':'Iv+2','dcc':'Bv-1 B3 Iu+2',
      'cdd':'Bu-2 Bv-1 Bv','dcd':'Iv+2','ddc':'Bv',
      'cde':'Iv+2','ced':'Bv-1','dce':'Iv B0',
      'dec':'Iv+2','ecd':'Bu','edc':'Bv'}.items():
        n=len(sig)
        for g in itertools.product(range(6),repeat=n):
            z='b'+''.join(x+'b'*k for x,k in zip(sig,g))+'b'
            p={'u':2+g[0], 'v':3+sum(g[:2])}
            def hit(k):
                j=(p[k[1]]+int(k[2:] or 0)) if k[1] in p else int(k[1:])
                assert 0<=j<=len(z)
                return target(z,j,I if k[0]=='I' else B)
            a=[hit(k) for k in cuts.split()]
            assert any(a),(z,cuts)
            yield sig,a.index(True)+1
print(Counter(j for sig,j in slots_small()))
```

## Implementation cross-check

I reviewed `Audit2026/slot_proof.py`, SHA-256 `9228bdd1a5e5f291715bd5e389bcf36d61bcce96854ae8167aae5e8a405f25db`. Python 3.11.12 and islpy 2026.2.2 were used with assertions enabled.

| Lines | Check | Finding |
|---|---|---|
| 14–25, 151–157, 222 | Table, signed offsets and coverage of patterns | Correct. Absolute cuts have reference 0. The independent oracle uses u and v for the second and third positions. |
| 28–100 | Weak orders, zero ties, interpolation and grouping by both skeletons | Correct under the affine argument above. Across seven multisets this generates 57,666 cells. |
| 103–125 | Shift and projection | Correct, including shifts of non-b symbols. Negative gap vectors admitted in isolation by the linear projection are excluded by composition with the BBWT graph. |
| 128–148 | Exposed condition and orientation | The penultimate coordinate is the final gap. The B image and preimage have the required directions. |
| 160–178 | Pullback of cuts and family equality | Exact equality tests exclude missing and spurious labels independently for both directions. |
| 181–212 | Coverage | I checked that isl parses the comma-separated nonnegativity test componentwise. Intersecting with the chosen cut precedes projection. Subtracting previously covered points again within one cut is harmless. |

For a replay, save the definitions through `target` from the preceding block as `slots_independent.py`. Execute the following block where that file, `slot_proof.py` and `exposure.py` are importable. I obtained agreement for all 248,535 evaluations counting repetitions. This cross-check uses a second transform for every interpolation input. It shares the cell generator and leaves the exact integer set computations dependent on isl. I also ran `solve(typ, B)` with the independent transform for c, cc and cd. The unbounded conclusion for all patterns requires the full default run of `python slot_proof.py`, including all h=3 cases. This is a computer-assisted proof subject to the stated dependencies. I have no independent proof-assistant certificate of the set identities.

```python
from slots_independent import B
from slot_proof import TYPES, forms, orders, decode
from exposure import B as oracle
tested=0
for typ in TYPES:
    for s in forms('a'+typ):
        for g in orders(len(s)+1):
            for j in range(max(g)+1):
                w=decode(s,[k+int(0<j<=k) for k in g])
                assert B(w)==oracle(w)
                tested+=1
    print(typ,tested)
```
