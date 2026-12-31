## Arbitrary weighted intervals — independent review

**Pass with implementation details.** For the fixed edge dictionary of containment.md:5–13, use exact polynomially bounded integer weights and the padded CDAWG of compact.md:15. Construction of that graph is excluded. No online weight updates are implied. Deterministic preprocessing and space O(e log(e+1)), query O(log(N+1) log(e+1)), hence O(log²(N+1)) since compacting the trie of N suffixes and merging equivalent states gives e=O(N).

* **Emission.** If the path into v spells Q, a pattern starting strictly before the terminal copy of P_v would first traverse v by the consecutive-length property (compact.md:30). For emission offset 1 its prefix is too long to be shortest. At offsets >1 its prefix ends at an implicit unary point. Thus one may use P_v as context. First emission is B from containment.md:54–61. Dropping the initial character of P_v label(i) preserves all emissions after the first arc symbol by the same unary argument.
* **Shift.** Set q(source)=q(sink)=source. The new path ends with the next incoming block’s longest path followed by its edge f, or is S_{q(z)} for a shortest incoming (containment.md:34,71–75). For the shortest sink path the shift is empty. The shifted prefix S_{q(v)} ends at an explicit vertex strictly before the end of the shifted path for v nonroot, so it lies on the longest tree portion, possibly its endpoint. For root the prefix is empty. Every constituent h satisfies D_tail(h)+L_h ≤ m_v+L_i−1 ≤ D_v+L_i−1 since it lies on a longest tree path or is f following a longest prefix. Process in increasing order of D_v+L_i. This also ensures adjacent longest-tree arcs are processed parent before child, which the analogous minimum-length order need not guarantee.
* **Partial emission without balancing.** Keep two records per arc, complete U and V omitting its first emission. V is the shifted continuation, omitting its first symbol only for nonroot v. This omission replaces the first constituent U_h by V_h, skipping empty pieces. U prepends the scalar B to this same list. Each list has a constant number of singletons and one longest-tree segment of whole arcs. Precompute tree jumps, lengths and weight sums as each parent arc becomes available. Locate any child by position and obtain preceding weight and length in O(log(e+1)) by jumping back from the segment endpoint. Empty V needs no lookup.
* For each record find its unique child of length strictly over half, if any, by testing the middle position. Store power-of-two jumps along these heavy children with preceding lengths and sums added. Exclude terminal children. Jump membership means the requested position lies in the shifted descendant interval, a nested predicate. Each remaining descent at least halves the length. This gives prefix weight in O(log(N+1) log(e+1)) with O(e log(e+1)) total preprocessing and space. This argument needs no external grammar theorem.
* **Suffix access.** Begin at sink with x=N−i, for requested padded interval [i,i+k). A reverse heavy jump ending at u of total length d applies exactly for m_u+d ≤ x ≤ D_u+d by concatenation and uniqueness at each length. Choose a heaviest incoming by source-path count. Binary lift consecutive eligible jumps with x−d ≥ k, discarding their emissions and decreasing x by d. Locate individual incoming blocks by predecessor search. When x=k sum all remaining whole arcs. If x−L<k<x take the first k−(x−L) emissions of that arc and sum all remaining ancestors. Each light step halves the path count, each of the two phases takes O(log(N+1) log(e+1)), and there is at most one partial arc. Empty intervals return zero. Translate unpadded indices by one. Signed sums never guide jumps. All sums use O(1) words.
* **Evidence.** Independent end-set oracle with Python 3.11.12, deterministic exhaustive binary lengths 0–10 and ternary 0–7 deduplicated. Passed 5,072 words, 64,289 arcs, 69,215 arc contexts and 261,424 nonempty padded intervals. It checks matching pattern identities at each endpoint, enough for arbitrary fixed weights by prefix summation. It scans for incoming arcs and does not test the jump implementation or its costs. No formalization or novelty verdict.

<details><summary>Oracle. Pipe the following into python3 -B -</summary>

```python
from itertools import product
from collections import defaultdict, Counter
import sys
print(sys.version)
C=Counter()
def check(w):
 t='^'+w+'$'; N=len(t); C['words']+=1
 E=defaultdict(set)
 for i in range(N):
  for j in range(i,N+1): E[t[i:j]].add(j)
 G=defaultdict(list)
 for s,D in E.items(): G[frozenset(D)].append(s)
 S={v:max(g,key=len) for v,g in G.items() if len({t[d:d+1] for d in v})!=1 or v=={N}}
 P={v:min(G[v],key=len) for v in S}
 R=frozenset(E['']); Z=frozenset([N])
 q={v:frozenset(E[P[v][1:]]) for v in S}
 assert all(S[q[v]]==P[v][1:] for v in S)
 A={}; W={}; longest={}; sib={}; paths=defaultdict(list)
 for v in S:
  if v==Z: continue
  for b in sorted({t[d] for d in v}):
   a=v,b; s=P[v]+b; W[a]=s
   while frozenset(E[s]) not in S: s+=t[next(iter(E[s]))]
   z=frozenset(E[s]); L=len(s)-len(P[v]); A[a]=(z,L)
   if len(S[v])+L==len(S[z]): longest[z]=a
   sib[z,len(S[v])+L]=a
 def ends(s): return frozenset(x for x in W.values() if s.endswith(x))
 U={}
 for a,(z,L) in sorted(A.items(),key=lambda i:len(W[i[0]])+i[1][1]):
  v,b=a; d=len(P[v])+L-1; f=sib.get((z,d)); r=f[0] if f else q[z]
  H=[f] if f else []
  while r!=q[v]:
   h=longest[r]; H.append(h); r=h[0]
  B=[ends(W[a])]
  T=sum((U[h] for h in reversed(H)),[])[int(v!=R):]
  U[a]=B+T
  C['arcs']+=1
  assert len(U[a])==L
  for s in G[v]:
   label=S[z][-L:]
   assert U[a]==[ends(s+label[:i]) for i in range(1,L+1)]
   C['contexts']+=1
 for i in range(N):
  z=Z; x=N-i; D=[]
  while z!=R:
   a,= [a for a,(j,L) in A.items() if j==z and len(P[a[0]])<=x-L<=len(S[a[0]])]
   D=U[a]+D; x-=A[a][1]; z=a[0]
  assert x==0
  for j in range(i,N):
   C['intervals']+=1
   assert D[j-i]==ends(t[i:j+1])
for k in range(11):
 for p in product('ab',repeat=k): check(''.join(p))
for k in range(8):
 for p in product('abc',repeat=k):
  if 'c' in p: check(''.join(p))
print(C)
```

</details>
