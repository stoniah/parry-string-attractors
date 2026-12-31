# Independent statement-only check, 2026-12-31 UTC

I read only the supplied theorem. I interpret "give the leftmost occurrence" as start and length, not spelling the word. The graph excludes its construction cost. My initial verdict supports the linear candidate bound and the special cases below. I have not independently derived the full linear witness recovery algorithm.

## Necessary compressed candidates

Write f(z) for the number of occurrences. For any shortest bad word u of length L, both f(u[:-1]) and f(u[1:]) strictly exceed f(u). Equality would extend all occurrences of a shorter good factor, immediately making u good. Length one is impossible. The two sentinels preserve the count comparison at endpoints. Thus p=u[:-1] is right branching and reaches an explicit state x. A shorter path to x would read a suffix of p with identical end positions, by equality of the sets of residual suffixes. Extending that suffix by the final symbol of u then contradicts f(u[1:])>f(u). Consequently take one shortest path per nonroot nonsink state and append each possible first outgoing letter. This gives at most e candidates and no ambiguity of shortest paths, since two same-length words with identical nonempty end sets coincide. The converse that every such edge is bad is false already for aa in aa.

Topological shortest paths and reverse path counts are linear. For arc x to y of length d after a shortest path of length m, frequency is the number of sink paths from y and the leftmost padded zero-based occurrence starts at n+2 - m - d - longestPath(y,sink). This follows because complete accepted suffix lengths determine starts bijectively. The path lengths, distances and frequencies fit the promised word arithmetic. Enumerating all paths from the source instead would lose this bound.

## Intrinsic classification

Call a factor rare if its count is strictly below every constituent letter count. A shortest bad word is rare since a letter with the same count is covered at the corresponding fixed offset. For a minimal rare factor h=aRb, both proper one-letter truncations have frequencies exactly f(a), f(b) respectively. Indeed a minimum-count letter witnessing nonrarity of a proper prefix has every occurrence aligned at its chosen offset. If that offset were positive, the suffix obtained by removing the first letter of h would have exactly f(h), hence would be rare. Similarly on the other side. The same argument excludes another occurrence of a inside aR or b inside Rb. In particular every a starts aR and every b ends Rb.

If a differs from b, the occurrences of h are disjoint, and a failed extension aR is disjoint from all successes because a occurs only first and b only last. That failed block exposes every letter but b. A failed left extension exposes b. Thus h is bad. If a=b put d=|aR|. The a positions form chains at spacing d with the same R forced to either side. An isolated a exposes all letters in aR outside h, as there is no a in R and the only possible overlaps of h are at a. Thus h is good exactly when the shortest chain has at least two a's. More generally a(Ra)^(t-1) is bad exactly when there are chains both shorter than t and at least t long. This assumes the factor occurs. A shorter chain exposes an entire aR and longer chains cover all their a's.

To check whether these cases suffice, take the first prefix of u containing a rare factor, then the shortest rare suffix h. It is minimal rare. If h is proper it must be good, hence has the chain form above. Put k equal to the smallest chain size. In any occurrence of u, consider the consecutive chain positions in u around this h. If u starts inside a forced preceding R, deleting the first letter does not increase frequency, impossible. Similarly for ending inside a forced R. If u extends left beyond the chain, it includes the letter before that preceding R, necessarily distinct from a, and the same applies on the right. When there is such an exterior extension on only one side, the other end must be an a. If u includes at most k chain positions, that opposite endpoint is forced by the exterior boundary, contradicting strict increase on deletion. If it includes more than k, it contains the strictly shorter bad chain of size k+1. When there are exterior extensions on both sides, the whole chain can have size exactly k, and **the argument does not eliminate this case**. A minimal rare word could contain no smaller rare factor, whereas words with a whole internal uniform chain require further analysis. This is a proof obligation for any reconstruction based solely on initial minimal rare words and variable chains.

The last case is real. In xaay#xaa$aay (where # and $ are ordinary distinct letters) the unique shortest bad word is xaay at zero-based position 0. Positions 4,5,6,8,11 give a missing transversal. Counts off the occurrence are x=1, a=4, y=1, #=1, $=1. Shorter factors containing # or $ cover the unique separator. All remaining length 2 or 3 factors are among xa, aa, ay, xaa, aay, each covering x, a or y. All a-runs have size 2. Thus inclusion-minimal rarity under my definition plus variable chain lengths alone would miss this case. This is a stress test, not a counterexample to the supplied theorem. A definition using only the two one-letter truncations would be materially different.

## Scope of verification

This enumeration uses direct occurrence unions and independent letter counts. Python 3.11.12, deterministic enumeration over abc at lengths 2 through 8 and ab at lengths 9 through 11, 13,421 inputs, 40,122 word/shortest-bad-factor pairs. The strict frequency comparisons passed on all. Reproduce in the scratch directory with

```python
from itertools import product
from collections import Counter
def factors(s):
 occ={};freq=Counter(s)
 for i in range(len(s)):
  for j in range(i+1,len(s)+1):
   occ.setdefault(s[i:j],[]).append(i)
 for L in range(2,len(s)+1):
  B=[]
  for u,starts in occ.items():
   if len(u)!=L:continue
   cov=Counter(s[i] for i in set(i+j for i in starts for j in range(L)))
   if all(cov[k]<freq[k] for k in u):
    B.append((u,starts))
  if B:
   for u,T in B:
    p=u[:-1];q=u[1:]
    yield u,(len(occ[p])<min(map(freq.get,p)),len(occ[q])<min(map(freq.get,q)),len(set(u))<L,len(set(s[i-1] if i else "#" for i in occ[p]))==1,len(T)>1, any(j-i<L for i,j in zip(T,T[1:])))
   return

for n in range(2,12):
    for S in product("abc" if n<9 else "ab",repeat=n):
        s="".join(S)
        for u,key in factors(s):
            count=lambda t:sum(s.startswith(t,i) for i in range(len(s)))
            assert count(u)<min(count(u[:-1]),count(u[1:]))
```

This checks the occurrence criterion only. I have not independently derived how to compute all per-letter off-occurrence counts, recover marks or test the full compressed candidate set in total linear time. The theorem remains open in this pass. No literature or Lean judgement.
