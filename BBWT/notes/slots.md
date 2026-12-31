# One marked edge with up to three larger letters

31 December 2026 · [Graph definition](exposure.md#the-graph) · [Symbolic proof](../../Audit2026/slot_proof.py) · [Independent check](../../Audit2026/slots-proof.md) · [Prior art](../../Audit2026/slots-prior.md)

**Computer-assisted theorem.** In [Zheng's auxiliary graph](https://doi.org/10.5281/zenodo.25117531), suppose the high word has minimum $b$ and $1\le h\le3$ occurrences strictly above $b$, counted with multiplicity. Every nonexposed word has an exposed neighbor, with no bound on its length. At most three specified candidates suffice. This number is best possible for the fixed lists defined below.

The minimum number of successful labeled choices over all nonexposed words of length $m$ in this class is

| $m$ | 3 | 4–8 | 9–12 | at least 13 |
|---|---:|---:|---:|---:|
| Minimum | 6 | 3 | 2 | 1 |

In particular the worst probability of immediate exposure when drawing one of Zheng's $2m+4$ slots uniformly is exactly $1/(2m+4)$ for $m\ge13$. This concerns the first draw. It gives no matching lower bound on the hitting time of a walk that changes vertex after a failure.

## Which cuts to try

Use the usual BBWT $B$, its inverse $I$, and the right shift $R$ by one. An extra marker $p<b$ occurs once. For $z=CD$ and $j=|C|$ form $W=R^{-1}B(DpC)$. For any marked $U$, split $I(RU)=D'pC'$ and set $S(U)=C'D'$. Then $S(W)=z$. Write $I_j$ for the slot leading to $S(I(W))$ and $B_j$ for the one leading to $S(B(W))$. The latter traverses a marked edge backwards. Count different labels separately even if their targets agree. The two interior moves on $bVb$ lead to $bI(V)b$ and $bB(V)b$ and never expose either endpoint.

If the word starts with $bb$, use $I_2$ by [Zheng's Lemma 6, p. 5](https://doi.org/10.5281/zenodo.25117531). Otherwise it starts with one $b$ and ends with at least one $b$. Delete the $b$'s and rank the remaining symbols increasingly as $c,d,e$ to obtain the **signature**. Write $P_i$ for the zero-based position of the $i$-th occurrence above $b$, numbering these occurrences from one. The entries below specify cut **lengths**.

| Signature | Candidates |
|---|---|
| c | $B_2$ |
| cc, cd, ccd | $B_1$ |
| dc | $I_0$ |
| ccc, ced | $B_{P_3-1}$ |
| cdc, dcd, cde, dec | $I_{P_3+2}$ |
| dcc | $B_{P_3-1}, B_3, I_{P_2+2}$ |
| cdd | $B_{P_2-2}, B_{P_3-1}, B_{P_3}$ |
| ddc, edc | $B_{P_3}$ |
| dce | $I_{P_3}, B_0$ |
| ecd | $B_{P_2}$ |

Each list is fixed for the signature. A candidate chooses a direction, an anchor in $\{0,m,P_1,\ldots,P_h\}$ and an arbitrary constant integer offset. Out-of-range cuts fail. Test the list until an endpoint exceeds $b$. This costs a constant number of transforms and scans. Only one successful edge is taken. By Zheng's Lemma 5 its lift costs at most three two-way transforms before any restoration of the low prefix. There is no claim of optimality for rules that branch on gap lengths, or a forward-only diameter consequence.

**Why three entries can be necessary.** For each witness and each successful cut of length $j$, the only possible offset at anchor $u$ is $j-u$. Thus a finite set of words rules out infinitely many candidate lists by a finite test. [The certificate](../../Audit2026/slot_lower.py) uses ten words for cdd and nine for dcc. The 109 and 102 useful entries respectively yield 5,886 and 5,151 unordered pairs, none covering every word. For dce two words have disjoint successful entry sets. Every other row already has one entry. See the [independent attack](../../Audit2026/slots-lower.md). The lower bound concerns this choice of anchors and fixed offsets.

## A family with exactly one, two or three successes

For integers $r,q\ge5$ and $b<c<d$, take

$$
z=bbcbd\, b^r d b^q .
$$

The complete successful slot set is

* $I_2$ always,
* $I_3$ exactly when $q\equiv1\pmod3$,
* $B_{r+2}$ exactly when $r\ge q+5$.

There are no other successes. The first entry alone is already guaranteed by Zheng. The classification also determines when that slot is unique.

Since $m=6+r+q$, for every $m\ge16$ take $r=5$ and $q=m-11$, changing to $r=6$, $q=m-12$ if the first choice has $q\equiv1\pmod3$. The changed choice has $q\ge6$. Either way there is only one success. For lengths 13, 14 and 15, the pairs $(5,2),(5,3),(6,3)$ work by direct evaluation outside the formula's domain. For lengths 3–15 the finite checker chooses all sets of one to three interior positions, then every normalized signature of that size. The endpoints are both $b$. This proves the short rows of the minimum table and, together with the universal lower bound of one, finishes the reduction.

## Unbounded-length proof

The remaining obligations are the coverage of the candidate lists and the exact slot sets in the two-gap family. Both use integer sets with no upper bound on the variables. There is also a [hand proof for one and two larger occurrences](../../Audit2026/slots-blind.md).

**1. An exact linear-gap description of $B$.** Represent a marked word by its non-$b$ symbols $s_1,\ldots,s_l$ and the $l+1$ nonnegative gaps in $b^{x_0}s_1b^{x_1}\cdots s_l b^{x_l}$. Here $l=h+1$, including the marker. Keep both end gaps separate. On each weak order of the gaps together with zero, the output signature is fixed and its linear gaps are affine. This is the [affine gap lemma](three-exceptions.md#1-why-finitely-many-samples-describe-every-length) applied to absolute row positions. For clarity, the following argument uses the unique marker.

Split the word as $DpC$. Its last Lyndon factor is $pC$. The trailing $b$'s of $D$ are singletons. Factor the remainder over atoms $b^i x$ with $x>b$. These atoms are prefix-free and comparisons of whole atoms depend only on the gap order and letter order. The nonincreasing Lyndon factorization on atoms decodes to the one on letters. Indeed comparisons at atom boundaries carry over. A proper suffix starting strictly inside an atom exceeds the suffix starting at its beginning, since it reaches a larger symbol earlier. This proves the Lyndon condition also at interior positions.

Read each factor containing a non-$b$ symbol cyclically, including the terminal run of $pC$ before $p$. For each non-$b$ occurrence $x$ and preceding run of length $G$, rows begin $b^j x$ for $0\le j\le G$. The predecessor is $b$ unless $j=G$, in which case it is the preceding non-$b$ symbol of the cycle. Among rows beginning with $b$, those leading to $p$ come first in increasing $j$, then singleton $b$ rows, then those leading to larger symbols in decreasing $j$. For fixed $j$, periodic comparisons reduce to the exceptional letters and whole atoms, including ties. Rows with $j=0$ obey the same whole-atom comparison after their first symbol. Thus exceptional outputs have fixed order. Strictly between consecutive run levels only $b$'s are emitted, in blocks of a fixed size per intermediate level. Each output gap is therefore affine in the differences of consecutive levels. Equal rows have equal predecessors.

Enumerate every contiguous assignment of levels starting at zero, allowing zero to appear only as the extra constant. At the minimal representative the positive lengths are $1,\ldots,t$. For each $j=1,\ldots,t$ increment all levels at least $j$ by one. The differences from the base evaluation give the coefficients in the independent variables “successive length difference minus one”. These range over all nonnegative integers. The argument above is needed to justify interpolation. Agreement on finitely many test words alone would not suffice.

**2. Exact slot sets.** Let $F(DpC)=R^{-1}B(DpC)$ and $P(DpC)=(CD,|C|)$. Both are bijections onto their respective domains, including the first and last cuts. In linear coordinates the shift in $F$ moves one leading $b$ to the end if present. Otherwise it moves the first non-$b$ symbol to the end with zero final gap. The projection $P$ turns at the marker, merging the old last and first gaps where $C$ meets $D$. It retains the full length of $C$.

Let $E$ be the set of marked words $W$ for which $S(W)$ is exposed. To compute it, apply $F$ to all $DpC$ for which the first or the last gap of $CD$ is zero. Then the successful **input** sets for the two directions are exactly $B(E)$ for $I_j$ and $B^{-1}(E)$ for $B_j$. Pull each set back through $F$ and apply $P$. The result consists of precisely the successful word and cut pairs. [Lean](Slot.lean) checks the marked cut identity and both image tests for the concrete transform and any target predicate.

**3. The finite computations.** [The checker](../../Audit2026/slot_proof.py) uses islpy for exact integer projection, set difference and equality. For each of 17 signatures start with first gap one, final gap positive and all other gaps nonnegative. For each entry intersect with its cut equation **before** projecting out the cut. Subtract the successful inputs. Every residual is empty. Separately restrict the cdd relations to $(2,1,r,q)$ with $r,q\ge5$. Keep the cut coordinate. Both relations equal the claimed slot sets in both inclusions. There is no dependence on the sampled range that originally suggested the candidates.

## Reproduction and status

From the repository root with CPython 3.11.12 and islpy 2026.2.2 run

```sh
python3 -B Audit2026/slot_proof.py
python3 -B Audit2026/slot_lower.py
python3 -B Audit2026/slot_mutations.py
lake build BBWT
lake env lean -t0 -DwarningAsError=true BBWT/notes/Slot.lean
```

This is a computer-assisted proof using 57,666 weak-order cells and 248,535 transform evaluations. The [evidence ledger](../../Audit2026/slots.md) records independent derivations, mutation tests, formal scope and remaining objections. [The priority review](../../Audit2026/slots-prior.md) credits the graph, earlier cases and general arithmetic techniques. Priority for these particular results remains provisional. The distance-one question for unrestricted $h$ remains open here.
