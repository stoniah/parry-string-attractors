# How many optimal pairs does a sliding window have?

31 December 2026 · [Factor theorem](factors.md) · [Code](spectrum.py) · [Formal projection](Projection.lean) · [Independent tests](../Audit2026/pd_oracle.py)

Take the fixed point $D$ of $0\mapsto01,\ 1\mapsto00$, starting at position one. Fix $n\ge16$. For each length-$n$ word $w$ in $D$ let $J(w)$ count unordered pairs of positions meeting some occurrence of every nonempty substring of $w$. Every such word contains both letters. A zero count means the minimum attractor size is three. We study both a uniform choice among **distinct words** and the limiting distribution for **starting positions**. For example, at length 17 the fractions needing three marks are $2/26$ and $1/16$, respectively.

## Pair counts possible at each scale

Write $16h\le n<32h$ with $h$ a power of two. Across each such range the same 27 values occur,

$$
0,1,\ldots,15,\quad 18,21,24,27,30,32,34,36,38,40,44.
$$

**Exactly three values become uniformly rare** as $h$ grows. Every other value occupies a positive fraction along some sequence of lengths under both sampling conventions. Here are all occurrences of the three rare counts. Outside the given ranges the counts never occur.

| $J$ | Inclusive lengths | Distinct words with this count | Density among starts |
|---|---|---|---|
| 36 | $29h-1$ through $30h-2$ | 2 | $1/(24h)$ |
| 40 | $30h-1$ through $32h-2$ | 2 | $1/(24h)$ |
| 44 | $32h-1$ | 1 | $1/(48h)$ |

### Proof and exact distribution

The [projection theorem](factors.md#proof-of-theorem-2) reduces an interval to the letters at multiples of $h$, undoing the possible complement. Write $n=mh+t$, $0\le t<h$. If $r$ letters precede the first sample, the reduced word $Q$ has $q=1+\lfloor(n-1-r)/h\rfloor$ letters. There are $s=(n-1-r)\bmod h$ trailing letters. Let $a=[r<h-1], b=[s<h-1]$. Then $J$ equals the number of pairs shared by all allowed trims of $Q$, with left and right deletions enabled by $a,b$.

The distinct words correspond bijectively to $(r,Q)$ with $0\le r<h$ and $Q$ any length-$q$ factor. Indeed every such occurrence lifts since $r<h$ leaves room even at the first positive multiple. The off-grid letters are determined by the residues. Conversely a one forces the starting parity at each halving until reduction stops. This recovers the start modulo $h$, hence $r$, and then $Q$.

Define $H(q,a,b)$ as the histogram of shared-pair counts of distinct length-$q$ factors. The exact length-$n$ histogram sums the following rows with their multiplicities. Empty ranges contribute nothing.

| Initial gap | Multiplicity | $(q,a,b)$ |
|---|---|---|
| $0\le r<t$ | $t$ | $(m+1,1,1)$ |
| $r=t=h-1$ | 1 if $t=h-1$ | $(m,0,0)$ |
| $r=t<h-1$ | 1 if $t<h-1$ | $(m,1,0)$ |
| $r=h-1>t$ | 1 if $t<h-1$ | $(m,0,1)$ |
| $t<r<h-1$ | $\max(0,h-t-2)$ | $(m,1,1)$ |

For start densities replace $H$ by a weighted histogram. For each of `00`, `01` and `10` take its fifth substitution image and use every starting offset 0 through 31 once. These 96 observations are equiprobable. Indeed if $S(N)$ counts ones in the first $N$ letters then $S(2N)=S(2N+1)=N-S(N)$, giving density one third by the digit identity below. The absence of `11` gives equal frequencies for those three adjacent pairs. Each phase $r$ has density $1/h$ and runs over consecutive reduced starts. Divide the weighted sum by $96h$.

**Finite step.** For $16\le q\le32$ form the 96 windows as above, deduplicating only for $H$. For each allowed trim, collect the union of occurrence positions of each substring, preserving original coordinates. Count pairs intersecting all unions. The [checker](spectrum.py) computes these finite tables. The union of supports even just for $H(m,0,0)$, $16\le m\le31$, is the displayed list, so taking $t=h-1$ realizes all values at every scale. The union over all flags and $q$ is no larger. With both flags enabled it lacks precisely 36, 40 and 44. Every bin present for some $H(q,1,1)$, $q<32$, occurs in at least $h-2$ phases at $n=qh$. At $q=32$ use $n=32h-1$. There are at most $96h$ words and the same number of equally weighted observations, proving the positive proportion claim.

The complete nonzero rare entries have the following form. With no flags the indices $(q,J)$ are $(28,36),(29,40),(30,40),(31,44)$, with multiplicities $2,2,2,1$. For either single flag they are $(29,36),(30,40),(31,40)$ with multiplicity one each. In each case the weighted multiplicity is twice the unweighted one. Substituting these into the phase table proves all endpoints.

## Where the windows needing three marks occur

Write $T_i=\max(0,\min(t_i+1,4h-3-t_i))$ for $t_i=n-m_i h-1$ and $(m_1,m_2,m_3)=(16,20,24)$. At most one $T_i$ is positive. Group the **starts** into consecutive blocks of $32h$ positions. Their types are the successive letters of $D$. For each positive $T_i$, use the following anchors $p$ in each block. Coordinates restart at one in a block.

| $m_i$ | Type 0 | Type 1 | Possible distances between consecutive run starts |
|---|---|---|---|
| 16 | 8 | 8, 16, 24, 32 | $8h,32h$ |
| 20 | 6 | 6, 22 | $16h,32h$ |
| 24 | none | 12, 28 | $16h,48h,112h$ |

Each anchor gives exactly one maximal run of starts needing three marks,

$$
[ph-\min(t_i,2h-2),\ ph-\max(0,t_i-2h+2)].
$$

To see this, project each block to 32 letters. The two possible blocks agree except at their last letter, by induction under substitution. Hence even windows crossing the block boundary are determined by the current type and offset. Searching these two blocks followed by the common prefix of the next one gives precisely the listed starts of the [four exceptional words](factors.md). The first two seeds share the first row. A seed may extend left and right by any $x,y$ between zero and $2h-2$ with $x+y=t_i$, proving the intervals. None reaches into a previous block. Each has length $T_i\le2h-1$, strictly smaller than the anchor spacing. The table of distances follows by subtraction. For the last row use that consecutive ones in $D$ are two or four apart, both realized, since consecutive zeros are one or two apart and ones are their doubled positions.

The two block counts are $T_1+T_2$ and $4T_1+2T_2+2T_3$. Thus the start density is

$$
\frac{3T_1+2T_2+T_3}{48h}.
$$

In contrast the number of distinct such words is $2T_1+T_2+T_3$. The start density is always below $1/8$ and tends to it along $n=18h-1$.

## Exact discrepancy for every bin

Let $C_e$ count starts in a block of type $e$ giving any fixed $J=j$. Let $P=(2C_0+C_1)/(96h)$ and $A(X)$ count such starts among $1,\ldots,X$, including windows ending after $X$. With $n$ fixed,

$$
\limsup_{X\to\infty}\frac{A(X)-XP}{\log_2 X}=\frac{|C_1-C_0|}{6},
\qquad
\liminf_{X\to\infty}\frac{A(X)-XP}{\log_2 X}=-\frac{|C_1-C_0|}{6}.
$$

The discrepancy is bounded exactly when $C_0=C_1$. For $j=0$ its positive coefficient is $(3T_1+T_2+2T_3)/6$, nonzero whenever these windows exist.

Indeed, write $X=32hN+R$ with $0\le R<32h$. Let $U_e(R)$ count the bin in the first $R$ starts of a block of type $e$. Then

$$
A(X)-XP=(C_1-C_0)\frac{3S(N)-N}{3}
+ U_{D[N+1]}(R)-RP.
$$

The last two terms together have absolute value at most $32h$. By the recurrence for $S$, the quantity $3S(N)-N$ is $\sum_i (-1)^{i+1}b_i$, where $b_0$ is the units bit of $N$. With $d$ bits the magnitude is at most $\lceil d/2\rceil$. For $N=(4^k-1)/3$ and twice that integer the sums are $-k$ and $k$. Taking $R=0$ gives both limits. This digit identity is known, see the [source comparison](../Audit2026/pd-priority.md).

For exact finite queries compute the phase table separately at each of the 32 sampled starts in each block type. Each phase interval $[u,v]$ gives starts $[ph-v,ph-u]$ with a constant count. Thus at most 128 intervals per type suffice for all bins together, independent of $n$. Summing their lengths and clipping the last block gives `starts(n,X)` in $O(1+\log(1+X/(32h)))$ arithmetic operations, with constant working words. The full distributions need constant arithmetic and space given bit length, shifts and division, after finite tables of constant size. Python integers incur bit costs.

These are draft consequences of the factor classification. The [Lean proof](Projection.lean) verifies one full halving step. The finite support computations, iteration, counts and limiting arguments are separate.
