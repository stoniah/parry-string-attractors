# How many sets of maximizing lengths can one convex hull hide?

31 December 2026 · [Construction used here](gaps.md) · [Executable checks](face_check.py) · [Index](lengths.md) · [Audit](../Audit2026/interfaces.md)

For a binary word of length $n$, put $d_j=$ the number of distinct length-$j$ factors. Let $\delta=\max d_j/j$ and let $J$ be the set of maximizing lengths. By the strict upper hull we mean the ordered extreme vertices of the upper convex chain of $(j,d_j)$ for $1\le j\le n$, dropping intermediate collinear points.

**Theorem.** Fix a reduced $0<p/q<1$. Among words with pairwise distinct distances between consecutive ones and fractional part $p/q$ of $\delta$, the maximum number of different $J$ compatible with one strict upper hull is
$$
\exp(\Theta(\sqrt{n/q})),
$$
uniformly for sufficiently large $n/q$. This order still holds if we specify the weight of the word, the exact maximum, both extreme winners and the total number of winners.

The upper bound follows from the [partition bound for all such sets](gaps.md#upper-bounds). The lower bound means that even with those summaries given, answering all rank or select queries requires $\Omega(\sqrt{n/q})$ additional bits in the worst case if no other representation is accessible. This gives no time lower bound or lower bound against an index that also reads the text.

## A small obstruction

The binary words `01101011100` and `01101011110` have profiles
$$
(2,4,6,8,7,6,5,4,3,2,1),\qquad (2,3,5,8,7,6,5,4,3,2,1).
$$
Their strict upper hulls both have vertices $(1,2),(4,8),(11,1)$. Their maximizing lengths are respectively $\{1,2,3,4\}$ and $\{1,4\}$. Enumeration finds no shorter binary collision with different maximizing sets. Here the numbers of winners differ. The following family fixes even that statistic.

## Construction

Use the [rational construction](gaps.md#construction), including $L,b,f,D$, the small odd-multiple gaps and the large gaps
$$
h_j=4qj+4(q-p)+e_{j+1}-e_j,\qquad L\le j<b.
$$
Keep $e_L=e_b=1$. Put $u=L+1$ and $m=\lfloor(b-L-3)/4\rfloor$. Choose $x_0=0$ and exactly $\lfloor(m-1)/2\rfloor$ ones among $x_1,\ldots,x_{m-1}$. Set $e_{u+2i+1}=x_i$ for $0\le i<m$, with all remaining interior bits zero.

Reorder the block of large gaps at indices $u,\ldots,u+4m-1$ into $A_0,B_0,A_1,B_1,\ldots,A_{m-1},B_{m-1}$, where
$$
A_i=(h_{u+2i},h_{u+2i+1}),\qquad
B_i=(h_{u+4m-2-2i},h_{u+4m-1-2i}).
$$
The last gap $H=h_{b-1}$ stays largest and fixed. Use a zero tail of length $T\ge2H$. With minimum padding the length is at most $32qL^2$ by the previous bound and $H<4qb<8qL$. Choose $L=\lfloor\sqrt{n/(32q)}\rfloor$ and extend the tail to reach $n$. The sum of gaps and number of ones stay fixed.

## Unchanged hull

For $j\le2H$ the count is exactly
$$
1+\min(j,H)+\sum_g\left((j-g)_+-(j-g-g_{\rm prev})_+\right).
$$
Here $g$ ranges over actual gaps, with first previous distance $f$. The final one realizes every feasible singleton offset and no offset can have more than $H-1$ preceding zeros. The first pair in any other nonconstant factor determines its starting position by gap uniqueness. The tail prevents right truncation. For $j>2H$ a singleton can only use the final one. Only the all-zero word can repeat, so $d_j=n-j+1-(T-j)_+$.

The multiset of **adjacent sums** $g+g_{\rm prev}$ is constant. Each $A_i$ changes by $(+x_i,-x_i)$ and each $B_i$ is fixed. Sums inside pairs stay fixed. Between $A_i$ and $B_i$ the two indices sum to $2u+4m-1$ with change $-x_i$. Between $B_{i-1}$ and $A_i$ for $i\ge1$ they sum to $2u+4m+1$ with change $+x_i$. The fixed number of ones among the $x_i$ therefore fixes each multiset. The two exterior seams are fixed because $x_0=0$ and the final pair is fixed.

Only the positive ramps $(j-g)_+$ can now vary. All changed starts lie strictly between $4qu$ and $4q(b-1)$. Beyond them the ramps agree in sum since their total starting length is fixed. Reordering also preserves the maximizing rule $J=\{4qi:e_i=0\}$. Indeed no cap on a large gap activates through $4qb$, since the first large gap follows the last small one as before and all later pairs of large gaps exceed $4qb$ in sum. Up to that cutoff the earlier envelope calculation is unchanged, and after the cutoff the same upper bound applies on dropping these caps. The guard lengths $4qu,4q(b-1)$ both win.

Every varying point thus lies on or below a segment joining two common points of the supporting line $y=Dx$. The entire strict upper hull is fixed. The $\binom{m-1}{\lfloor(m-1)/2\rfloor}$ choices give different maximizing sets of the same size, with $m=\Theta(\sqrt{n/q})$. Exchanging one chosen and one unchosen index uses two disjoint adjacent swaps in the word, since each $A_i$ changes only the position of its middle one.
