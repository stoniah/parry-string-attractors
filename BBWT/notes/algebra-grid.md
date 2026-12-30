# Faster preprocessing for substring run counts

31 December 2026 · [Index](algebra_runs.py) · [Grid engine](algebra_grid.py) · [Independent checks](../../Audit2026/grid_check.py) · [Lean gap bijection](../../Audit2026/Gaps.lean)

**Research draft.** Build a static index on a string of length $n$ over a comparison alphabet. A query chooses any substring of length $m>0$ and asks for the number of linear runs in its own BBWT, circular BWT or BWT with a new least sentinel. One may also clip the output to any interval, or select a run by ordinal, including its endpoints and letter. Under the word RAM assumptions below the proposed bounds are

* $\widetilde O(n)$ words, including working space during construction,
* $O(n^{(13-\sqrt7)/8+\epsilon})$ deterministic construction for each fixed $\epsilon>0$, using a recent rectangular matrix multiplication theorem,
* $\widetilde O(\sqrt m)$ worst-case query, with the [existing open-view bounds](output-runs.md) unchanged.

The leading construction exponent is about **1.2943**. An independent, simpler construction uses only Strassen's seven products and costs $\widetilde O(n^{(3+\log_2 7)/4})$, exponent about **1.4518**. The code implements this second version. These are theoretical improvements over [the grid with exponent 1.5](output-runs.md#3-local-grids-for-arbitrary-output-prefixes). No practical speedup is predicted. The [binary matrix reduction](run-product.md) is consistent with both improvements. Its barrier requires a simultaneous saving in the query exponent and applies to combinatorial algorithms.

We use sufficiently large logarithmic words for indices and counts. Fixed polynomial magnitude integers cost a constant number of words. Allow polylogarithmic overhead for exact arithmetic on them. The comparison and rank primitives in the existing query algorithm use ordinary word operations. We account for fast arithmetic only during construction.

## 1. Arrange for one monotone sequence of changes

For a query $[l,r)$ choose the largest power of two $p\le m$ and take the window of length at most $3p$ starting at $p\lfloor l/p\rfloor$, clipped at the text end. In local coordinates $0\le l<p\le r\le N$, where $N$ is the window length. In particular $r=p$ is legal. Build all such windows, omitting those shorter than $p$. Each scale has total length at most $3n$.

Use the [catalog of cyclic rows](substring-runs.md#1-a-catalog-of-temporary-rows) with context depth $\lceil\sqrt N\rceil$, ordered by context, predecessor letter and unique record number. A source $i$ has one active descriptor for each suffix cut $l\le i$. A raw row uses the whole window as its cycle. Both ordinary modes use only raw descriptors. In BBWT mode use the suffix factorization, materializing a factor if its length does not exceed its lifetime, with **one exception**. Always defer a factor $[a,b)$ with $a<p<b$. All positions of deferred factors use raw rows. The [lifetime bound](rotation-index.md#1-compressing-the-collection-of-suffix-factorizations) still gives $M=O(N\log(2N))$ records. Only one extra factor per cut can need boundary corrections.

The following property is why we use this window geometry. Prepending letters repeatedly merges a prefix of the current nonincreasing factorization, possibly empty, into a new first factor. Consider the factorization at cut $p$. As $l$ moves left, those original factors it has swallowed form a growing prefix. All remaining factors of that suffix are unchanged. Any new factor reaching a position $i\ge p$ must straddle $p$, hence is deferred. As $l$ moves **right** through the allowed cuts, right-hand positions can therefore change from raw to a fixed materialized row at most once, in decreasing source order. Some positions stay raw throughout because the original factor was itself deferred. This argument uses the full suffix to $N$, before clipping at $r$.

On the left of $p$ every source is below $r$. Its membership depends only on the cut. On the right each record is present if its one-sided cut test holds and $i<r$. This separates all but a monotone sequence of pairs of thresholds.

## 2. A sampled square

At each canonical node of the sorted catalog let $K$ be its number of records and $B=\lceil\sqrt K\rceil$. Use two lists of events.

* On the first axis initialize at cut zero, then toggle individual records at their actual lifetime boundaries **strictly** between zero and $p$. Within a tie process right-hand records in decreasing source order, breaking same-source ties in reverse of the second list. Left toggles may be interleaved.
* On the second axis only right-hand records need activation, in increasing source order, with a fixed secondary order. All left records are already enabled on this axis.

Real queries take whole ties. Intermediate states may split them. Sample both prefix lengths at multiples of $B$ starting with zero, and pad the resulting grid to a square of power-of-two side $S=O(\sqrt K)$. It is enough to repeat the last sampled states. The code alternatively lets padded columns include remaining source events. Only the valid sampled rectangle is read. In sample coordinates a record is active precisely on a rectangle $[a,b)\times[c,S)$. Inactive rectangles may be dropped. A record varying on both axes has one interior row boundary and one interior column boundary. These pairs lie on a monotone decreasing chain, allowing ties after rounding.

It suffices to construct the **counts** at the sampled cells. For a real query round each prefix down and check membership of the fewer than $2B$ touched records. Recover the exact node count by the [two insertion lists](output-runs.md#3-local-grids-for-arbitrary-output-prefixes). Recover lengths and endpoints by the shared rank and selection trees. This correction uses true active ranks even when artificial states split ties.

## 3. Separate the axes

Recursively quarter a square only if some record varies on both axes inside it. Discard absent records. In the remaining order contract each maximal stretch of permanently present letters to its two endpoints, or a single letter if those are equal. Carry the original number of internal transitions minus the inequality of the two endpoints as a scalar addition to every cell of this square. This preserves the first and last letters, emptiness and all outside edges. Add the accumulated scalar only at the end. Previously contracted items stay permanent.

At depth $j$, the side is $d=S/2^j$. A mixed record requires both its boundaries to be **interior** to the square, so the number of splitting squares is $O(2^j)$ by monotonicity of the chain. Indeed along the chain the row and reversed column indices of the containing square can only increase, each at most $2^j-1$ times. The next level has at most four times as many visited squares. There are $O(dB)$ variable items in a square since every variation uses an event in one of two spans of at most $dB$ toggles. Contraction leaves at most two fixed items between variable ones and at the ends. Scan the compact parent once per child. Thus the lists have total size $O(K)$ per depth, including the initial scan. This argument would fail for unrestricted pairs of switches marking arbitrary grid points.

In a terminal square put fixed items and row-only items in list A, and the column-only items in B, retaining **common positions** in the compact order. Each item lives over one interval of its own axis. For every cell we need the run count in their sorted union.

## 4. Which edges appear in that union?

Put the same two virtual boundary positions in both lists. Give them distinct fresh colors. At a fixed cell the number of unequal adjacent pairs in the augmented union is the desired run count plus one, even for an empty word.

A gap in A joins consecutive active positions $u<v$ including the virtual ones. A gap in B joins $x<y$. These two gaps contribute exactly one union edge, from $\max(u,x)$ to $\min(v,y)$, if the former is strictly smaller. Otherwise they contribute nothing. Indeed the endpoints are active and neither list can supply an interior point. Conversely any union edge lies in exactly one enclosing gap of each list, taking the last active position at or before its left end and the first at or after its right end. Both endpoints belong to the union, proving equality. [Lean](../../Audit2026/Gaps.lean) proves both directions and uniqueness for arbitrary predicates on natural positions.

Sweep each axis independently, maintaining the current sorted positions. Insertions or deletions split or join gaps. A total of $V$ items gives $O(1+V)$ gap lifetimes, computed in near-linear time by predecessor and successor operations. Close and reopen as necessary, dropping zero-duration intervals. The sweep may pass through transient states at tied events.

Use the following disjoint tests, assigning tied endpoints to A. Retain the pair only when the two specified colors differ.

| Conditions | Edge |
| --- | --- |
| $x\le u,\ v\le y$ | $(u,v)$ |
| $u<x,\ y<v$ | $(x,y)$ |
| $x\le u<y<v$ | $(u,y)$ |
| $u<x<v\le y$ | $(x,v)$ |

An inequality of colors between lists splits into two strict order tests after ranking the alphabet. Each case thus requires at most four cross-list comparisons. Decompose satisfying pairs into disjoint complete bipartite graphs. For one test sort tagged values, arranging ties to implement strict or weak comparison. At each balanced split take the eligible left half of the first type and right half of the second type, then recurse within the halves. Each satisfying pair is emitted at its unique separating split. Apply subsequent tests recursively inside each emitted graph. Total vertex incidences and construction time are $\widetilde O(1+V)$ since each comparison costs a logarithmic duplication factor. Stream the graphs.

## 5. From intervals to a sparse product

Each matched pair contributes +1 on the Cartesian product of its two lifetimes. Represent an interval by its signed difference vector, +1 at its start and −1 at its end, omitting an end at $d$. For each complete bipartite graph take the sum of the left vectors and the sum of the right vectors. Their outer product is exactly the required rectangle difference matrix for that graph. Sum over graphs, take two prefix sums, subtract one for the virtual boundaries and add the saved contraction scalar. Signed cancellation requires a disjoint pair decomposition.

Write $I$ for total incidences. With a square multiplication method taking $O(d^\theta)$ time and near-quadratic space, put $H=\lfloor d^{(\theta-1)/2}\rfloor$. For a graph with one side of size at most $H$, enumerate the pairs directly, costing $O(IH)$ in total. Batch the remaining $O(I/H)$ graphs in groups of $d$, forming a matrix column and a matrix row for each graph. One dense product adds that batch. The tile cost up to logarithms is

$$
d^\theta + I d^{(\theta-1)/2}.
$$

Work space is near-linear in $V+d^2$ by streaming. Summing over the visited squares using Section 3 gives $\widetilde O(K^{(3+\theta)/4})$ for a catalog node. Strassen recursion has $\theta=\log_2 7$, with geometrically decreasing workspace on a depth-first path. All coefficients are small integers, and logarithmic depth bounds their growth polynomially. The [executable](algebra_grid.py) uses a constant-size classical base case.

## 6. Rectangular refinement

This section is analytical. It is independent of the executable square bound.

Fix rational $1<p<2$ (local to this section). Use $H=\lfloor d^{2-p}\rfloor$. The direct cost is $O(I d^{2-p})$. For every heavy graph aggregate its two sparse signed vectors by sorting the nonzero endpoints. Each pair of vectors has at most $2d$ entries after aggregation. Do not initialize a dense vector per graph.

Pack heavy graphs into consecutive batches with at most $\lfloor d^p\rfloor$ graphs and at most $4d^2$ nonzeros. Except possibly the last, each batch reaches the width cap or has at least $2d^2$ nonzeros. A full-width batch consumes $\Omega(d^2)$ incidences by the heavy threshold. Hence there are $O(1+I/d^2)$ batches. Their dimensions are $d\times d^p$ by $d^p\times d$, rounded and padded. In particular this accounts for tiles in which $I$ greatly exceeds $d^2$.

Use the rational-field instance of [Amanov, van den Berg and Zuiddam, Theorem 1.2 and Corollary 4.17](https://arxiv.org/pdf/2610.30054v1#page=2), following [Uznański](https://arxiv.org/abs/2610.10494v2). For any fixed $\delta>0$ the needed rectangular rank exponent is at most

$$
\rho=1+p+1/(4p)+\delta .
$$

Choose a fixed integer $b$ with $b^p$ integral and a rational bilinear identity of rank $R\le b^\rho$ at dimensions $(b,b^p,b)$. This uses the exact tensor-rank definition over the rationals. Restricting to powers with the needed denominator is harmless by padding from sufficiently large sizes with slack in $\delta$. Constants may depend on the target exponent. A fixed rational identity can also be found by dovetailing enumeration and checking its coefficients. No practical bound for this search is asserted.

**Space matters.** Dense inputs at the top level could be larger than quadratic. Pad the outer side to $b^h=\Theta(d)$, and let $s=\lfloor 2h/(1+p)\rfloor$. Iterate through the $R^{h-s}$ paths in the upper levels of the bilinear recursion, handling one path completely at a time.

1. Initialize the two encoded leaf inputs for this path, each of size $b^{(1+p)s}\le b^{2h}$. Scan the original sparse inputs of the batch. The high digits of an entry's indices determine a block at each upper level. Its coefficient is the product of the corresponding encoder coefficients along this path. Add the weighted entry to the slot indexed by the remaining low digits.
2. Multiply this dense pair by ordinary depth-first bilinear recursion in $\widetilde O(R^s)$ time and $O(b^{(1+p)s})$ working entries. Flattening along either input gives $R\ge b^{1+p}$ since every nonzero input induces a nonzero linear map on the other input.
3. Scan the $b^{2h}$ output coordinates, accumulating the corresponding low-digit entry with the product of the decoder coefficients selected by the high digits. Sum over all paths. This expands exactly the same multilinear computation as the full recursion.

The sparse scans and decoding fit since $b^{2h}=O(b^{(1+p)s})=O(R^s)$. Total time per batch is therefore $\widetilde O(R^h)$ and space $\widetilde O(d^2)$. Clear the finitely many denominators at one level so the identity computes $\Delta AB$ for a fixed positive integer $\Delta$. The full computation scales by $\Delta^h$, removed by one exact final division per entry. Each path uses logarithmically many constant-size linear maps, one scalar product per bottom multiplication and polynomially many additions. Integer magnitudes grow by only a polynomial factor in the original problem size.

Let $r=\max(4-p,\rho)$. A terminal square costs $\widetilde O(d^r+(1+V)d^{r-2})$. At side $d$ the sum is $\widetilde O(S d^{r-1}+K d^{r-2})$ by Section 3. Since $r>2$, sum geometrically to get $\widetilde O(K^{r/2})$. Equating $4-p$ with $1+p+1/(4p)$ gives $p=(3+\sqrt7)/4$. Take rationals arbitrarily near it and absorb logarithms and $\delta$ in the desired $\epsilon$. This gives the stated exponent $(13-\sqrt7)/8+\epsilon$.

## 7. Transfer to actual substring transforms

For either method the construction exponent exceeds one, so summing over the binary tree of catalog intervals and over window scales costs only polylogarithmic overhead. Retain $O(K)$ grid entries per catalog node. The catalog, rank trees and exact suffix index fit in near-linear space. At a real cut, the full raw cycle plus all materialized cycles still cover all possible active context-letter pairs. Thus [both context bounds](output-runs.md#2-obtaining-the-common-word-without-a-grid-of-all-starts) apply. The only extra boundary work is on a straddling factor, if it precedes the final clipped factor. Mark its first position and its last $\min(D-1,\text{length})$ positions in the same manner as for any deferred factor, where $D=\lceil\sqrt N\rceil$. If this is the clipped factor, its power groups already receive the corrections. This preserves the common residual word. We use the original strict ranks, ties, sentinel correction and prefix transfer unchanged.

Opening a view still costs $O(\sqrt m\log^5(2m))$ for BBWT and one fewer logarithm for either ordinary mode. After opening, the implemented arbitrary output interval count and selection bounds are $O(\sqrt m\log^{5/2}(2m))$ and $O(\sqrt m\log^{7/2}(2m))$ respectively. No preprocessing of all possible true transforms is needed.

## 8. Provenance and checks

[Kaplan, Sharir and Verbin, SoCG 2006, pp. 54–56](https://www.math.tau.ac.il/~haimk/papers/ksv-socg06.pdf#page=3) describe weighted color-pair sums via disjoint bicliques. Their Theorem 2.5(i) already gives the relevant square sparse-product bound. See also [Duraj et al., §5](https://arxiv.org/pdf/1908.11819v2#page=18) on range equal-pair queries, [Cardinal and Yuditsky, Theorem 8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/LIPIcs.ESA.2025.67/LIPIcs.ESA.2025.67.pdf#page=9) on dominance partitions and [Strassen's original algorithm](https://doi.org/10.1007/BF02165411). Our candidate contribution is the reduction of changing substring-transform adjacencies to these weighted intersections. The pivot and monotonicity are needed for BBWT. The cost and space argument for the rectangular specialization uses the cited recent preprint as an external theorem. Priority is unresolved.

```sh
python3 -B Audit2026/grid_check.py --extended
python3 -B Audit2026/rectangular_check.py
lake env lean -t0 -DwarningAsError=true Audit2026/Gaps.lean
```

The tests compare against literal rotations, inspect sampled states, force matrix products and test recursive multiplication. They do not measure asymptotic complexity. The Lean proof stops at the gap bijection. The tensor bound, sparse execution, catalog changes and full index are hand arguments.
