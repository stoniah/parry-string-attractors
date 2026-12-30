# Run counts and run selection inside substring transforms

30 December 2026 · [Implementation](output_runs.py) · [Checks](output_runs_check.py) · [Lean core](OutputRuns.lean) · [Log and priority](../../research/log/2026-12-30.md#2032-utc05--output-intervals-and-sliding-windows)

**31 December follow-up.** The [algebraic grid](algebra-grid.md) gives a faster construction for arbitrary substrings. The Python sentinel mode reserves `None` for the terminal symbol and now rejects it in the input.

There are two independent intervals. First choose a substring $T[l:r]$ of length $m>0$ and transform that substring. Then choose any interval $[x,y)$ **in its output**. Count the maximal equal-letter runs after clipping to that interval. Alternatively, ask for the endpoints and letter of the $j$-th run of the whole output. No earlier runs need to be reported.

The algorithms cover [the same three conventions](substring-runs.md) as the whole-output counter. For sentinel BWT we append a new smallest symbol before transforming. It occupies an output slot and counts as a letter. All output run counts use the linear order, including for circular BWT. All indices and run numbers start at zero.

## Proposed bounds

Write $L_v=\log_2(2v)$ and let $n$ be the length of the indexed text. Use constant-time letter comparisons and arithmetic on word-sized positions and counts. Each index serves one transform convention. Open a view once, then use it for any number of output queries.

| Index | Construction time | Index space in words |
| --- | ---: | ---: |
| Arbitrary nonempty substrings | $O(n^{3/2}L_n^{3/2})$ | $O(nL_n^4)$ |
| Sliding windows of a specified width $w$ | $O(nL_w^3)$ | $O(nL_w^2)$ |

Opening a length-$m$ view costs $O(\sqrt m\,L_m^5)$ for BBWT and $O(\sqrt m\,L_m^4)$ for circular or sentinel BWT. For the sliding index this states the cost at $m=w$. Trimming a window is allowed, as quantified in §4.

| Operation on an open view | Arbitrary substrings | Sliding windows |
| --- | ---: | ---: |
| Read an output letter | $O(L_m^2)$ | $O(L_w)$ |
| Count runs in any output interval | $O(\sqrt m\,L_m^{5/2})$ | $O(L_w)$ |
| Select a run by number | $O(\sqrt m\,L_m^{7/2})$ | $O(L_w^2)$ |

Thus even opening the view and selecting one run stays within the stated opening bound. An empty output interval has zero runs. The general index also saves work on repeated queries (§3). Sliding queries may arrive in any order. The text is static throughout.

```python
from output_runs import OutputIndex, SlidingIndex

x = OutputIndex("abacabad", "circular").open(1, 5)  # baca -> cbaa
assert x.count() == 3
assert x.count(1, 4) == 2       # baa
assert x.run(1) == (1, 2, "b")
assert x.count(3, 3) == 0

y = SlidingIndex("banana", 4, "bbwt").open(1, 5)  # anan -> nnaa
assert y.run(0) == (0, 2, "n")
assert y.access(3) == "a"
assert OutputIndex("abacabad", "sentinel").open(1, 5).access(3) is None
```

## 1. Transfer a prefix through a common subsequence

Suppose a base word $U$ and a desired output $V$ both arise from the same surviving word $Z$ by ordered lists of insertions. In either list entry $j$ inserts one letter in gap $g_j$, meaning after exactly $g_j$ survivors, where $0\le g_j\le |Z|$. Within a gap the order in the list is the order in the word. The inserted slot is $g_j+j$, strictly increasing with $j$.

The [whole-word identity](substring-runs.md#4-count-by-changing-gaps) adjusts the run count by replacing a gap's original adjacency with the internal and boundary adjacencies of its inserted block. To use the identity at an arbitrary prefix, we also need the contribution of **a partially visible last block**.

Let $F_W(p)$ count runs in the first $p$ letters of $W$. Write $A$ for the list producing $U$ and $B$ for the list producing $V$. Precompute two kinds of costs for each list.

* The full cost through each finished gap is the cumulative change to the run count. In gap zero use the first letter's contribution of one in place of its missing incoming edge. When a right survivor exists, subtract its old incoming cost and add the new one. In an empty residual word a nonempty first block starts a run.
* At every inserted position store the cost so far **within that gap**, counting only the incoming changes to the inserted letters. This excludes the edge to a right survivor. At the very beginning of the word the first incoming cost is one.

To find $F_V(p)$ let $j$ be the number of inserted slots of $B$ strictly less than $p$. There are $s=p-j$ survivors visible. Let $a,b$ count entries of $A,B$ respectively in gaps **strictly below** $s$. Then

$$F_V(p)=F_U(s+a)-\mathrm{full}_A(a)+\mathrm{full}_B(b)+\mathrm{tail}.$$

Here $\mathrm{tail}=0$ if $j=b$. Otherwise use the partial cost at inserted slot number $j-1$ of $B$. Indeed, both aligned prefixes end just after survivor $s-1$, or are empty for $s=0$. All earlier gaps have their right neighbor present. Deleting the old blocks and adding the new blocks accounts for both aligned prefixes. The remaining visible insertions belong to gap $s$ and have no right neighbor in the prefix. This also covers a cut inside the last gap, or removal of every base slot.

All offsets use binary searches. To read survivor $i$, look up slot $i+|\{j:g^A_j\le i\}|$ in $U$. To read $V[p]$, first test for an insertion at $p$ and otherwise subtract the number of preceding insertions to obtain its survivor index. Computing the costs requires only a constant number of survivor reads per entry. Afterward a prefix query uses one base prefix and logarithmic additional work. [Lean](OutputRuns.lean) verifies the aligned-prefix identity with an arbitrary visible tail and proves the length calculation.

For $x<y$ the requested count is $1+F_V(y)-F_V(x+1)$. The extra one starts a new run at $x$ even when the interval starts inside a longer run. Run $j$ begins at the first $p$ with $F_V(p+1)>j$. Two binary searches locate the beginning and the next beginning, using $|V|$ for a missing successor.

## 2. Obtaining the common word without a grid of all starts

Work in one input window of length $N$, with $L=L_N$ and context depth $D=\lceil\sqrt N\rceil$. Use the [catalog of temporary rows](substring-runs.md#1-a-catalog-of-temporary-rows). Its $M=O(NL)$ records are ordered by length-$D$ context, emitted letter, and a stable identifier. Each record describes a source position $i$ and a lifetime of left endpoints $[a,b)$. At cut $l$ each position $i\ge l$ has exactly one active record. Filtering also by $i<R$ gives the base word $U$ in catalog order. Use $R=r$ for arbitrary substrings and possibly $R>r$ for sliding windows.

Whole stored factors use their true cyclic rows. Deferred factors use raw rows from the whole window. Ordinary BWT uses only raw rows. The [lifetime lemma](rotation-index.md#1-compressing-the-collection-of-suffix-factorizations) bounds the sum of stored lengths by $O(NL)$ and the number of deferred factors at any cut by $O(L)$. We need to find the exceptional letters in $U$ efficiently even when $l$ was never sampled.

### Two different applications of the context bound

List once all contexts with two or more possible emitted letters, and all their distinct letter intervals in the catalog. There are $O(NL^2/(D+1))$ such intervals. To see this, take the multiset consisting of the full raw cycle once and every stored cycle once, regardless of lifetime. This is a union of complete cycles of total length $O(NL)$. Splitting a raw row's lifetime can duplicate its record but cannot introduce a new context-letter pair. In a context having $d\ge2$ distinct letters, at least $d-1\ge d/2$ occurrences disagree with its mode. Apply the [cyclic halving bound](optimal.md#2-few-rows-need-exact-ranks) to this multiset.

For an actual base word, count the active records in each listed interval by rank differences. Choose a **local** most common letter and enumerate only the other positions, by selection. There are $O(NL/(D+1))$ such positions. Indeed, enlarge this particular slice to the full raw cycle plus all stored factors active at $l$, of total length at most $2N$. The optimum predictor on the slice makes at most as many errors as the restriction of the predictor on the enlarged multiset. The globally possible letter intervals and the locally emitted exceptions therefore have different bounds.

### Correcting the boundaries

Delete the nonmodal positions, the fringe $[r,R)$, and the same [boundary sites as before](substring-runs.md#3-delete-down-to-a-common-word). For BBWT take each whole deferred factor before the clipped tail and each Lyndon power group of that tail. In each such block mark the first position and up to $D-1$ terminal positions. For the other modes use the single block $[l,r)$. A surviving position has the correct context and predecessor, and all survivors of the same context emit one letter. The survivors give the same word in the base and true order.

Recover the base positions by catalog rank. Recover the actual positions by the [exact rank procedures](substring-runs.md#exact-ranks-for-each-convention), adding the extra sentinel row where required. For tied strict ranks, put all returning copies before tied survivors, using a common gap. This is valid because tied periodic keys have the same letter. The implementation shares `Catalog._edits` with the older count algorithm.

There are $O(\sqrt N L)$ exceptional positions plus $R-r$ deletions. The exact ranks cost $O(L^4)$ each for BBWT and $O(L^3)$ for the ordinary modes. With catalog rank and selection in $O(L^2)$ time or better, the two context scans and §1's costs fit the opening bounds. The additional fringe cost on the sliding path is $O((R-r)L)$ because fringe positions only leave the base. The insertion tables use $O(\sqrt N L+R-r)$ words. Temporary storage for scanning one context is bounded by the number of globally possible mixed letter intervals.

## 3. Local grids for arbitrary output prefixes

We still need the base prefix function $F_U$. A scalar for the entire base word cannot reveal which runs lie in a prefix. We store a grid of summaries at every canonical catalog interval, with the grid spacing chosen separately in each interval.

The following argument is useful beyond transforms. Take $M$ ordered colored records, each with a time interval $[a,b)$ and a source coordinate $i$. Keep a record exactly if $a\le l<b$ and $i<r$. Assume an oracle for active rank (including ranks of absent coordinates) and active selection. In this application use the [shared rank trees](substring-runs.md#rank-and-select-shared-by-the-grid), which take $O(NL^3)$ construction time and words. They support both operations in $O(L^2)$ time. The order used here is the fixed catalog order.

### Construction

Bisect the catalog recursively. In a node of $K$ consecutive records:

1. Sort birth and death events by time, then local record number. Separately sort records by source position, then local record number. Write $a',b',i'$ for the zero-based ordinals of a record's birth, death and source in these arrays.
2. Let $t$ count events with time at most $l$ and $y$ count sources below $r$. Membership is exactly
   $$a'<t\le b'\quad\text{and}\quad i'<y.$$
3. Take $B=\lceil\sqrt K\rceil$. For the multiples of $B$ in $[0,2K]$ and $[0,K]$ respectively, store the summary of the word with those two prefix lengths. A summary contains its length, endpoint letters and run count, or the empty marker. **Ties may split at a grid point.** The ordinal predicate still defines a word even when no real query would select it.

There are $O(K)$ entries. For one sampled time prefix, start with all time-eligible records in a doubly linked list in catalog order. Remove records in decreasing source order until the source prefix is empty. A deletion costs constant time by replacing its incident edges with the possible new adjacency. Save every sampled threshold along the way. Each grid row thus costs $O(K)$ time, and the node takes $O(K^{3/2})$ including sorting.

Summed over a balanced binary tree the time is $O(M^{3/2})$ by geometric decay and space is $O(M\log(2M))$. The code scans tiny nodes directly.

### Correcting one complete node

Round $t,y$ down to multiples $s,u$ of $B$. Any record that changes must have birth or death ordinal in $[s,t)$ or source ordinal in $[u,y)$. This [Lean implication](OutputRuns.lean) holds also at equal coordinates. Enumerate these fewer than $2B$ entries, sort by catalog position, deduplicate and compare both membership tests.

Let $o$ be the active rank of the node's left boundary. Process the changed positions $p$ in increasing order. If $j$ earlier positions were added to the sample, then

$$g=\operatorname{activeRank}(p)-o-j$$

counts common positions strictly before $p$. Record $(g,\mathrm{letter})$ on the old side for a removal, or on the new side for an addition. A common letter at index $i$ is obtained by active selection at $o+i$ plus the number of additions in gaps at most $i$. Thus the [two-list run identity](substring-runs.md#4-count-by-changing-gaps) recovers the node's exact count from its sampled count. Obtain its length and endpoint letters by rank and selection. Empty nodes are detected by equal boundary ranks. This costs $O(\sqrt K L^2)$ time.

### Prefixes and repeated calls

Select the last active slot in the requested nonempty prefix and decompose the catalog up to that slot into complete nodes and possibly one small partial leaf. Merge summaries in order, subtracting one for matching letters across a boundary between nonempty words. There are constantly many nodes per depth, so the sum of their square-root sizes is $O(\sqrt M)$. This gives the $O(\sqrt N L^{5/2})$ prefix bound because $M=O(NL)$.

Each view saves completed summaries in a private, lazily allocated tree. For $p\ge1$ prefix calls on a single view, at depth $j$ at most $O(\min(2^j,p))$ distinct complete nodes need correction. Their sizes are $O(M/2^j)$ up to rounding. Summing the geometric series on either side of $\log_2 p$ gives total time

$$O\left((\sqrt{M\min(p,M)}+p)L^2\right).$$

This includes prefix navigation and selection. The cache uses $O(\min(M,pL))$ additional words. Two simultaneous views can have different active sets and never share corrected values.

### Length-sensitive indexing

As in the [whole-output construction](substring-runs.md#5-costs), for each power of two $w$ through the first one at least $n$, use text windows $[jw,\min(n,(j+2)w))$. Choose the least $w\ge m$ and $j=\lfloor l/w\rfloor$. The selected window contains the query and has $N\le4m$. Each scale covers at most $2n$ source positions with multiplicity. Per window, preprocessing is $O((NL)^{3/2}+NL^3)$ time and $O(NL^3)$ words. The first term sums geometrically over scales, and $nL_n^4=O(n^{3/2}L_n^{3/2})$. This proves the claimed total bounds. The table charges the retained index separately from the space of any open views.

## 4. A monotone path removes the grids

Suppose a window of length $N$ has a prescribed nondecreasing right endpoint $f(l)$ at every left endpoint, with $l<f(l)\le N$. A record with lifetime $[a,b)$ and source $i$ is now active over just one possibly empty interval,

$$[\max(a,\min\{l:f(l)>i\}), b),$$

where a missing minimum is $N$. This follows immediately from monotonicity and is [checked in Lean](OutputRuns.lean). Sweep the event times and save a persistent tree root for each $l$. A node holds the number of active rows and their run summary. Each record changes at most twice. Copying a search path costs $O(L)$, so the additional cost is $O(ML)$ words and time. The shared catalog and underlying substring rank index take $O(NL^3)$ time and $O(NL^2)$ words. The general two-dimensional rank trees and local grids are unnecessary on this path.

One root now handles base rank, selection and prefix summaries in $O(L)$ each. Binary search for a run uses $O(L)$ prefixes. The time for choosing actual rows and inserting them is the same as in §2. For $r\le f(l)$ use base endpoint $R=f(l)$ and drop the final $f(l)-r$ source positions. The requested transform still uses $r$ when its cycles and exact ranks are determined.

For width $w$ use just the windows of size up to $2w$ starting every $w$ positions, and $f(l)=\min(l+w,N)$ locally. In the chosen window a query with $m\le w$ pays

$$O(\sqrt w L_w^5 + (w-m)L_w)$$

to open in BBWT mode, or one fewer logarithm on the first term for ordinary BWT. Subsequent costs are independent of the trim. This includes all widths within $\lceil\sqrt w\rceil$ of $w$ at the same asymptotic opening cost. Summing construction over a single scale proves the sliding bounds.

This is compatible with the [conditional barrier](run-product.md#5-conditional-tradeoff). That reduction uses two independent input endpoints. The arbitrary index retains the square-root query exponent, and the sliding index pays the square-root opening cost once per transformed substring.

## Checks and precedents

From the repository root, `sh check.sh` runs the smoke tests and creates the Lean dependency. To run the extended comparisons separately use `python3 -B BBWT/notes/output_runs_check.py --extended`. The checks include all output intervals of short transformed substrings, repeated queries on the same view, arbitrary tied lifetimes, empty survivors, clipping through insertion blocks, nondecreasing paths, and recovery of the [matrix product](run-product.md) via the anchor output intervals.

[Wavelet Trees Meet Suffix Trees, §§3.5.2–3.5.3](https://arxiv.org/pdf/1408.6182#page=25) reports the full sentinel substring run-length encoding in time proportional to the number of runs times a logarithm. This can win on few-run outputs. Our count and selection bounds are independent of the total run count. [Bannai et al.](https://koeppl.github.io/bin/paper/infcomp24bbwt.m.pdf) study self-indexing a given BBWT. Here the transform itself depends on the interval. The [research log](../../research/log/2026-12-30.md#2032-utc05--output-intervals-and-sliding-windows) records the broader priority search.

The prefix formulas and local membership lemmas have Lean proofs. The data structures, context arguments and time and space analyses are hand proofs. These are research drafts. The Python implementation is for checking the algorithms and does not establish a practical crossover point.
