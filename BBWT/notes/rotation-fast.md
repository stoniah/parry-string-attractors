# All BBWT run counts from the two factor stacks

31 December 2026 · [Implementation](rotation_fast.py) · [Checks](../../Audit2026/rotation_fast_check.py) · [Original proofs and audit](../../Audit2026/rotations.md)

**Priority correction, 31 December.** An [earlier dated repository](../../Audit2026/rotation-priority-update.md) gives the cyclic minority argument and claims a deterministic $\widetilde O(n+d^{4/3})$ algorithm for all rotation run counts, with $d$ the primitive-root length. We withdraw any claim to the first uniform subquadratic solution. Our [follow-up audit](../../Audit2026/rotation/README.md) supports the stronger bound under the stated index assumptions and documents a terminal-key correction.

**Proposed theorem.** Given a word $T$ of length $n\ge1$ over an arbitrary totally ordered alphabet, compute the number of linear BBWT runs for each left shift in deterministic

$$O\big(n^{3/2}\log^{5/2}(2n)\big)\text{ time and }O(n\log(2n))\text{ words}.$$

We charge unit cost for comparing letters and for ordinary arithmetic, including quotient and remainder, on words of $O(\log(2n))$ bits. The output is $n$ counts. A scan suffices to find all minimizers. This result is a hand proof, without end-to-end formal verification.

[Badkobeh, Bannai, I and Köppl, §4, Theorems 3–4](https://link.springer.com/article/10.1007/s00224-025-10235-w) already use the two Lyndon trees and a global sorted order of rows with activity intervals. Their height-dependent methods can be faster on shallow trees. The point here is a uniform worst-case bound even when the height is linear. We never store the complete row history of a long factor that vanishes quickly.

The proof uses the [context and interval arguments](optimal.md) and extends the [suffix lifetime accounting](rotation-index.md#1-compressing-the-collection-of-suffix-factorizations) to both stacks. It requires no substring clipping, query for a minimum suffix, or selection of the row at an output offset.

## 1. The two sides of a cut

Write $\lambda=\log_2(2n)$. Use suffix ranks of $TT$ to rotate the input to a least rotation $W=P^e$ with $P$ Lyndon. Equal length-$n$ prefixes at candidate starts mean identical rotations. Undo this initial shift in the answer. At cut $t=0,\ldots,n-1$, take the Lyndon factors of the two parts $W[t:n]$ and $W[0:t]$, in that order. This gives the true nonincreasing factorization, even for powers, by [the cut argument](optimal.md#1-rotations-as-edits-to-a-partition). Each factor $[l,r)$ contributes one row per position $i$ inside it with key $(W[i:r]W[l:i])^\omega$ and the preceding letter in the cycle. Sorting the combined multiset gives BBWT. Tied rows emit the same letter.

Sweep the prefix factor stack forward and undo the suffix stack in reverse. Each stack creates one surviving interval per push, removing each at most once. Enumerate the $O(n)$ occurrences of factors together with their half-open lifetimes $[b,e')$ in cut time. In the prefix stack a factor is created when its right endpoint is reached, so $b=r$. A suffix factor is last seen at its own start, so $e'=l+1$. Record removal and insertion separately even if the same singleton moves between sides. No bound on a single edit is needed.

For $m=r-l$ and $s=e'-b$, store all $m$ rows when $m\le s$. Otherwise put just the interval in a **deferred** list at each of its $s$ cuts. Charge a prefix factor at its first $\min(m,s)$ cuts, a suffix factor at its last $\min(m,s)$ cuts. Each deferred appearance is charged.

At a cut, move away from the seam, separately in each direction. Every charged factor has its nearer edge at distance strictly less than its length. If the preceding charged factors have reached distance $d$, the next starts at distance at least $d$ and has length at least $d+1$. The new distance is at least $2d+1$. Thus there are at most $\lfloor\log_2(t+1)\rfloor+\lfloor\log_2(n-t+1)\rfloor$ charges. This gives $O(\lambda)$ deferred intervals per cut and a total of $O(n\lambda)$ stored rows and deferred entries.

## 2. Strict rank without storing the whole row history

**Comparisons.** Build the [doubling ranks](optimal.md#comparisons-and-range-counts) for $W$ and a floor-log table. For two equal-length substrings of positive length $d$, compare the pairs of ranks at the first and last $2^{\lfloor\log_2 d\rfloor}$ letters. These pieces cover the substrings. Any overlap is already equal when the second rank is inspected.

To compare a raw piece $A$ with a periodic row of period $p$, first compare up to $p$ letters using at most two such tests, splitting at a wrap. If these letters agree and $|A|>p$, return the sign of the comparison of $A[p:]$ with $A[:-p]$. At the first disagreement the earlier letter is still correct, by agreement up to that point. To compare two periodic rows of periods $p\le q$, use at most $p+q$ letters by Fine–Wilf, or stop at a shorter requested depth. The longer-period row provides at most three raw pieces. Thus a comparison takes $O(1)$ time. The ordinary finite comparisons building the stacks may still use $O(\lambda)$ time.

**Rectangles.** In the suffix-array segment tree, augment each merged list of text starts with the number from its left child in every prefix. At the root, the list is exactly $0,\ldots,n-1$. Given a start range, its two offsets in a parent determine both child ranges in constant time by these counts and subtraction. Descend only where the suffix-rank range partially intersects a node. Read counts and extreme starts directly in fully covered nodes. There are $O(\lambda)$ visited nodes, with $O(n\lambda)$ words for the tree.

**One deferred interval.** Use the [dyadic correction algorithm](optimal.md#where-a-wrap-can-change-the-answer) unchanged. Ordinary suffixes supply the initial strict count. In each band only starts matching the leading $h$ letters can cross the comparison threshold at the wrap. Their span is less than $h$, so they form one progression. Moving a step to the left prepends a fixed string to both kinds of keys. Hence each sequence is monotone and one binary search per sequence suffices. Preparing the suffix bounds, finding the progression and both searches now take $O(\lambda)$ per band, or $O(\lambda^2)$ including all preparation. Comparison sorting of the doubling tables costs $O(n\lambda^2)$ time.

**Stored rows.** Sort the $M=O(n\lambda)$ stored rows once by full key. Let $k$ be the lower bound of a query key in this list. Form two arrays in list order of their births and exclusive ends. The number of active strictly smaller stored keys is

$$\#\{j<k:b_j<t+1\}-\#\{j<k:e'_j<t+1\}.$$

Use a binary [wavelet matrix](https://repositorio.uchile.cl/bitstream/handle/2250/133661/The-wavelet-matrix.pdf) for each array. Its digits encode values $0,\ldots,n$, including end time $n$. At each level stably place zero digits before ones. Beginning with $[0,k)$, follow the digits of $t+1$ from high to low. At a one digit, count the zeros in the current range and follow the ones. Otherwise follow only the zeros. This counts the first smaller digit exactly once and excludes equality. Prefix one counts at both endpoints and the level's zero total determine the new range.

Pack $w=\lfloor\log_2 n\rfloor+1$ digits per word with a count preceding each block. Decode the partial block serially in $O(w)$ time. Powers of two can be tabulated once. Each level uses $O(1+M/w)$ words including padding. The two matrices take $O(n\lambda)$ words, $O(n\lambda^2)$ construction time and $O(\lambda^2)$ query time. This replaces copying each stored row to logarithmically many time nodes. No constant-time population count is assumed.

**Source lookup.** For each source position store its stored intervals ordered by birth. Check the current deferred list first. If none covers the position, the latest stored birth at or before $t$ is active since lifetimes covering a given position are disjoint and exhaustive. This uses $O(\lambda)$ time and $O(n+M)$ total list space, counting the $n$ list headers. Add the strict count of each deferred factor to the stored count. The current exact rank therefore costs $O(\lambda^3)$, independent of the number of changes since the last rebuild.

## 3. Balancing the sweep

Use the [active catalog of short contexts](optimal.md#4-maintaining-one-block-of-rotations) with

$$D=\min\{n,\lceil\sqrt{nw^3}/16\rceil\},\qquad B=4\lfloor n/D\rfloor.$$

Use integer square root of $nw^3-1$, divide by 16 rounding down and add one before clipping. Thus $BD\le4n$. Each completed block, including its crossing edit, consumes more than $B$ insertions and removals. A giant crossing edit is applied to the interval array and its result is the next base. This gives $O(1+n/B)$ blocks. Sorting the catalog of at most $n+BD$ rows, finding the changed descriptors and updating the tree cost $O(n\lambda)$ per block with constant-time context comparisons. Construction of all factor edits is paid once.

At each cut at most $E=O(n\lambda/(D+1))$ active rows differ from their context's median by the [halving bound](optimal.md#2-few-rows-need-exact-ranks). The flagged tree traversal, binary searches for letter ranges, active selections, pure stretches and sorting exceptional ranks together cost $O((1+E)\lambda)$. Each exception uses the **current** source owner and strict rank in §2. There is no scan of the edits in this call. Equal ranks fill consecutive equal-letter slots, with all remaining slots filled by the median.

Summing gives

$$O\left(n\lambda^2+(1+n/B)n\lambda+n\left(1+\frac{n\lambda}{D+1}\right)\lambda^3\right).$$

Eventually $D=\Theta(\sqrt{n\lambda^3})$ and $B=\Theta(\sqrt{n/\lambda^3})$. Both leading terms are $O(n^{3/2}\lambda^{5/2})$. Clipping at small $n$ leaves the asymptotic bound unchanged. Only the current block, the two stacks' history, the fixed indexes and the answer are needed at once.

## 4. A check on powers

For Lyndon $P$ and $e\ge2$, the profile of $P^e$ repeats the **first $|P|$ entries for $P^2$** exactly $e$ times. At a nontrivial cut $P=UV$, the factors are those of $V$, then $e-1$ copies of $P$, then those of $U$. Every additional full copy increases only the multiplicities of existing keys. The same holds at copy boundaries. Deleting the two clipped parts leaves a subsequence with the run count of $\mathrm{BBWT}(P)$, so no cut improves on shift zero. This uses the standard multiset properties in [Biagi et al., Lemma 1](https://iris.univr.it/retrieve/232f5f3e-c471-468a-91b5-94d997fda02e/1-s2.0-S0304397524006212-main.pdf#page=3). Treat it as a corollary.

The primitive root alone can give a wrong minimizer for the power. The profile of `aabb` is $(4,3,2,3)$, whereas `aabbaabb` gives $(4,5,6,5)$ twice. The code handles powers directly without this shortcut.

Run `python3 -B Audit2026/rotation_fast_check.py --extended` from the repository root. See the [audit](../../Audit2026/rotations.md) for counts, earlier algorithms and limitations.
