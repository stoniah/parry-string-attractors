# A subquadratic algorithm for the optimal BBWT rotation

Research draft, 30 December 2026 · [Algorithm](optimal.py) · [Interval ranks](cycle_rank.py) · [Tests](optimal_check.py) · [Lean lemmas](Optimal.lean) · [Research log](../../research/log/2026-12-30.md#1932-utc05--optimal-bbwt-rotation)

**Priority correction, 31 December.** An [earlier dated repository](../../Audit2026/rotation-priority-update.md) gives the cyclic minority argument and claims a deterministic $\widetilde O(n+d^{4/3})$ algorithm for all rotation run counts, with $d$ the primitive-root length. We withdraw any claim to the first uniform subquadratic solution. The stronger algorithm still needs a proof audit.

> **Follow-up.** The [substring rank index](rotation-index.md#4-faster-optimal-rotation) improves the rotation time to $O(n^{3/2}\log^5(2n))$ using $O(n\log^2(2n))$ words. The proof here also handles more general interval edits.

**31 December update.** [Badkobeh, Bannai, I and Köppl, journal extension §4, Theorem 4](https://link.springer.com/article/10.1007/s00224-025-10235-w) already give a height-dependent exact sweep, including a global eBWT with row lifetimes. With $h$ the larger Lyndon-tree height the alternatives are $O(nh\log n)$ time with linear space and $O(nh\log\log n)$ time with $O(nh)$ space. Linear height remains possible. See the [audit](../../Audit2026/rotations.md) and the [later direct sweep](rotation-fast.md), which gives a height-independent $O(n^{3/2}\log^{5/2}(2n))$ bound for rotations.

How few runs can a bijective Burrows–Wheeler transform have if we choose where the word starts? [Badkobeh, Bannai and Köppl, §4](https://arxiv.org/pdf/2406.16475#page=6) ask for subquadratic time. [Bannai, Köppl and Lipták’s survey, §5.5 and open questions](https://drops.dagstuhl.de/storage/01oasics/oasics-vol131-manzinis-festschrift/html/OASIcs.Manzini.2/OASIcs.Manzini.2.html) asks this for primitive strings. Here is the partition approach developed in this project.

**Theorem.** For a length-$n$ word $T$ over any totally ordered alphabet, compute all $n$ counts

$$R_i=\rho(\operatorname{BBWT}(T[i:n]T[0:i])),\qquad 0\le i<n,$$

in deterministic $O(n^{5/3}\log^4(2n))$ time and $O(n\log(2n))$ words of space. Here $\rho$ counts maximal runs of equal letters in the linear output. The model charges constant time for letter comparisons and arithmetic on indices and counts of $O(\log(2n))$ bits. The theorem includes powers. Selecting a minimizing shift takes a final scan.

The key is to sort rows only approximately for most positions. Within a group sharing a long prefix, predict one output letter for the entire group. A counting argument bounds the number of wrong predictions for **every** rotation. For these exceptions, recover exact ranks by counting rows separately in the factors that changed since the last rebuild.

For example, the word `aaabaabaaabaabb` from [the original question](https://arxiv.org/pdf/2406.16475#page=6) gives the following profile in left-shift order.

```text
shift    0  1  2  3  4  5  6  7  8  9 10 11 12 13 14
runs     6  7  9  8  8  9  8  6  7  9  8  8  9  6  3
```

## 1. Rotations as edits to a partition

Use half-open intervals. A partition of a fixed text $W$ into intervals gives one row per position $i$. For $i$ in $[l,r)$ its key and emitted letter are

$$K_i=(W[i:r]W[l:i])^\omega,\qquad c_i=W[i-1]\text{ if }i>l,\quad c_l=W[r-1].$$

Read the letters in increasing lexicographic order of the infinite keys. Equal keys have the same letter, as seen at the end of a common multiple of their periods. Thus tie order never matters. With the nonincreasing Lyndon factorization as the partition this is exactly BBWT. Rearranging whole intervals leaves the row multiset unchanged.

Take $W$ to be a least rotation of $T$, found from suffix ranks of $TT$ restricted to starts below $n$. An equal length-$n$ prefix gives the same rotation, so finite suffix tie breaking is safe. Write $W=P^e$ with $P$ Lyndon. At cut $i$ concatenate the factorizations of $W[i:n]$ and $W[0:i]$. This is the factorization of that rotation. In fact, a proper nonempty suffix of $P$ has every factor greater than $P$, since its last factor is itself a proper suffix of $P$. A proper nonempty prefix of $P$ has every factor smaller than $P$, since its first factor is a proper prefix of $P$. Whole copies of $P$ fit between. This also handles cuts on copy boundaries, empty pieces, and $e=1$. The decomposition for Lyndon words and the linear total number of changes are from [Badkobeh et al., Theorem 3](https://arxiv.org/pdf/2406.16475#page=7).

For implementation, build all prefix changes by appending one letter to a stack and merging it with the last factor while the latter is strictly smaller. A concatenation of two Lyndon words in strictly increasing order is Lyndon. On termination the list is nonincreasing, proving the update by uniqueness. Build suffix changes by prepending in reverse position order, merging while the new left factor is strictly smaller than its right neighbor. Undo these suffix updates as the cut advances. Each sweep pushes once per position and pops at most as many times. Thus the sum of removed and inserted interval counts is $O(n)$, even if a single step changes many intervals. Finite substring comparisons below cost $O(\log(2n))$.

We prove the stronger partition statement. Given $O(n)$ successive edits of total size $O(n)$, each replacing listed intervals by a partition of their union, compute the run count before and after each edit within the theorem's bounds. Intervals may be equal in content or imprimitive. The implementation uses `partition_profile`. The case $n=0$ is handled separately by `profile`.

## 2. Few rows need exact ranks

Fix any one partition. A depth-$d$ context is the first $d$ letters of a row key, possibly wrapping around its interval many times. Group equal contexts. In each group select a most frequent emitted letter, with arbitrary consistent tie breaking. Let $M_d$ be the total number of rows disagreeing with their group selection.

**Lemma.** $(D+1)M_D\le n\lfloor\log_2 n\rfloor$ for every $D\ge0$.

First, $M_d$ cannot increase with depth. A refined group could always keep its parent's prediction. For the other direction of extension, fix one of the $n$ cyclic endpoints and look at the $d$ letters immediately before it. This indexes the rows of depth $d$ bijectively, by shifting starts within each cycle. Let the mass at this endpoint be the number of occurrences of those $d$ letters across the cycles, one occurrence per matching start. At depth zero it is $n$. Increasing $d$ by one **on the left** restricts this class to occurrences with a specified preceding letter. If the letter disagrees with the chosen mode, this subgroup has at most half the mass, since the modal subgroup is disjoint and at least as large. Mass always stays positive. Thus each endpoint pays for at most $\lfloor\log_2 n\rfloor$ disagreements. Summing over endpoints gives $\sum_{d=0}^D M_d\le n\lfloor\log_2 n\rfloor$. Monotonicity under right refinement proves the claim.

The implementation chooses the upper median after ordering the group's **letters**, which is convenient for selecting positions. A strict majority is always the median. Otherwise at least half the group would disagree even with a mode. Therefore the number $E$ of nonmedian rows is at most $2M_D$. This argument uses no bound on alphabet size or longest common prefix.

**Audit note, 30 December 2026.** [The formal derivation](../../Audit2026/Context.lean) now proves the modal bound from shift invariance of the list of states. There is a stronger information-theoretic consequence of [Feder and Merhav, Theorem 1](https://www.eng.tau.ac.il/~meir/articles/16%20Relations%20Between%20Entropy%20and%20Error%20Probability.pdf). Choose a uniform row endpoint and reveal the $D+1$ preceding letters from right to left. At step $d+1$ the minimum error probability is $M_d/n$ by shifting starts. Conditional entropy in bits is at least twice this error. Indeed if the largest conditional probability is $p\ge1/2$, merge the other outcomes and use binary entropy concavity. If $p\le1/2$, entropy is at least $-\log_2 p\ge2(1-p)$. The entire block has at most $n$ outcomes. The chain rule gives $2(D+1)M_D\le 2\sum_{d=0}^D M_d\le n\log_2 n$. A binary de Bruijn cycle of order $D+1$ attains equality. This sharper argument is informal. The algorithm uses the earlier elementary bound.

## 3. Strict rank among the rotations of one interval

We need an index on the fixed $W$. Given an interval $[l,r)$ and an external infinite key $Q$ specified by a row of **any** interval of $W$, count the starts $i$ in $[l,r)$ with $K_i<Q$. The query costs $O(\log^3(2n))$, including preparation. Here and below sorting uses comparisons and no fingerprints.

### Comparisons and range counts

Store ranks of the substrings of lengths $1,2,4,\dots$ truncated at the text end, by doubling and sorting pairs with a smaller sentinel for missing halves. This takes $O(n\log^2(2n))$ time and $O(n\log(2n))$ words. Greedy descending powers give a longest common extension up to a specified cap in $O(\log(2n))$.

To compare a raw substring with an equal-length prefix of a periodic row of period $p$, first compare up to $p$ letters. This takes at most two ordinary substring comparisons, even at a shifted phase. If more are needed and the first period matched, compare the raw substring with itself shifted by $p$. At the first failure of periodicity, the earlier raw letter is exactly the expected letter. For periods $p\le q$, comparing the first $p+q$ letters suffices by Fine–Wilf. Split the longer-period row at its wraps and perform the preceding test on each raw piece, advancing the shorter row's phase. There are at most three pieces. A shorter requested context simply caps the comparison. Thus all these comparisons take $O(\log(2n))$.

In a segment tree over the ordinary suffix array, store a sorted list of starts at each node. A suffix-rank interval and a start interval specify a rectangle. Its count and extreme starts take $O(\log^2(2n))$ time by binary search in the canonical lists. The lists take $O(n\log(2n))$ space and can be built by merging.

### Where a wrap can change the answer

Start by counting ordinary finite suffixes $W[i:n]<Q$ for $l\le i<r$, using binary search in the suffix array and a rectangle. A finite proper prefix is smaller. Group the starts by powers of two $h$ with

$$h\le r-i<2h.$$

In a band, discard from further consideration starts where $W[i:i+h]$ differs from the first $h$ letters of $Q$. For these, both comparisons are decided before any wrap. For the remaining starts find the suffix-array interval matching this prefix by two binary searches. Intersect with

$$[\max(l,r-2h+1),r-h+1)$$

by a rectangle query. Its starts form a single arithmetic progression, recovered from their count and extremes. This is the standard short-window occurrence fact, see [Kociumaka et al., Fact 1.1](https://arxiv.org/pdf/1311.6235#page=2). Indeed the starts span less than $h$. If two consecutive gaps $a,b$ differ, they are periods of the matched word with $a+b<h$. Fine–Wilf gives period $\gcd(a,b)$. The three overlapping occurrences are aligned at this period, so the larger gap contains another occurrence, a contradiction.

For a progression of at least two starts with step $s$, moving from a later start to its preceding start prepends the same word $A=Q[0:s]$. This holds both for ordinary finite suffixes and for the real keys, since the continuation from $r$ within the given interval is fixed. Each sequence in this direction has form $X,AX,A^2X,\dots$. It is monotone, possibly constant, as prepending preserves lexicographic comparisons. Consequently binary search counts keys strictly below $Q$ in either sequence, checking the endpoints to decide direction. Subtract the ordinary count on the progression and add the cyclic one. Empty and one-element progressions are immediate. There is no need to identify the exact locations of longer matches within a band.

There are $O(\log(2n))$ bands with $O(\log^2(2n))$ work apiece. The implementation in [cycle_rank.py](cycle_rank.py) shares the query's suffix-array intervals across calls on different factors.

## 4. Maintaining one block of rotations

Choose $b=\lceil n^{1/3}\rceil$, edit budget $B=4b$, and depth $D=b^2$. Charge an edit its total removed and inserted interval count, at least one unit. Accumulate edits in a block until the next would exceed $B$. Apply that crossing edit directly to the partition and make its resulting state the next block's base. This even handles a single edit larger than $B$. Each completed block together with its crossing edit consumes more than $B$ of the total edit weight. Hence there are $O(1+n/B)$ blocks. An array of interval ends indexed by starts suffices to reconstruct each base in $O(n)$.

**Exact ranks on demand.** Sort the $n$ base rows by their full keys. For a current query key $Q$, take its strict rank in this sorted list, subtract the interval ranks of every removal so far in the block and add the ranks of every insertion. The multiset counts telescope, even if an inserted interval later disappears. This costs $O((1+B)\log^3(2n))$ per query. To find the current full key of a position, use the most recently inserted interval covering it, or its base interval if none did. This lookup costs $O(1+B)$. It is essential because a row may keep its short context while changing its full key.

**Keeping short contexts current.** For each removed or inserted interval mark its first position and its last $D-1$ positions, clipping to its length. Outside this union neither the preceding letter nor the next $D$ letters can change. Marking both old and new boundaries handles joins and splits. Recompute the marked descriptors using the new intervals. The entire block needs $O(n+BD)=O(n)$ descriptors including the base. Each is just a position with an interval. Their short keys use the comparisons of §3. These descriptors can be collected in advance without materializing any rotated text.

**Finding the exceptions.** Sort this catalog by context and then emitted letter. Maintain one active descriptor per position with point updates in a segment tree. Store active count, first and last active pair, linear run count, and a flag for adjacent active pairs with equal context and unequal letter. Joining two nodes uses only their summaries and their common boundary. Traverse flagged nodes to find all mixed contexts. A flagged adjacency touches a nonmedian row, so there are at most $2E$ such adjacencies. Each one is detected at the split of the lowest common ancestor of its two leaves. Reporting the mixed contexts in order requires $O(1+E\log(2n))$ time, ignoring duplicate context reports.

Within each mixed context select the active median. Binary searches for the equal-letter range and active counts on both sides allow enumeration of just the nonmedian rows by order statistics. Pure groups between mixed contexts are already correct in catalog order. A segment-tree range summary reads each intervening stretch in $O(\log(2n))$.

**Correcting a mixed context.** All its rows are consecutive in the true order. Its starting offset is the active size of all earlier contexts. For each nonmedian row subtract this offset from its exact strict rank. Sort these local ranks. Equal ranks have the same key and emitted letter, so if one such row is nonmedian then all its ties are reported. Put a tied group in consecutive slots starting at the reported rank. Fill every unoccupied slot with the median. Use run summaries for constant stretches, without visiting their interiors. Concatenate all summaries, subtracting one run at adjacent equal letters. The result is exact, including ties between distinct copies of a factor.

**Why the full-key lookup matters.** Consider `aababb` in one block with $D=2$. At left shift four the position partition is `aab|a|b|b`. At shift five it is `aabab|b`. Position 1 retains context `ab` and letter `a`. Its cached periodic key $(aba)^\omega$ now has strict rank one in the new multiset, but its actual key $(ababa)^\omega$ has rank two. The other `ab` row emits `b`. Using the cached full key reverses these output letters, giving five runs instead of the correct three in `bbaaab`.

## 5. Total cost and scope

With $\lambda=\log_2(2n)$, preprocessing, sorting, descriptor construction and updates cost $O(n\lambda^2)$ per block. Apart from those costs each state takes

$$O\big((1+E)(1+B)\lambda^3\big)
=O\left(\left(1+\frac{n\lambda}{D+1}\right)(1+B)\lambda^3\right).$$

There are $O(n)$ states. Substituting $B=\Theta(n^{1/3})$ and $D=\Theta(n^{2/3})$ gives $O(n^{5/3}\lambda^4)=o(n^2)$. Only one block's catalog, the global index, the edit list and the answers need to be retained. This proves both the partition and rotation statements. The bound concerns the run counts. Writing out all transforms explicitly can require quadratic space.

## 6. Reproduction and prior work

From the repository root, with assertions enabled and Lean 4.19 for the last command, run

```sh
(cd BBWT/notes && python3 -B -c "from optimal import profile; print(profile('aaabaabaaabaabb'))")
python3 -B BBWT/notes/optimal_check.py --extended
lake env lean -t0 -DwarningAsError=true BBWT/notes/Optimal.lean
```

The [checks](optimal_check.py) compare with explicit periodic sorting and a second implementation using Duval factorization and concatenation comparisons. They include arbitrary interval partitions, powers, small block budgets, depth one, depths beyond the text length, and strict ranks against all interval rows of short binary words. [Lean](Optimal.lean) verifies the halving sum under the mass and refinement hypotheses, the median estimate and the order-preserving recurrence. The identification of those hypotheses, the data structures, the algorithm and the complexity bound are hand proofs. The implementation favors transparent worst-case operations. No practical speedup over optimized existing code is asserted.

Besides the original rotation decomposition, related ideas include [BWT context partitioning](https://people.unipmn.it/manzini/papers/soda04.pdf) and [internal pattern matching](https://arxiv.org/abs/1311.6235). [Fabrizio Apuzzo's thesis, chapter 4](https://github.com/TheFabbest/Lyndon-Factorization-of-Conjugates/blob/4f6e03b4e8eacfea07388abe02fe93c7bdac88f8/_chapters/4-open-questions.tex) studies exact and heuristic strategies. The subsequent [opt-bbwt sweep](https://github.com/TheFabbest/opt-bbwt/blob/d9928a1a15f2f7cf79a9452a7d216945b319a7e0/opt-bbwt/src/optimal_bbwt/chain.rs) already maintains sorted rows across rotations using neighbor LCPs. Its [README](https://github.com/TheFabbest/opt-bbwt/tree/d9928a1a15f2f7cf79a9452a7d216945b319a7e0#optimal-bbwt-and-conjugate-selection) describes quadratic cases. The proposed bound here comes from short contexts and selective periodic rank queries. See the [dated search](../../research/log/2026-12-30.md#1932-utc05--optimal-bbwt-rotation) for coverage and uncertainty about priority.
