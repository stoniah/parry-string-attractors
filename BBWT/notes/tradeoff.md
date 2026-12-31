# The substitution versus query tradeoff for BBWT

30 December 2026 · [Reference model](tradeoff.py) · [Checks](tradeoff_check.py) · [Lean lemmas](Tradeoff.lean) · [Log](../../research/log/2026-12-30.md#2247-utc05--the-full-bbwt-substitution-tradeoff)

**Research draft.** We propose an upper bound matching the [conditional lower bound](switch.md) across the entire range of update exponents. The algorithm and complexity proof are by hand. The accompanying code tests the combinatorial reductions. Priority is uncertain.

## 1. Statement

Fix a text of length $n\ge1$ over an ordered integer alphabet of size $n^{O(1)}$, in the word RAM model with sufficiently large $\Theta(\log(2n))$-bit words. Write $\widetilde O$ for bounds suppressing powers of $\log(2n)$. Choose a parameter $1\le U\le n$. There is a deterministic data structure using $\widetilde O(n)$ initialization time and words of space, with the following worst-case bounds.

* Substitute one letter anywhere in the text in $\widetilde O(U)$ time.
* On the BBWT of **any** nonempty substring of length $m$, answer access, character rank, select, LF, inverse LF, source position, stable slot of a source position or strict source-row rank in
  $$
  \widetilde O\!\left(1+\sqrt{m/U}\right)
  $$
  time per query.

For the whole text and $U=n^u$, the query exponent is $q=(1-u)/2$. In particular $u=q=1/3$ gives a balanced index. The earlier [binary switch reduction](switch.md#5-conditional-time-bounds) rules out $u+2q<1$ for access, bit rank, bit select or strict source-row rank, assuming the [online Boolean matrix-vector multiplication conjecture](https://arxiv.org/abs/1511.06773). This is a match of **exponents** for those operations. The upper bound is unconditional. The [31 December extension](probes.md) gives the same conditional match for both stable slot maps, LF and $\Psi$. Counting all runs has a different lower bound.

The [previous index](cut-index.md) spent $\widetilde O(D+m/D)$ time inspecting short residuals and then individual long factors. Here we pay $\widetilde O(D+m/(UD))$. We rebuild blocks of about $UD$ letters using only $\widetilde O(U)$ records each. During queries each block supplies sorted lists without enumerating their entries.

## 2. A finite suffix as a threshold

All ranks and positions start at zero. In a query word $W$ let $S_i=W[i:m]$. Its nonincreasing Lyndon factorization assigns each $i$ to a factor copy $F=W[f:b]$. Put $d_i=b-i$, the residual length, and let $K_i=W[i:b]F^\omega$ be the infinite BBWT key. The label is the predecessor of $i$ in that copy, wrapping at its start. Sort by $(K_i,i)$.

We recall three ingredients of the [cut index](cut-index.md#3-finite-suffix-selection-on-an-interval).

1. $S_i<K_i$ because the text after the factor is below $F^\omega$. Strict record minima among the successive finite suffixes are exactly the factor starts.
2. With polylogarithmic substitutions we can select finite suffixes, obtain the factor containing a position, and compare finite and periodic keys in polylogarithmic time even on a query substring. These operations use ordinary dynamic suffix arrays on dyadic blocks, minimum suffix candidates for arbitrary continuations, longest common extensions and internal pattern matching.
3. For an actual finite suffix $X$ of $W$, a crossing $S_i\le X<K_i$ forces $W[i:b]=X[0:d_i]$. Crossings with $d_i<D$ can be listed in $\widetilde O(D)$ time as weighted groups by [the short-residual search](cut-index.md#5-reporting-a-cut-without-scanning-all-blocks). For a specified single factor copy we can test and find its long crossing, if any, in polylogarithmic time by the long-residual search there. The latter uses short-window pattern matching in doubling bands. Two different residual lengths in a single factor cannot both cross. After the shorter residual, the match for the longer one would begin with a proper suffix beating $F^\omega$.

We need the strict count $P(X)=\#\{i:K_i<X\}$. Our lists will contain a **superset** of the crossings. Some positions will use a local suffix $L_i$, truncated at a block end, and the others will use $L_i=S_i$. Always $L_i\le S_i<K_i$. Define

$$
A(X)=\{i:L_i\le X<K_i\},\qquad E(X)=\#\{i:L_i\le X<S_i\}.
$$

If $X$ has ordinary suffix rank $t$ in $W$, then

$$
P(X)=t+1-|A(X)|+E(X).
$$

We only need the **number** of extra entries. Section 6 shows why selection can keep them all.

## 3. Partitioning the query

Fix an integer $\tau\ge1$ and put $D=3\tau-1$. Use a cover by aligned dyadic blocks of maximum size $B$, a power of two within a constant factor of $UD$. A maximal cover has $O(1+m/B+\log(2n))$ blocks. A factor crossing a cover boundary can be found from the owner of the position immediately before the boundary. Deduplicate these factors by start. There are fewer such factors than blocks.

In each block the remaining positions form an interval, possibly empty, of complete local factors. To see this, start from the concatenation of the local Lyndon factorizations. Merge adjacent strictly increasing factors until none remain. Every merge yields a Lyndon word and spans a block boundary, either directly or because a previous merge did. The result is the unique nonincreasing factorization. Only a prefix and a suffix of a block can be covered by factors spanning boundaries.

Treat all short residuals globally, and all long residuals of crossing factors individually as in Section 2. These positions have $L_i=S_i$. For **long residuals of surviving local factors** let $L_i$ end at the right boundary of the block. The two tasks below are to retrieve the local lists and count the excess. For each block we know the interval of surviving factor starts, and the corresponding contiguous interval of surviving positions.

## 4. A sparse index for long local crossings

A block of length $s$ must return $O(\operatorname{polylog} n)$ random-access lists sorted by $(K_i,i)$ in polylogarithmic time. Its rebuild budget is $\widetilde O(1+s/D)$. Sample every $D$ positions in the block and obtain the local owners. Deduplicate by start and keep those of length at least $D$. This finds every eligible factor copy. We describe records for one copy $[f,b)$ at a time. Here $L_i$ denotes its ordinary suffix to the **block** end.

We use the locally sparse synchronizing sets of [Kempa and Kociumaka, Lemma 9.3 and Corollary 9.5](https://arxiv.org/pdf/2201.01285#page=64). Membership depends on the $2\tau$ letters starting at a position. A window of $\tau$ starts contains a mark unless the corresponding length-$D$ fragment has least period at most $\tau/3$. Every such window contains at most $O(\log^*(n\sigma))$ marks, with $\sigma$ the alphabet size. **31 December correction to the oracle implementation.** Use [the direct enumeration of Construction 9.2](../../Audit2026/marks.md) in one common grammar. The scan printed in the proof of Proposition 9.7, used in Lemma 10.9, misses a required mark already on `ab` with $\tau=1$. Enumerate the marks on each eligible factor within $\widetilde O(1+|F|/D)$ time by temporary extraction. Keep the integer positions. At query time the same enumeration on $X[0:D]$ costs only polylogarithmic time. Corollary 9.5 gives agreement with the common text for every retained full context. All eligible copies are disjoint and have length at least $D$, so the sum of these costs fits the block budget.

Queries with $|X|<D$ have no long crossings. Otherwise inspect the prefix $X[0:D]$.

### 4.1. Prefix without a short period

Choose a mark at offset $a\in[0,\tau)$ of that prefix. Every crossing also has a mark at $j=i+a$ by consistency. Since $D-a\ge2\tau$, the marked context lies inside the factor.

For each stored mark $j$ keep the factor start, $b-j$, the reversed string $W[f:j]$ (in text coordinates), $L_j$ and $K_j$. Query for records with

* factor start in the surviving interval and $b-j\ge D-a$,
* reversed left string starting with the reversal of $X[0:a]$,
* $L_j\le X[a:]<K_j$.

The returned position is $i=j-a$. The reversed match ensures $i\ge f$. Cancelling the first $a$ letters proves equivalence to the required crossing. Sort by $(K_j,j)$ ahead of time, since adding the common prefix and subtracting the same offset preserve the order.

### 4.2. Periodic prefix

Let $p\le\tau/3$ be the least period. Let $H$ be the least rotation of the primitive period word. An offset in $H$ is called a phase, with the next letter at phase $c$ equal to $H[c]$. Extend the periodic prefix of $X$ as far as possible. Let its length be $\ell$, its end phase $c$, and $Q=X[\ell:]$. Thus $Q$ is empty or starts with a letter different from $H[c]$.

Inside the factor take all maximal periodic intervals $[x,e)$ of length at least $D$ and least period at most $\tau/3$, clipped to the factor. Each records its own canonical period $H$ and phase $a$ at $e$. Filter by equal $H$ and surviving factor start. A matching length-$D$ prefix belongs to exactly one such interval of this period, by maximal extension and periodicity. The primitive period and length-$D$ match determine its phase.

These records also cost $\widetilde O(1+|F|/D)$ per eligible factor. Use [Proposition 9.6](https://arxiv.org/pdf/2201.01285#page=65) on the factor extracted by temporary splits, keeping just the long runs. Alternatively every such interval contains an aligned length-$\tau$ piece. Detect a period at most $\tau/3$ in each full piece, then extend left and right by longest common extensions at that period. A length-$\tau$ piece inside such a run has the same least period by Fine–Wilf. For a period test one may find the first positive occurrence of the first $\lceil\tau/2\rceil$ letters inside the piece and verify its shift against the whole piece. If a short period exists the first such shift is that period, since an earlier copy would imply a smaller cyclic period on a full primitive period word. The canonical rotation comes from the least suffix start among the first $p$ positions of the run. Distinct phases differ within $p$ symbols, all available. The same operations give the query data for $X$.

**Exit inside the factor, $e<b$.** A qualifying residual extends through the first different letter at $e$. The prefix condition forces $i=e-\ell$ and $a=c$. Require $e-x\ge\ell$ and $L_e\le Q<K_e$. These conditions suffice by cancellation. Sort these records by $(K_e,e)$. The exit here can be on either side of the periodic word.

**Exit at the factor end, $e=b$.** The two possible continuations at $b$ are the remaining finite block suffix $R$ and $F^\omega$. Both are below the periodic continuation at phase $a$ at or before the first $p$ letters are read. Indeed $R<F^\omega$, and the next $p$ periodic letters equal the last $p$ letters of $F$, a proper suffix beating $F$ at a mismatch.

Let the respective match lengths be $\lambda,\mu$, where $0\le\lambda\le\mu<p$. Write $R',J'$ for the remaining tails after these matches. Each tail is empty or begins below its corresponding periodic letter. For the query, **discard all factor-end records if $Q$ starts above $H[c]$**. A key that exits below cannot beat that query. Keep the internal-exit records from the previous case.

For instance take $\tau=6$, a block consisting of $F=aa(ab)^{10}$ and $X=(ab)^{10}z$ with $a<b<z$. At position two the ordinary suffix is $(ab)^{10}$ and the cyclic key continues with $a$, below the probe's $z$. The raw continuation is empty and the periodic key matches one further periodic letter before exiting below. Sorting only by match length would place the probe between them and report a false crossing. The high-exit test prevents this.

For a crossing let $k=b-i$. We must have $k\le\ell$. The offset $\delta=\ell-k$ is less than $p$, since otherwise the key would exit below the query too soon. The phase at $b$ implies

$$
\delta=C-a,\qquad C\in\{c,c+p\},\qquad a\le C<a+p .
$$

Exactly one of the two branches applies per record. In each branch require

$$
D\le k=\ell+a-C\le b-x .
$$

This is a pair of one-dimensional restrictions on $a$ and $b-x-a$. To finish, compare the following pairs in lexicographic order.

$$
(\lambda+a,R')\ \le\ (C,Q)\ <\ (\mu+a,J').
$$

Indeed all three strings exit the common periodic word on the low side, allowing exhaustion. The first to exit is smallest, and simultaneous exits are resolved by comparing the tails. The three exit lengths measured from $i$ are $k+\lambda,\ell,k+\mu$. Subtracting $\ell-C$ gives the displayed formula.

Within a branch the list order is the precomputed order of

$$
(\mu+a,\ J',\ b-a).
$$

The key follows the same periodic word from the same starting phase for $\ell-C+\mu+a$ letters. For equal keys, $i=b-a-\ell+C$ gives the indicated stable tie order. This avoids expanding a long run into one record per starting position.

### 4.3. Storage and query implementation

All predicates above are a constant number of ordered-coordinate tests. A pair with a string as second component is one ordered coordinate. A fixed prefix specifies a lexicographic interval. Represent fragments by endpoints and infinite keys by a rotation and its factor endpoints. Compare them in polylogarithmic time using forward or reverse longest common extensions and the [periodic comparisons](cut-index.md#6-turning-a-cut-into-bbwt-queries). For shifted infinite tails reduce the shift modulo the period. Compute $\lambda,\mu$ by comparisons capped at $p$.

Build a static range tree in the constant number of coordinates, storing the specified ordered array in each final canonical subset. Equivalently, split by median in one coordinate and recursively index each node in the remaining coordinates. A query decomposes into disjoint subsets with polylogarithmic overhead. Each point occurs in only polylogarithmically many arrays. This proves the claimed block costs, including construction by comparison sorting. No listed entry is duplicated. A position determines its mark in the first case, or its maximal run and unique branch in the second.

## 5. Counting the excess

Fix a block ending at $r$. We must count surviving positions with $d_i\ge D$ and $L_i\le X<S_i$. The latter inequalities force $L_i$ to be a prefix of $X$, since $S_i$ extends $L_i$.

Use bands $h\le r-i<2h$ for $h=D,2D,4D,\ldots$, capping $r-i$ by $|X|$ and restricting to surviving positions. Use internal pattern matching for $X[0:h]$ in this range of starts. The window has length at most $2h-1$. Its hits form an arithmetic progression. Both local and extended suffixes are monotone on it, since each step to the left prepends the same word. Trim by the two inequalities with binary searches. It remains to count long residuals on the resulting progression, which can still be large.

**Lemma.** On this trimmed progression the count needs only polylogarithmically many local factor queries.

Write the starts as $i_0,\ldots,i_t$ with step $p$. Empty and singleton cases are immediate. The local suffixes are nested prefixes of $X$, so $W[i_0:r]$ has period $p$. The period word is primitive. A proper power would put an intermediate matching start between consecutive hits of the original progression, and trimming kept a contiguous subprogression.

Take the longest initial segment inside the factor owning $i_0$. Its residual lengths decrease by $p$, so count them arithmetically. In the remaining segment inspect the first and last starts individually. All **strictly interior** starts in this remaining segment have equal residual length.

To prove this last assertion suppose at least three starts remain. Then $2p<h$. In every window $[i_j,i_j+p)$ through the last start, the smallest local suffix is at the same offset $v$. All phases have at least $p$ letters available and different phases compare by their primitive rotations. The minima strictly decrease from window to window because the later suffix of the same phase is a proper prefix of the earlier one. Let $i_s$ be the first remaining start. The end of the initial factor is a new suffix record in $(i_{s-1},i_s]$. Thus the minimum of the window starting at $i_s$ is a record. In all subsequent windows the minimum is again a record, and no other start can be one. Every other phase loses to the preceding window's minimum. Hence for $s<j<t$ the next factor boundary is $i_j+v$ when $v>0$, and $i_j+p$ when $v=0$. Counting one interior representative suffices.

This proves the lemma and the polylogarithmic cost of $E(X)$ per block. The argument uses local factorization only on the surviving interval.

## 6. Selecting without deleting the extras

At $X$ we have sorted arrays from the blocks, individual exceptional rows, and short-residual groups of equal keys. An equal-key group represents a terminal segment of copies of the same factor. It supports random access to its increasing source positions by arithmetic on the factor length. The sum of the array sizes is $|A(X)|$.

For an infinite probe $Y$ find the greatest finite suffix $X<Y$ by binary search in the ordinary suffix array of $W$. If absent then $P(Y)=0$. Otherwise

$$
P(Y)=P(X)+\#\{i\in A(X):K_i<Y\}.
$$

Every key between $X$ and $Y$ has $S_i<K_i<Y$, so $S_i\le X$. Every extra entry has $K_i>S_i>X$ and therefore $K_i>Y$ because $S_i$ is a finite suffix. Binary search in the returned arrays suffices.

For slot $j$ let $K$ denote its unknown key. The greatest finite suffix with $P(X)\le j$ is precisely the greatest finite suffix below $K$. It exists since the source suffix of that row lies below $K$. Again every extra entry has key strictly above $K$. All keys in $(X,K]$ are present with their **full** tie classes. Select zero-based offset $j-P(X)$ directly in the union of the arrays, using the stable order.

For $g$ arrays this takes $\widetilde O(g)$ time. Pick the weighted median of current array midpoints with remaining sizes as weights. Find the pivot's rank by binary search in each array. Keep the appropriate side, adjusting the desired offset, or return the pivot. Use the source position to make the order strict. At least half the weight has midpoint on the discarded side including the pivot, and at least half the entries of each such array disappear. Thus only logarithmically many rounds are needed.

Read the label in the selected factor. The [cut-index formulas](cut-index.md#6-turning-a-cut-into-bbwt-queries) give the remaining operations. They use strict ranks of periodic keys or a letter followed by one such key, counts of letters in $W$ and the index within a class of equal keys. None requires visiting every row of the transform.

**Immediate reporting consequence.** To report runs starting at a chosen output position $i$, read its label $c$. Binary search for the largest endpoint $j$ for which the prefix rank of $c$ grows by exactly $j-i$ between $i$ and $j$. Continue at $j$, stopping at the desired right boundary. Clipping either end is allowed. This standard use of rank gives $\widetilde O(k(1+\sqrt{m/U}))$ time for $k$ nonempty runs. It gives no sublinear bound on a dense output. Can the two costs become additive?

## 7. Balancing all interval lengths

Maintain scales $\tau=1,2,4,\ldots$ through the first power of two at least $\sqrt{n/U}$. At each scale set $B$ to the largest power of two at most $UD$ and build the local structures for every aligned dyadic block of size at most $B$ that fits in the text. Omit blocks smaller than $D$ since they contain no eligible positions. In a query cover, such blocks can still occur and have empty local lists.

The initialization and space bound follows by summing $\widetilde O(1+s/D)$ over blocks of size $s\ge D$ at all scales and levels. A substitution rebuilds only one block per size per scale at cost at most $\widetilde O(1+B/D)=\widetilde O(U)$. The records in each block depend on block-internal characters and marks whose contexts lie inside it. The common signature assignment preserves the marks of every unchanged block with their full contexts inside.

**Epoch clarification, 31 December.** If the global refresh below also governs the suffix arrays of small blocks, give each array budget $\max(\sigma,10(n+1))$ with sparse allocation. A length-one block can see $8n$ updates across replay and active life. The local length-based budget requires independent local clocks. See [the full accounting](../../DynamicBWT/epochs.md#dyadic-substring-indexes).

For clarity on long histories, use the [epoch construction](cut-index.md#2-primitives-and-space-accounting) for the ordinary suffix and dynamic string oracles. Keep the common grammar and its dependent indexes together during a refresh. Skip the sparse tables whenever $D>n$. If $m<D$, only the short pass is needed. Either $B<D$ or $B>n$ is allowed by the same cover bound. Build the snapshot grammar and suffix structures in the first half of $n$ substitutions and the dependent tables in the remaining half (round and handle bounded $n$ directly), replay the queued substitutions at twice the incoming rate over the next $n$, then exchange copies. During replay rebuild only modified blocks. Each copy uses a single signature assignment per scale until retirement. Temporary queries can be undone after returning integer answers. Static block arrays store coordinates and can be reclaimed as they are replaced. The oracles retain polylogarithmic work per actual substitution, and indexing the blocks reads them without retaining temporary string objects. Initialization and reclamation can be spread across the epoch within the same worst-case budget.

For an interval of length $m$ choose the first scale with $\tau\ge\sqrt{m/U}$. Then $D=\Theta(1+\sqrt{m/U})$. The number of blocks and exceptional factors is $\widetilde O(1+m/(UD))$. Short residuals take $\widetilde O(D)$ and all other costs are polylogarithmic per block, factor or returned array. This proves the stated time bound.

## 8. Verification and limits

```sh
python3 -B BBWT/notes/tradeoff_check.py --extended
lake env lean -DwarningAsError=true BBWT/notes/Tradeoff.lean
```

The [reference model](tradeoff.py) uses an expansion length greater than twice the complete test word length, a potentially dense set of leftmost minimizers, and scans of presorted records. [Tests](tradeoff_check.py) identify surviving factors directly, enumerate the short and exceptional positions and compare with independent periodic expansion. They exercise the compressed list order, the excess calculation, predecessor selection, ties and the earlier matrix encoding. The model omits the fast dynamic backends, range trees and update schedule. The [Lean file](Tradeoff.lean) checks the finite low-exit order and high-exit rejection, phase arithmetic, tuple ordering, the excess identity and selection with extra entries. The string and data structure arguments remain hand proofs.

[Amir and Boneh](https://arxiv.org/abs/2007.06604) study an update versus query tradeoff for ordinary suffix arrays. [Kempa and Kociumaka](https://arxiv.org/abs/2201.01285) give polylogarithmic dynamic ordinary suffix arrays and the sparse local synchronization used here. The proposed contribution concerns **periodic factor order** and combines their primitives with local crossing lists, the periodic exit comparisons and the excess count. The [dated literature review](../../research/log/2026-12-30.md#2247-utc05--the-full-bbwt-substitution-tradeoff) records coverage and limitations. No independent peer review or priority determination is claimed.
