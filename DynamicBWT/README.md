# Maintaining BWT runs and substring complexity after edits

30 December 2026 · [Executable model](index.py) · [Checks](check.py) · [Lean lemmas](Profile.lean) · [Research log](../research/log/2026-12-30.md#2302-utc05--dynamic-bwt-runs-and-substring-complexity)

**Research draft.** [Boneh, Golan and Kraus, page 11](https://arxiv.org/pdf/2502.12000#page=11) ask about dynamic maintenance of other measures of compressibility, including the run-length encoding of the Burrows–Wheeler transform and substring complexity. We propose sublinear worst-case bounds for both. The algorithm is deterministic. Its correctness and time bounds are hand proofs, with partial formalization and differential tests. Priority is uncertain.

**Audit correction, 30 December 2026.** The [reviewed version](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/DynamicBWT) returned witness length one for empty input. There is no admissible length then. This version fixes that case, makes the batch encoding explicit, and supplies the suffix comparison and space arguments. The time bound is unchanged.

**Attribution update, 31 December.** The [rotation comparison](../Audit2026/rotation-priority-update.md) documents a direct precedent for the minority bound on cyclic contexts and enumeration of exceptions. The dynamic index also requires the edit, boundary and gap arguments below.

**Further priority correction, 31 December.** The [27 December manuscript](https://github.com/critno/algorithm-research-notes/blob/c73973208cc47845b2bacf803278dcfd7756830a/strings/dynamic-substring-profiles/DYNAMIC-SUBSTRING-LENGTH-PROFILE.md) already gives the boundary and gap identity in §§1–4 and claims deterministic soft square-root single edits and moves with polylogarithmic queries for the profile and exact maximum. We withdraw priority for those parts. Compare the [source review](../Audit2026/profiles.md#additional-priority-correction) before assessing the batch, adaptive and all-ties results.

[Counting distinct profiles](profiles.md) and [prescribing sets of maximizers](gaps.md) use the static formula independently of the dynamic suffix index.

**Interface comparison.** The [companion manuscript](https://github.com/critno/algorithm-research-notes/blob/c73973208cc47845b2bacf803278dcfd7756830a/strings/dynamic-substring-profiles/DYNAMIC-FREQUENCY-CONSTRAINED-LENGTH-PROFILE.md#L67-L85) also gives transfer of cross-run depths by rank slot. The [operation-by-operation review](../Audit2026/interfaces.md) explains why priority for the batch extension needs care. A [strict upper hull can hide exponentially many sets of maximizing lengths](face.md) in the square root of the text length, even given their cardinality.

**31 December follow-up.** The [sparse support tree](lengths.md) indexes every maximizing length. The [sharp tie bound](attainment.md) includes constructions at prescribed integer density. The [rebuild schedule](epochs.md) gives a live-space variant and explicit replay budgets.

## 1. Statement

Let $T$ be a string over an ordered integer alphabet of polynomial size in a capacity $N\ge1$. The capacity bounds the number of characters, excluding a unique least sentinel. Use a word RAM with sufficiently large $\Theta(\log(2N))$-bit words. Write $\widetilde O$ for bounds ignoring powers of $\log(2N)$.

We maintain the following objects simultaneously.

* The ordinary BWT of $T\bot$ as an ordered sequence with access to its run-length encoding. Its linear run count $r$ includes the sentinel.
* The substring counts $d_j(T)$, the numbers of distinct **nonempty length-$j$ substrings of $T$**, excluding the sentinel.
* The exact rational value $\delta(T)=\max_{1\le j\le |T|}d_j(T)/j$ and one maximizing length. Set $\delta(\epsilon)=0$ with no witness. Both maximum algorithms bypass the length search for the empty text.

**Proposed theorem.** Initialization and space cost $\widetilde O(N)$. Let $n=1+\max(|T_{\rm old}|,|T_{\rm new}|)$ for a particular update. One character insertion, deletion or substitution, or one cut and paste of an arbitrarily long segment, costs $\widetilde O(\sqrt n)$ worst case. More generally a batch of size $k$ costs $\widetilde O(\sqrt{nk})$, with the batch model below. Both $r$ and $\delta$ are available in constant time after the update. A specified $d_j$, access to the BWT, its character rank and select, and access to a specified run take polylogarithmic time. The entire RLBWT can be written out in $O(r)$ time with a linked run list.

**Batches.** Specify the new text as a concatenation of nonempty pairwise disjoint intervals of the old text in any order, interspersed with nonempty literal strings. The empty list describes the empty result. The input has $O(k)$ descriptors. If empty chunks are explicitly listed, add the cost of reading them. Charge one for each retained interval and every inserted or omitted character, plus one. This sum is $k$. A sequence of $b$ elementary edits as above admits such a description of cost $O(1+b)$, by keeping a rope of the surviving pieces, cutting at edit endpoints and discarding deleted pieces. Only the final answer is requested for a batch. No uncharged duplication of a long substring is allowed.

For example, substituting `a` at zero-based position 3 of `aaababbbaa` gives the following values.

| Text | BWT with sentinel | $r$ | $(d_1,d_2,d_3,d_4)$ | $\delta$ |
| --- | --- | ---: | --- | ---: |
| `aaababbbaa` | `aab$aabbaba` | 8 | (2,4,8,7) | $8/3$ |
| `aaaaabbbaa` | `aab$aaaabba` | 6 | (2,4,6,6) | $2$ |

The central point is to keep **depths at particular pairs of BWT slots**. Source suffixes may exchange places within a block of equal output letters. The identities of those suffixes need not be updated in our auxiliary sequence.

## 2. Two kinds of pairs suffice for the complete substring profile

Set $W=T\bot$ of length $m$, with the sentinel written as `$` in examples. Use zero-based ranks in the ordinary suffix array of $W$. Write $L[i]$ for the BWT letter preceding the suffix at rank $i$, wrapping at position zero. The depth of a pair of ranks is the longest common prefix length of their suffixes. For distinct suffixes this agrees with the LCP of the full cyclic readings, because the unique sentinel forces a mismatch before either wraps.

Keep two multisets of depths. The records are attached to the right endpoint.

* **Boundaries $B$.** Take each adjacent pair with unequal BWT letters.
* **Gaps $G$.** For each letter take consecutive occurrences of it in the BWT whose ranks differ by more than one.

There are $r-1$ boundaries and at most $r-1$ gaps. A BWT run contributes a gap to its next run of the same letter, if there is one. A boundary and a gap may share a right endpoint.

For a multiset $M$ put $M_{\ge t}=\#\{v\in M:v\ge t\}$. Let $A$ contain the depths of **all** adjacent pairs. For $t\ge0$,

$$
A_{\ge t+1}=A_{\ge t}-B_{\ge t}+G_{\ge t}.
$$

Indeed every pair counted on the left starts with the same letter. Within each first-column letter bucket, LF maps consecutive occurrences of the letter in $L$ to consecutive suffixes in the bucket, in order. Prepending that letter adds one to the depth. The preimage pair is either adjacent with equal labels, counted by the difference, or a gap. The sentinel bucket has only one row.

For $1\le j\le |T|$ we have $d_j=m-j-A_{\ge j}$. The suffixes of length at least $j$ supply $m-j+1$ starts and each equality with the preceding length-$j$ prefix removes a duplicate. Exactly one distinct substring includes the sentinel. Since $A_{\ge0}=m-1$, summing the recurrence gives

$$
\boxed{d_j=1-j+\sum_{v\in B}\min(j,v+1)-\sum_{v\in G}\min(j,v+1).}
$$

For $|T|<j\le N$ the right side equals $m-j\le0$. Use zero for direct out-of-range queries. The extension cannot increase the maximum ratio. The formula is a way to express the familiar slope changes of the substring profile using only BWT order. Compare [Fischer, Kurpicz and Nalbach, Sections 2–3](https://arxiv.org/pdf/2610.39482#page=2), who use irreducible PLCP values and their intervals in **text** order.

## 3. Finding a short edit script for the output

Use the deterministic dynamic suffix and inverse suffix arrays of [Kempa and Kociumaka, Definition 3.3](https://arxiv.org/pdf/2201.01285v1#page=10) and [Proposition 10.15](https://arxiv.org/pdf/2201.01285v1#page=74). Section 5 below specifies the finite operation budget. Their adjacent-block swap moves a substring in either direction. A batch needs $O(k)$ operations. Delete omitted characters, then move the retained blocks one by one into the requested order and insert the literals. Use a balanced rope for character access and an order-statistic tree with handles for block coordinates. Keep the sentinel last.

**31 December dependency update.** Use [Construction 9.2 directly for mark enumeration](../Audit2026/marks.md) inside the ordinary suffix oracle. The printed scan in the proof of Proposition 9.7 misses a legal mark in a length-two string. The corrected enumeration preserves the polylogarithmic cost used here.

**LCE from inverse ranks.** Theorem 10.16 alone states SA and inverse SA bounds. Here is a reduction that needs no extra suffix comparison interface. Recode the alphabet in order with a least sentinel and two unused symbols bracketing all real letters above the sentinel. Let $i<j$ be starts in the current text including its sentinel at position $|T|$. To test equality for $1\le h\le |T|-j$, temporarily insert the lower probe at $j+h$ and compare the two inverse ranks. Undo that operation and repeat independently with the upper probe. A mismatch before offset $h$ settles both comparisons the same way. Otherwise the real symbol at $i+h<j+h$ compares to the probe, so the order flips. This includes overlapping prefixes and insertion immediately before the sentinel. Binary search gives the LCE, zero when $j=|T|$. The oracle allows one temporary extra letter. Each temporary test branches from the same saved state as described in Section 5.

Fix a positive integer $D$. Group the old rows by their first $D$ cyclic letters. Each group is contiguous. A mixed group has at least two different BWT labels. For each group choose any most frequent label and call the other rows exceptions. Let $e_D$ count exceptions.

**Counting exceptions.** On a cycle of length $m$,

$$
e_D\le\frac{m\log_2 m}{D+1}.
$$

Here is the [context argument](../BBWT/notes/optimal.md#2-few-rows-need-exact-ranks). The optimum number of errors is nonincreasing with context length by refinement. At depth $t$ charge a mispredicted start to its endpoint $t$ steps forward around the cycle. Fix an endpoint and extend its preceding context left from length zero through $D+1$. Its occurrence count starts at $m$ and stays positive. At each charged depth the actual left extension has at most half the occurrences because a different label has at least as many. Thus each endpoint gets at most $\log_2 m$ charges over depths $0,\ldots,D$. Summing gives the bound.

**Finding them.** Store the maximum boundary depth in each subtree of the BWT sequence tree. Report all boundaries with depth at least $D$ by pruning smaller maxima. These are precisely the changes of label inside the groups. There are at most $2e_D$ since each change touches an exception. For a reported boundary find its whole prefix interval by two binary searches on suffix ranks with LCE comparisons. The two suffixes already match for $D$ characters, so these searches need no wrap. Collect all reported boundaries in the interval. From the resulting constant stretches sum lengths by letter to find the mode. Enumerate the ranks only in the nonmodal stretches. No scans of large majority stretches are needed. This takes $\widetilde O(1+e_D)$ time. It uses no prechosen index scale.

**Deleting and inserting.** Match starts across corresponding retained intervals. The following starts are removed from both orders.

1. The first start and the last $D-1$ starts of each retained interval, clipped to its length.
2. All old exceptions belonging to retained intervals.

Also discard the old and new sentinel starts, all omitted starts on the old side and all fresh starts on the new side. Deduplicate. Every surviving pair has the same preceding letter and the same length-$D$ forward context on both sides. Hence the two surviving sequences of **(context, label)** are identical. In fact their contexts occur in the same sorted order with the same multiplicities, and for each context only its old modal label survives. There is no assertion of equality of the source permutation inside such a group.

Before editing the text, use old SA to find the sources of the exceptions and old ISA to locate all old deletions. Map sources through the batch intervals by binary search. Delete slots in decreasing old rank. After the text update, use new ISA to locate the insertions, and read their new labels by character access. Insert them in increasing final rank. This constructs the exact new BWT. The number of single-letter output operations is

$$
O\!\left(kD+e_D\right)=O\!\left(kD+\frac{n\log(2n)}{D+1}\right).
$$

Take $D=\max(1,\lfloor\sqrt{n\log_2(2n)/k}\rfloor)$. Since $k=O(n)$, the script has size $O(\sqrt{nk\log(2n)})$. The processing time is $\widetilde O(\sqrt{nk})$. A sharper combinatorial distance bound in the [earlier sensitivity note](../BBWT/notes/bw-distance.md) does not by itself give an algorithm for finding a script. The [two-depth follow-up](batch.md#3-a-short-script-for-the-whole-decorated-transform) gives such an algorithm including the depth fields.

### Adapting the depth to the old text

In fact the discrete slope implementation in Section 5 yields update time

$$
\widetilde O\!\left(\min_{D\ge1}\{kD+e_D\}\right).
$$

Try depths $1,2,4,\ldots$ until $e_D\le kD$. Stop a trial early if the count of reported deep boundaries exceeds $2kD$, which certifies failure. Otherwise use the complete list of at most $2kD$ deep boundaries to sum the nonmodal counts, aborting if they exceed $kD$. Each trial costs $\widetilde O(kD)$, even for one large mixed bucket. The first successful depth $D_*$ satisfies $kD_*+e_{D_*}\le2kD_*$. If $D_*>1$, all depths at most $D_*/2$ have $e_D>kD_*/2$ by monotonicity. Larger depths already cost at least $kD_*/2$. Thus the objective value is within a factor of four of optimal. At $D_*=1$ it is within a factor of two. This includes the earlier square-root guarantee, and is also at most $\widetilde O(k(H+1))$ if $H$ is the greatest old boundary depth, taken as zero when there is no boundary.

## 4. Which depths can change?

A BWT slot is a sequence node storing a label and possibly two depths. The suffix oracle supplies its current source on demand. Keep a balanced sequence with subtree sizes, run counts, first and last letters, and maximum boundary depth. For each letter maintain a balanced tree of its occurrences in sequence order. Two nodes can be compared via their current ranks using parent pointers in the sequence tree. Although ranks change, the order among surviving nodes stays fixed. These trees give polylogarithmic character rank, select and neighbors. A linked list of maximal runs takes constant local list changes per single-letter insertion or deletion once the position is located.

During the script, invalidate the records at the following nodes.

* When deleting a slot, invalidate it, its immediate successor and the next occurrence of its letter.
* When inserting a slot, invalidate the new slot, its immediate successor and the next occurrence of the inserted letter.

Ignore missing nodes. Withdraw each old record from the profile once on first invalidation. Do not query LCPs of intermediate strings. After the entire script recompute both records at each surviving invalidated node, using its current rank, the ranks of the appropriate left neighbors, the new SA and LCE. Reinsert the records into the profile.

**Why untouched records remain valid.** The two predecessor relations determining the existence of records can change only at the listed nodes. An untouched boundary joins two survivors with unequal labels, so their old length-$D$ contexts differ. Both contexts are preserved at their surviving slots. This fixes their mismatch and depth even if a different source now occupies one of the slots.

For an untouched gap the same two endpoints must still form a gap **just after all deletions**. If their contexts had been equal, all slots between them would have shared the same context. All surviving labels in that interval would then agree. Consecutive occurrences of the gap letter would have become adjacent, which would have invalidated the right endpoint. Thus the endpoints differ within $D$ letters here too. This intermediate deletion stage is important. Looking solely at whether two equal-letter slots form a gap before and after the edit would miss a gap that closes and reopens.

Two small substitutions illustrate the issue. Both use $D=1$ and zero-based slots.

* In `aaaa` to `aaab`, slot 2 survives with label `a`. Its source changes from position 2 to position 1.
* In `aaabaaa` to `aabbaaa` the transform changes from `aaab$aaa` to `aaab$aba`. Slots 2 and 5 retain their letter `a` and form a gap at the same ranks before and after the edit. Its depth drops from 2 to 1. Deleting slots 3 and 4 temporarily closes it, so slot 5 is invalidated.

This proves that only $O(kD+e_D)$ profile records are withdrawn or inserted. All other depths are correct even if the order of many suffixes changes.

## 5. Obtaining the exact maximum

There are two implementations. The first suffices for the stated update bound. The second keeps the profile work proportional, up to logarithms, to the actual number of output operations.

### A short list of slope changes

A boundary contributes $+1$ at $w=v+1$ to the coefficient of $\min(j,w)$, and a gap contributes $-1$. Combine equal coordinates. The number of distinct coordinates is

$$
O\!\left(\min\{r,\sqrt{m\log(2m)}\}\right).
$$

Indeed at most $D$ coordinates come from depths below $D$. There are at most $2e_D$ deeper boundaries. Each gap of depth at least $D$ ends at a distinct boundary of at least that depth because its whole rank interval shares the prefix. Choose $D=\lceil\sqrt{m\log_2(2m)}\rceil$. This also gives a static size bound on the number of profile breakpoints, or follows from the classical total bound for [irreducible LCP values](https://cpm.cs.helsinki.fi/cpm09/04_karkk.pdf#page=15).

Store the coefficients in a balanced tree. A sum of coefficients to the right and a sum of weighted coordinates to the left give any $d_j$ in logarithmic time. After each batch scan the nonzero coordinates to find the maximum. Between consecutive coordinates the profile is affine, so dividing by $j$ gives a monotone function or a constant. Check endpoints including $1$ and $|T|$. Cache the best fraction.

### Discrete slopes without a scan

The [model](index.py) implements this version. Set $Q=2N^2$. A balanced tree on integer coordinates $1,\ldots,N$ stores signed weights $a_w$. For each node $I$ define

$$
H_I(j)=\sum_{w\in I}a_w\min(j,w),\qquad
F_I(z)=\max_{j\in I}\{QH_I(j)-zj\}.
$$

Support queries return $F_I(z)$ and one attaining length for an integer $z$. Store the mass $M_I=\sum a_w$ and moment $P_I=\sum w a_w$. For a node with left and right children $A,C$,

$$
F_I(z)=\max\{F_A(z-QM_C),\ F_C(z)+QP_A\}.
$$

This follows by splitting the candidate lengths at the child boundary. The first expression minus the second is strictly increasing in $z$ because every left length is smaller than every right length. Store the first integer slope where the left wins, including ties. A query visits only one child per level. For a weight change, rebuild thresholds along one path by binary search on integer slopes using the already updated child queries. The sum of absolute weights is $O(N)$ even between withdrawals and reinsertion, so the slopes needed are polynomial in $N$. The implementation also allows exponential search for the bracket. Initial zero-weight nodes have threshold zero. One event update costs $O(\log^3(2N))$.

At the root, $Q+F_{\rm root}(z+Q)\ge0$ exactly when the extended profile has some ratio at least $z/Q$. Binary search for the greatest such nonnegative integer $z$. The maximizing index in the final support query attains the true optimum. Its ratio is within less than $1/Q$ of that optimum and two unequal fractions with positive denominators at most $N$ differ by at least $1/N^2$. Evaluate $d_j/j$ exactly at that index. All products fit in a constant number of words. This is a discrete support-function version of the slope viewpoint used for streams by [Kucherov and Nekrich](https://arxiv.org/pdf/2510.16454#page=7).

### Overall resources

Build the initial suffix index by character insertions and obtain all records by one pass over ranks with polylogarithmic queries. Use standard balanced trees for the sequence and dictionaries. Each live node stores a constant number of words apart from index overhead. The following details bound cumulative history, even with arbitrarily many queries.

* Use Proposition 10.15 with operation budget $M=\max(\sigma,8(N+2))$, where $\sigma$ includes all reserved symbols. This is polynomial in $N$, with polylogarithmic initialization. Its limit counts queries too. Run each query as a temporary branch from the update-only state. Save the scalar result and undo all writes, including counters, registers and allocator state. Each branch uses at most one probe insertion and two rank queries. Every such execution is a legal prefix followed by at most three operations. A balanced dictionary of nondefault RAM cells gives a sparse simulation with polylogarithmic overhead, avoiding allocation proportional to the alphabet.
* Keep a second ordinary text rope, synchronized at epoch start. Freeze it while building a fresh suffix oracle over the next $N$ permanent elementary operations. Insert at most one snapshot character per step. Queue the numerical edits. Over the next $N$ steps enqueue each new operation before replaying two queued operations on both the fresh oracle and the mirror rope. The backlog then reaches zero and the mirror is synchronized. Switch at that instant, including within a batch. Reclaim the retired memory in bounded polylogarithmic blocks per step over the next epoch. Initialization and oracle switches require no bulk copying.
* Each instance sees at most $N$ snapshot insertions, $2N$ catch-up operations and $2N$ active operations on its permanent path. Temporary branches fit within the remaining budget. The number of written words per instance is $\widetilde O(N)$ and only constantly many instances coexist. Query-only intervals consume no permanent budget.

Both versions fit the square-root bound. Use the discrete slope tree for the adaptive bound, since scanning all profile changes could cost more than a short script.

## 6. A single binary substitution can change many slopes

Here is an obstruction to explicitly updating every changed coefficient faster than square-root time. It applies to that representation only.

For $h\ge4$ let $P=0^{3h}$ and

$$
T_c=11\,P\,c\,P\,11\prod_{i=1}^{h-1}\bigl(0^i\,1\,0^{3(h-i)}\,11\bigr)
\quad(c\in\{0,1\}).
$$

The length is $2h^2+7h+2$. Write $\Delta_j=d_j(T_0)-d_j(T_1)$. For $h+3\le j\le3h$,

$$
\Delta_j=2-j+\left\lfloor(3h-j+1)/2\right\rfloor .
$$

Indeed all new factors through the changed position consist of zeros and already occur in $P$. The old ones have the form $0^a1\,0^b$ with $a+b=j-1$. The endpoint cases with $a=0$ or $b=0$ also occur at a delimiter next to $P$. With $a,b>0$ the only other possible centers are the isolated ones in the product. They supply a second occurrence exactly when $a\le i$ and $b\le3(h-i)$ for some $1\le i<h$. Taking $i=a$ is best when feasible. In this length range the bound $a\le\lfloor(3h-j+1)/2\rfloor$ already implies $a<h$ and $a\le j-2$. Subtract the $j-2$ interior possibilities to obtain the formula.

At each $h+4\le j<3h$, the second difference $\Delta_{j-1}+\Delta_{j+1}-2\Delta_j$ equals $1$ or $-1$ by parity. The second difference of $\min(j,w)$ is $-1$ at $j=w$ and zero elsewhere. Hence a single substitution changes $\Omega(\sqrt n)$ distinct signed coordinates, compared with the $O(\sqrt{n\log(2n)})$ upper bound on the union of the two supports. This does not imply the same sensitivity for the maximum $\delta$ or a lower bound against implicit algorithms.

**Update.** The [breakpoint note](corners.md) gives a binary construction attaining the static upper bound, a sharper $O(\sqrt n)$ absolute change bound for one edit and matching examples for all four edit types.

## 7. Reproduction and scope

```sh
python3 -B DynamicBWT/check.py --extended
lake env lean -DwarningAsError=true DynamicBWT/Profile.lean
```

For the example in Section 1, run the following in `DynamicBWT/`.

```python
from fractions import Fraction
from index import Index

t = Index('aaababbbaa', capacity=16)
assert (t.runs, t.distinct(3), t.delta) == (8, 8, Fraction(8, 3))
deletions, insertions = t.edit([(0, 3), 'a', (4, 10)])
assert (t.output, t.runs, t.distinct(3), t.delta) == ('aab$aaaabba', 6, 6, 2)
```

[The Python index](index.py) implements the script, local invalidation, boundary and gap events and integer slope tree. It rebuilds suffix arrays, scans for deep boundaries and uses flat sequences and linear neighbor searches. Its runtime does not demonstrate the theoretical update bound. [Tests](check.py) use direct sorted rotations, explicit substring sets, replay of the BWT edits and independent support maximization. [Lean](Profile.lean) checks the profile formula conditional on the two multiset descriptions and the substring-count identity, a slope comparison and the parity calculation. The earlier [context lemmas](../BBWT/notes/Optimal.lean) assumed halving and refinement. The [audit proof](../Audit2026/Context.lean) now derives these and the modal bound for every finite shift-invariant multiset. The dynamic algorithm, multiset interpretation and construction of the family remain hand proofs.

This is a near-linear-space index for a single text with a unique sentinel. The [dynamic r-index](https://arxiv.org/abs/2504.19482) uses compressed space and gives LCP-dependent edit times. [Online normalized complexity](https://arxiv.org/abs/2510.16454) already has polylogarithmic processing in the append-only setting. The proposed contribution here is maintaining the BWT and the entire substring profile under arbitrary internal edits and rearrangements through two local types of depth records. See the [dated search](../research/log/2026-12-30.md#2302-utc05--dynamic-bwt-runs-and-substring-complexity) for overlap and remaining uncertainty.
