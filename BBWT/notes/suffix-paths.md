# How much does BBWT change when we read a text backwards?

30 December 2026 · [Online updater](prepend.py) · [Examples](suffix_paths.py) · [Packing tests](suffix_paths_check.py) · [Replay tests](prepend_check.py) · [Lean](SuffixPaths.lean) · [Log](../../research/log/2026-12-30.md#2147-utc05--suffix-paths-and-online-bbwt)

The [implicit online index](deque-index.md) supports either end in polylogarithmic worst-case time, including access, rank and select. It can skip generating the individual edits studied here.

Research draft. The proofs below are by hand, with the local separation argument also checked in Lean. Priority is provisional.

## Results

Start with the last letter of a word of length $n$ and prepend one letter at a time until the full text is reached. For each of the $n-1$ steps measure

* the absolute change in the number of linear equal-letter runs of the transform, or
* the minimum number of output insertions and deletions needed to make the change, with no restriction on the source positions of matches.

Sum each quantity along the path and maximize over texts. **Both maxima have the same order within each row.**

| Transform | Worst sum on suffixes | [Worst sum on prefixes](oscillation.md) |
| --- | --- | --- |
| BWT with a fresh least endmarker | $\Theta(n)$ | $\Theta(n^{3/2})$ |
| Bijective BWT (BBWT) | $\Theta(n^{4/3})$ | $\Theta(n^{3/2})$ |
| Circular BWT | $\Theta(n^{3/2})$ | $\Theta(n^{3/2})$ |

Binary examples suffice. The upper bounds are uniform over ordered alphabets. The empty path costs zero. An output edit changes the run count by at most two, so we prove upper bounds for edits and lower bounds for run variation.

**Online construction.** In the BBWT case an algorithm receiving one letter at a time from the right emits an exact edit script after each letter. With $\lambda=\log_2(2n)$, it uses $O(n^{4/3}\lambda^5)$ total deterministic time and $O(n\lambda)$ working words in the comparison model with word-size indices. The total script length is optimal up to a constant in the worst case. This is a lower bound for explicit letter edits only. It allows faster implicit structures. It also leaves open whether the update time can match the near-linear total time known when receiving entire factors.

## 1. What changes on a prepend?

Use half-open intervals in the original text. Factor the current suffix into nonincreasing Lyndon words. Each position contributes one row keyed by the infinite cyclic reading from the position in its own factor, labelled by its cyclic predecessor. Sort the rows to obtain BBWT. Equal keys have equal labels, by looking one letter before a common period boundary.

Prepending a singleton and repeatedly joining the first two factors while strictly increasing produces the new factorization. This uses the standard Lyndon concatenation lemma and uniqueness of the factorization. See also [back-to-front Lyndon construction](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CPM.2022.13). Call the new first factor $H$. It consists of the new letter and the popped old factors. All factors to its right stay unchanged. Intervals created at different steps are nested or disjoint.

Suppose at least one factor was popped. For a popped factor $F$ ending at $k$, write $H=PFT$. The new infinite continuation just after $F$ is

$$
K=T H^\omega,\qquad H^\omega\le K<F^\omega.
$$

Indeed $H$ is minimal among its rotations. It is smaller than the last popped factor by the strict suffix property, hence smaller than every popped factor, also in periodic order. Starting at the right and prepending the remaining factors of $T$, each at most $F$ in periodic order, preserves the strict upper inequality. Here $UZ<Z$ iff $U^\omega<Z$ for a finite nonempty $U$ and infinite $Z$, by cancelling copies. We use the standard agreement of ordinary and periodic orders on Lyndon words, recalled in [the sweep proof](bijective-sensitivity.md#1-sweeping-the-lyndon-factors).

Thus the key at any position within $F$ changes from $VF^\omega$ to $VK$ for a nonempty suffix $V$ of $F$. In particular **all old keys are nonincreasing over time**. The order within $F$ stays the same. In a prefix comparison between two suffixes, the longer has a nonempty proper suffix $U$ left over. Both continuations $Z$ satisfy $Z\le F^\omega<U^\omega$, so $Z<UZ$. A mismatch before the shorter end already decides the other comparisons.

## 2. Which rows need edits?

Retain a longest popped factor $F=[a,k)$ and temporarily remove the rows of all other popped factors on both sides. Every time a position is removed this way, its containing factor at least doubles in length. This costs $O(n\log(2n))$ over all steps. Also set aside the new letter on the new side. If there are no pops, just insert the new row.

Fix a positive integer $D$. Remove the first start of $F$ because its label may change, and starts with fewer than $D$ letters left in $F$. If $|F|\le D$ this removes everything in $F$. Otherwise let $W$ be its length-$D$ suffix. In the unchanged factors, called helpers, **report every row with key strictly in**

$$
(WK,\; WF^\omega).
$$

These bounds are the new and old keys of the start $k-D$. Each reported row starts with $W$. Shift it forward by $D$ on its own cycle to an endpoint $e$ with key $E$. Hence

$$
K<E<F^\omega,\qquad \text{the }D\text{ letters before }e\text{ are }W.
$$

Match backwards from $e$ against the letters before $k$, stopping at the first mismatch or after all of $F$. For maximal match length $d$, remove start $k-d$ on both sides. Deduplicate all removals.

**Why this suffices.** If a remaining start in $F$ passes an unchanged row of a different label, let $d\ge D$ be the length of its suffix $V$. Both comparisons are strict since differing labels rule out ties. The helper key must be $VE$ with $K<E<F^\omega$. The start $D$ letters before this endpoint was reported. The unequal predecessors force exactly the backward stopping distance $d$, so the moving start was removed. Internal comparisons were already handled in Section 1. The survivors give the same label string, since bringing the rows into the other order by adjacent swaps of inversions exchanges only equal labels.

This argument reports even rows that do not witness a crossing. Bounding **all reports**, including these extras, will give both the distance estimate and the algorithm.

## 3. Packing when the right end moves

Partition possible ends $k$ into consecutive bins of $D$ integers. Consider only events in a single bin with $|F|>D$. The retained factors overlap and hence form a chain by inclusion. In chronological order their ends are nondecreasing. An earlier parent $H$ lies inside the later retained factor, possibly equalling it.

Every reported helper cycle has length greater than $D$. Otherwise, for its period length $p\le D$, the first $p$ letters of $E$ equal the last $p$ letters of $F$. This proper suffix beats $F$ at a strict mismatch, contradicting $E<F^\omega$. Such a helper cannot be swallowed by the time of a later retained factor in this bin, **before** its merge. Swallowing would put the entire helper inside that factor, increasing the right end by more than $D$. Thus the helper cycles used in the bin are identical or disjoint. They may all be viewed in the factorization immediately before the last event in the bin.

**Packing lemma.** On each such cycle the reported endpoints have circular spacing at least $D$, including across events.

For a single event and a single endpoint there is only one possible reported start. For distinct events label the earlier one 1 and the later one 2. Write $k_2=k_1+r$, with $0\le r<D$. Write $A=F_1^\omega$, $B=F_2^\omega$. Then $B\le A$. At the earlier cut, the infinite continuation in the later retained factor is

$$
X=\text{text}[k_1:k_2]B\ \le K_1 < E_1 < A .
$$

Indeed the key at $k_1-1$ can only decrease after the earlier merge. Remove its common first letter. Also $E_2<B$.

Suppose the second endpoint is $0\le t<D$ steps forward from the first on the same cycle, allowing coincidence. The two backward matches of length $D$ give three cases.

* If $t>r$, the first $t-r$ letters at $E_1$ match the last $t-r$ letters of $F_1$, using the second match. Thus $E_1>A$ by the Lyndon suffix property.
* If $t<r$, the $r-t$ letters just before the first endpoint match both the last $r-t$ letters of $F_1$ and the first $r-t$ letters of $X$. Thus $X>A$.
* If $t=r$, the first $r$ symbols of $E_1$ read exactly $\text{text}[k_1:k_2]$, followed by $E_2<B$. Thus $E_1<X$.

All are impossible. In the reverse direction, if the earlier endpoint is $0<t<D$ steps after the later one, the first $t$ symbols at $E_2$ equal the length-$t$ suffix of $F_1$. This gives $E_2>A\ge B$. For two endpoints at the same event use this last argument with identical factors. The single-endpoint wrap gap follows from the cycle length bound. This proves the lemma.

Consequently at most $n/D$ reports occur in one bin. Over the path we pay

$$
O\left(n\log(2n)+nD+\left\lceil n/D\right\rceil n/D\right).
$$

Take $D=\lceil n^{1/3}\rceil$. Without knowing the final length, take $D=2^j$ for current lengths in $[8^j,8^{j+1})$. Apply the same proof to each epoch with its own maximum length and sum the geometric bounds.

## 4. Producing the script online

The following details justify the time bound. They use the [interval rotation rank argument](optimal.md#where-a-wrap-can-change-the-answer) and the [lifetime estimate](rotation-index.md#1-compressing-the-collection-of-suffix-factorizations). The upper bound on script length itself needs neither index.

**Comparisons.** Keep the right end at coordinate zero and use negative source coordinates. On each prepend intern the new substrings of power-of-two lengths starting there by their two half identifiers, using balanced dictionaries with exact keys. Greedily extending by equal blocks from large to small gives $O(\lambda)$ longest common extension and finite comparisons. Comparing raw text to a periodic key costs the same. Compare at most one period in two pieces, then test the raw word against itself shifted by one period. Two periodic keys need only the sum of their periods by Fine–Wilf, so split the longer-period side into at most three raw pieces. A backward match in Section 2 can use binary search on its length with phase-adjusted forward tests.

**One cycle.** Keep every completed aligned dyadic block of source positions sorted by ordinary suffix. Those finite suffixes never change. Merge child lists as blocks complete, in $O(n\lambda^2)$ total time and $O(n\lambda)$ words. Decompose a start range into $O(\lambda)$ blocks. Binary searches in these lists count ordinary suffixes below a supplied periodic key, or matching its prefix, in $O(\lambda^3)$. For the extreme matching starts descend the leftmost and rightmost nonempty blocks by the same searches.

In a cycle $[l,r)$ one can count rows below a periodic key, strictly or inclusively, restricted to any interval of starts, in $O(\lambda^4)$. Begin with ordinary suffix counts. In each band $h\le r-i<2h$ for dyadic $h$, only starts matching the first $h$ query letters can require a correction. Their span is less than $h$, so they form an arithmetic progression by the [short-window occurrence lemma](https://arxiv.org/pdf/1311.6235#page=2). Recover it from count and extremes. Along it both the ordinary and cyclic comparisons are monotone, each in its own direction, since moving one step left prepends a fixed word. Subtract the ordinary count and add the cyclic count by binary searches. A finite suffix never equals the infinite query. Intersecting with the specified start range preserves the argument. To report an open interval subtract the inclusive lower from the strict upper count, recursively bisecting the start range only at positive counts. This costs $O((1+z)\lambda^5)$ for $z$ reports.

**Active factors.** Keep a factor of length $m$ implicit until it has survived $m$ suffix states including its creation. Then store all its rotations in a shared order-statistic tree until it is popped. There are $O(\lambda)$ implicit factors at once. If a factor begins $s$ positions after the current left edge, its age is $s+1$, so an implicit one has length greater than $s$ and the covered span at least doubles as we pass each one. The total number of rows materialized is $O(n\lambda)$ by the same counting argument, charging the first $m$ states of each materialized factor, including the state at equality. Thus tree maintenance takes $O(n\lambda^3)$ total time and the tree holds at most $n$ rows. A rank among all active factors takes $O(\lambda^5)$ and a report query takes $O(\lambda^6+z\lambda^5)$ by treating the tree and each implicit factor separately.

**Edits.** Pop first, so that the active structure contains exactly the helpers. For old ranks additionally count the retained cycle and the explicitly sorted other popped rows. For new ranks additionally count $H$. The total size of the explicit sorts is covered by the doubling charge. Sort the removed rows by key on each side. In each group of identical keys use consecutive slots starting at the strict rank, which is valid because their labels are identical. Delete in decreasing order, insert in increasing order. One can maintain an explicit sequence and its run count with a balanced sequence tree storing lengths, boundary letters and run counts. A singleton with no pops requires just its insertion. This proves the stated time bound since $n\lambda^6=O(n^{4/3}\lambda^5)$. Stream one batch at a time.

[Prepend.push](prepend.py) implements the script generator. Its interning and block lookups use Python dictionaries, so the deterministic comparison-model bound assumes the balanced-dictionary implementation described above. The code uses an AVL tree for the stored rows. Example replay, with a Python list for clarity:

```python
from prepend import Prepend

p, out = Prepend(), []
for letter in reversed("banana"):
    delete, insert = p.push(letter)
    for i, c in delete:
        old = out.pop(i)
        assert old == c
    for i, c in insert:
        out.insert(i, c)
    print("".join(out))
```

## 5. A binary BBWT lower bound

Let $h\ge7$, $G=0001$, and $F_q=0^q1^hG$ for $5\le q\le h$. Let $E(j)$ encode $j$ in exactly the bit length of $h$, with each bit followed by 1. Make one tail $L$ starting with $0^{h+1}1$, followed in a fixed order by the following two records for every odd $5\le s<h$ and $1\le j<h$:

$$
0\,1^jG\,0^s1^{h-1}01E(h-j),\qquad
0\,1^jG\,0^s1^{h+1}01E(j).
$$

Use the text $F_h^{h^2} L$ of length $\Theta(h^3)$. There are $h^2$ stretches of suffixes of the form

$$
F_q\,F_h^m\,L,\qquad 5\le q<h,\quad 0\le m<h^2.
$$

These displayed factors give the factorization. Each begins with its unique longest zero run and ends in 1. The active factor $F_q$ exceeds the complete copies and the tail comes last.

Fix $1\le d\le h-2$. In rows beginning $1^dG$, the only sources are the runs before the designated markers. No other zero run between ones has length exactly three, even at cyclic seams. The active row and the $m$ complete copies emit 1. Only records of size $j=d$ emit 0. Put $p=h-1-d>0$. Each threshold $s$ contributes

$$
1^p\,00\,1^p
$$

because the two record types order sizes decreasingly and increasingly. Thresholds sort by decreasing $s$ after the complete copies. The active row falls **between the two zeros** when $q=s$, by the three one-run lengths $h-1,h,h+1$. At even $q$ it falls between groups of ones or at an outer edge. Thus each interval has the same end labels in both states and exactly two more transitions for odd $q$.

To check the rest, compare $q$ and $q+1<h$. Remove in the active factor its four marker starts, the first two starts in the long one run, the old first zero and the newly added zero where present. At most seven old and eight new rows are removed. A retained zero with $i$ zeros left has prefix $0^i1^hG$. Only a complete copy can share that prefix, and then the copy always comes first because of its longer following zero run. All other retained starts outside the counted intervals are fixed. The reduced difference is therefore exactly $2(h-2)$ in favor of odd $q$. Restoring rows changes it by at most 30. This gives $\Omega(h)$ variation per selected step for large $h$, hence $\Omega(h^4)$ overall. For arbitrary large $n$ choose $h$ a sufficiently small constant times $n^{1/3}$ rounded down and pad at the left. The chosen suffixes are preserved.

## 6. The two ordinary conventions

For sentinel BWT prepending replaces the old emitted sentinel by the prepended letter and inserts a fresh sentinel at the new start's rank. The other suffixes keep their order. This takes at most three edits. For a linear lower bound, delete the sentinel from the final output. Binary strings of length $n$ with at most $n/8$ runs number at most $2\cdot 2^{n/8}(3/2)^n$ by weighting the binomial sum over transition sets by $2^{-j}$. Even allowing $n+1$ sentinel positions gives fewer than $2^n$ outputs for large $n$. Injectivity gives a final transform with linearly many runs, so telescoping suffices.

For circular BWT the [one-edit bound](bw-distance.md) gives $O(\sqrt n)$ per step. Use the [two helper lists](edit-window.md#5-a-binary-append-and-a-specified-sentinel-position) $Q$, consisting of $0\,1^j G\,01 E(h-j)$ and $0\,1^j G\,11 E(j)$ for $1\le j\le h$. Take

$$
(10000)^m Q\,0\,1^{h+1}G.
$$

For each copy compare the suffix beginning at its first zero with the one beginning one letter earlier. After the terminal marker the circular continuation changes from $00\ldots$ to $10\ldots$. For $1\le d<h$ the intervals beginning $1^dG$ have labels $1^{p+1}00\,1^p$ and $1^p010\,1^p$, respectively, for $p=h-d$. The zero runs in the periodic prefix, including the junction with $Q$, have length at least four. Thus they introduce no competing marker preceded by 1.

Remove both starts at the changed edge where present, the four terminal marker starts and the first two starts of the long one run. Among the surviving starts before this long run the order stays fixed. The later of any two such starts reads the unique $1^{h+1}G$ before wrapping, so they differ by then. The counted intervals retain their end labels and the rest of the output is fixed. This proves a gain of at least $2(h-1)-30$. Choose $h$ a small constant times $\sqrt n$ rounded down, fit $\Theta(n)$ copies and pad at the left. The selected steps suffice.

## 7. Scope and prior work

[Bannai, Köppl and Lipták’s survey, Section 3.1](https://drops.dagstuhl.de/storage/01oasics/oasics-vol131-manzinis-festschrift/html/OASIcs.Manzini.2/OASIcs.Manzini.2.html) distinguishes right-to-left input by character from the [online BBWT algorithm](https://koeppl.github.io/bin/paper/cpm19indexing.pdf#page=3) that receives whole Lyndon factors. Our construction addresses character input with a larger time bound and reports every intermediate change. In [Köppl and I, page 4](https://arxiv.org/pdf/2611.02969#page=4), intermediate states need not be the BBWT of the consumed text. The sentinel update is classical. [Jeon and Köppl](https://www.mdpi.com/2227-7390/13/7/1070) study sensitivity to single edits. [Inenaga, Theorem 18](https://hexagonmath.org/pdf/2612.04353v1#page=18) gives an ordinary BWT one-edit upper bound. See the [dated search](../../research/log/2026-12-30.md#2147-utc05--suffix-paths-and-online-bbwt) for coverage. We have not established priority.

From the project root run `python3 -B BBWT/notes/suffix_paths_check.py`, `python3 -B BBWT/notes/prepend_check.py` and `lake env lean -DwarningAsError=true BBWT/notes/SuffixPaths.lean`. Lean checks the two directions of local endpoint separation under the displayed match, order and suffix hypotheses. It does not derive these hypotheses from Chen–Fox–Lyndon factorization or verify the entire theorem and algorithm.
