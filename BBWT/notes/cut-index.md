# BBWT queries after arbitrary substitutions

30 December 2026 · [Whole text](cut_index.py) · [Arbitrary intervals](fragment_sa.py) · [Lean lemmas](CutIndex.lean) · [Research log](../../research/log/2026-12-30.md#2232-utc05--bbwt-queries-after-arbitrary-substitutions)

**Research draft.** The proofs below are by hand. The implementations test the reductions using static indexes that rebuild after edits. The time bounds use published deterministic dynamic string data structures. Priority remains open.

## 1. Proposed theorem

Let $T$ have fixed length $n\ge1$ over an ordered integer alphabet of size $n^{O(1)}$. Use a word RAM with sufficiently large $\Theta(\log(2n))$-bit words. Write $\widetilde O$ to suppress powers of $\log(2n)$. There is a deterministic index with $\widetilde O(n)$ initialization time and space and the following **worst-case** times. Each query may specify a different nonempty substring $W=T[l:r]$ of length $m$.

| Operation | Time |
| --- | --- |
| Substitute a letter at any position of $T$ | $\widetilde O(1)$ |
| Select the $j$-th finite suffix of $W$, or rank a given suffix among them | $\widetilde O(1)$ |
| Access, character rank or select in the BBWT of $W$ | $\widetilde O(\sqrt m)$ |
| Map between a BBWT slot and its source position, strict row rank, LF or inverse LF | $\widetilde O(\sqrt m)$ |

The last two lines also apply to the whole word. In this case [the binary OMv reduction](switch.md) would rule out a query bound $O(n^{1/2-\epsilon})$ for any fixed $\epsilon>0$ with polylogarithmic substitutions, for access, bit rank, bit select or strict source-row rank. Thus the proposed upper bound meets that **conditional exponent** at the fast-update endpoint. The algorithm itself needs no conjecture. The [next draft](tradeoff.md) addresses intermediate update exponents. The [31 December extension](probes.md) includes the two stable slot maps, LF and $\Psi$, and rules out any truly sublinear whole-output run query here under OMv.

The key operation is to find every source position that passes a fixed threshold when we change its finite suffix to its periodic BBWT key. We will return them in groups. A bound on the number of groups alone would not give the running time.

## 2. Primitives and space accounting

Use [Kempa and Kociumaka, Theorem 10.16](https://arxiv.org/pdf/2201.01285#page=74) for dynamic ordinary suffix array access. Use their [dynamic strings and internal pattern matching, Section 8](https://arxiv.org/pdf/2201.01285#page=61) for longest common extensions (LCE) and short-window pattern matching (IPM). See also the [discussion by Duyster and Kociumaka](https://arxiv.org/pdf/2503.03488#page=3). These operations take deterministic polylogarithmic time. Substitute by deletion and insertion, or split off the old letter and concatenate with a new one. Use the same alphabet throughout, with a special case for empty strings. IPM on two fragments uses temporary splits. Its answer for a pattern of length $h$ in a window of length at most $2h-1$ is an arithmetic progression represented by its extremes and size, possibly empty.

**31 December interface clarification.** For the ordinary suffix arrays use [Proposition 10.15](https://arxiv.org/pdf/2201.01285v1#page=74) with a permanent unique least terminal symbol and ordered positive input codes. Omit the terminal-only suffix from all finite selections and ranks. Use the [corrected mark enumeration](../../Audit2026/marks.md) inside the suffix oracle. Keep a reverse string as well for backward extensions. The operation budget for a length-$b$ instance can be a large constant times $b+1$, increased to include the alphabet and reserved symbols. Retain only initialization and real updates in the operation history. Each temporary query starts from this bounded history with spare capacity and is undone immediately.

We use one global dynamic string for comparisons and IPM, and ordinary dynamic suffix arrays for every full aligned dyadic block of $T$. For the whole-text-only version one suffix array suffices. Total indexed length is $O(n\log(2n))$. Initialize by character insertions. Each substitution affects one path of blocks. Every logarithm of a local alphabet, length or history size below is $O(\log(2n))$.

Here are explicit implementation details for bounding history. Undo temporary writes of read-only operations, including temporary splits, by recording old values on a stack. Store answers as positions, counts and lengths before undoing. Each operation has a worst-case bound, so undoing it and reusing the state preserves the bound. For a structure of fixed length $b$ using cumulative history, refresh every $2b$ substitutions affecting it. At epoch start save a snapshot of its string by retaining a root of a path-copying balanced tree. In the first $b$ edits insert one snapshot character per edit into a fresh structure. Queue all incoming edits. In the second $b$ edits replay two queued edits per edit in order, including new arrivals. At epoch end the fresh copy is current. Thus each instance sees only $O(b)$ retained operations including its construction. Its stored strings have polynomial total length and only $\widetilde O(b)$ memory cells can have been written. A retired copy can be reclaimed over the next epoch at polylogarithmic cost per edit. This accounting also works for the one global string. Local queries to the suffix array do not need to advance any epoch. The auxiliary trees below use $\widetilde O(n)$ space.

Two facts will be used repeatedly.

* In a span of starts less than $h$, occurrences of the same length-$h$ pattern form an arithmetic progression. For three consecutive occurrences the two gaps are periods of the pattern with sum less than $h$. By Fine–Wilf their gcd is a period. The overlapping copies then spell a word with this period, so any gap larger than the gcd misses an occurrence. See [internal pattern matching](https://arxiv.org/abs/1311.6235).
* Along such a progression each earlier suffix is the next one with the same step word prepended, when all suffixes share a right end beyond the starts and the same continuation. Indeed the step is shorter than $h$. Comparing neighbors therefore always gives the same direction. Two occurrences suffice to determine it. This applies to finite and infinite continuations, including ties.

## 3. Finite suffix selection on an interval

For this section use absolute positions. All intervals are half-open and all ranks start at zero. Partition $[l,r)$ into $O(\log n)$ aligned dyadic blocks. For $i$ in block $[a,b)$ write $L_i=T[i:b]$ and $S_i=T[i:r]$. Always $L_i\le S_i$. For a nonempty fragment $X$ of $T$ let

$$
G(X)=\{i:L_i\le X\le S_i\},\qquad
C(X)=\#\{i:S_i<X\}=\#\{i:L_i\le X\}-|G(X)|.
$$

The first count on the right follows by binary search in each block's suffix array using LCE. To find $G$, group positions by $h\le b-i<2h$ for powers of two $h$. Membership forces $L_i$ to be a prefix of $X$. Cap $b-i$ by $|X|$ and $b-a$. Find the starts matching $X[0:h]$ in the band by IPM. The search window, including the last $h-1$ characters, fits inside the block and has length at most $2h-1$. Both $L_i$ and $S_i$ are monotone on this progression, potentially in opposite directions. Trim it by the two inequalities using binary searches and orient the result by increasing $S_i$. This gives $O(\log^2(2n))$ sorted progressions in polylogarithmic time.

For a zero-based requested rank $j$, let $Y$ be the unknown $j$-th full interval suffix. Search each block array for the last local suffix with $C(X)\le j$ and take the greatest such $X$ across blocks. This is the greatest $L_i\le Y$, which exists since the position giving $Y$ has $L_i\le Y$. Every $S_i$ in $[X,Y]$ belongs to $G(X)$. Therefore select rank $j-C(X)$ among the full suffixes in these progressions. For example, binary search each progression for its last item of rank at most that offset in the union, evaluating a rank by binary search in every progression. Take the greatest surviving candidate. All full suffixes are distinct. All comparisons use LCE and all costs are polylogarithmic.

This also gives inverse suffix array queries directly via $C(S_i)$. The inclusive inequalities in $G$ are important. In the last block $L_i=S_i$.

## 4. Finding a factor and its equal copies

From here use relative coordinates on $W$ and $S_i=W[i:m]$, including $S_m$ empty. Write $W$ as a nonincreasing product of Lyndon words. For a position $i$ in a copy of $F$, write $V$ for the nonempty suffix of that copy starting at $i$, and $R$ for the text after the copy. Its BBWT key and ordinary suffix are

$$
K_i=V F^\omega,\qquad S_i=V R<K_i .
$$

Indeed $R<F^\omega$ by inserting factors from right to left starting with the empty word. Each inserted factor $H$ satisfies $H^\omega\le F^\omega$, using the agreement of finite and periodic order on Lyndon words. Prepending $H$ to a word below $F^\omega$ keeps it below, as $H F^\omega\le F^\omega$. Equivalently compare at the first mismatch after cancelling full copies of $H$. In particular $R<FR$. Factor starts are exactly the successive strict record minima of finite suffix order scanning from left to right. At each next boundary the suffix drops, while a proper nonempty suffix of a Lyndon word loses to its start at a strict mismatch.

Maintain on each dyadic node $[a,b)$ a list of $O(\log(2n))$ starts containing a minimizer of $T[i:b]U$ for **every** common finite continuation $U$. Leaves are immediate. For an internal node take the union of the child lists. It contains a minimizer since the left child may take the right child's text followed by $U$ as continuation.

1. Find the least candidate suffix with an endmarker greater than all letters. Discard every candidate which is not a prefix of this winner before the marker. It loses at a mismatch for every continuation. A longer extension of the winner would beat it at the high marker and is impossible.
2. Among survivors with $h\le b-i<2h$, for each dyadic $h$, retain only the two extreme positions. They all match the same first $h$ letters. The **complete** progression of these occurrences between the extremes may include noncandidates. Even so, monotonicity on the full progression puts a minimum of the surviving subset at an extreme.

A merge costs polylogarithmic time using LCE. Only ancestors of the edited letter change, since summaries are independent of text outside the node. To minimize the actual suffix over any range of starts, compare the candidates on its canonical cover with the true right end $r$. To find the first start whose suffix is below a given suffix, scan the cover left to right, then descend the first qualifying node, testing minima of left children. Inclusive tests work as well. Use $m$ when there is no nonempty qualifying suffix.

The factor containing $x$ begins at the winning start $a$ on $[0,x]$ and ends at the first start strictly below $S_a$. Two further binary searches on text positions find the whole maximal block of identical copies by comparing the owning factors to $F$. This works because factor values are nonincreasing. All these operations are polylogarithmic.

## 5. Reporting a cut without scanning all blocks

Fix an actual nonempty suffix $X=S_z$. The output is a compressed list

$$
A(X)=\{i:S_i\le X<K_i\}.
$$

Within a maximal block of copies of $F$, a residual length $d=|V|$ can contribute only if

$$
d\le |X|,\qquad V=X[0:d],\qquad R\le S_{z+d}< F^\omega .
$$

These conditions are also sufficient. There is at most one such length per block. For $d<d'$ the match for $d'$ would make $S_{z+d}$ start with a nonempty proper suffix of $F$ of length $d'-d$, beating $F^\omega$ at a mismatch. At fixed $d$ the key is constant and $S_i$ strictly decreases through the copies from left to right. Thus it suffices to find a crossing in the **last** copy. Binary search gives the multiplicity in a terminal segment of copies.

Choose an integer $D\ge1$. The following two passes take $\widetilde O(D+m/D)$ time.

**Short residuals.** For each $1\le d<D$ with $d\le |X|$, set $B=S_{z+d}$. Find the first block whose remainder after its last copy is at most $B$. To do so find the first position $t$ with $S_t\le B$ and take the block owning $\max(0,t-1)$. Indeed block ends are record minima. All ends before $t$ fail, and the first end at or after $t$ has suffix at most $S_t$. For $t=0$ take the first block, and for $t=m$ take the last.

Test this block and its immediate successor, testing the successor even if the first root is shorter than $d$. No earlier block qualifies. If there is a second block with root $J$, the remainder after the first begins with $J$, so $B$ is above $H^\omega$ for every still later root $H<J$. In fact $J$ exceeds $H^\omega$ at a mismatch. It cannot be a prefix, since a shorter prefix would be at most $H$ and a longer one would have a border. A later root thus fails the upper test. Both candidates can be necessary. For `bcac` at $X=$ `cac` both `bc` and `ac` cross at $d=1$.

**Long residuals.** Sample positions $0,D,2D,\ldots<m$ and deduplicate their owning blocks by endpoints. Every block with root length $p\ge D$ contains a sample, since its total length is at least $D$. For each such block with last copy ending at $e$, process bands

$$
h\le d\le\min(2h-1,p,|X|),\qquad h=D,2D,4D,\ldots .
$$

Use IPM to find starts $i=e-d$ matching $X[0:h]$ in each nonempty band. As in Section 3 this is a single progression. The $S_i$ are monotone on it. Moreover within **one copy** their order agrees with that of $K_i$. A mismatch inside both residuals settles both comparisons. If one residual is a proper prefix of the other, cancellation leaves comparisons of $Z$ with $UZ$ for $Z=R$ and $Z=F^\omega$, where $U$ is a proper nonempty suffix of $F$. Both $Z$ lie below $U^\omega$, so both satisfy $Z<UZ$.

In increasing suffix order binary search for the last $S_i\le X$ on this progression. If any qualifying position crosses, this one must cross too, by the key order. Test it directly. The uniqueness of $d$ finishes the block. The number of sampled positions is $O(1+m/D)$. Set $D=\lceil\sqrt m\rceil$.

## 6. Turning a cut into BBWT queries

Use LCE to compare a raw fragment with a periodic row. Compare one period in at most two pieces, then compare the raw fragment with itself shifted by a period. The first disagreement with that shift is the first disagreement with the periodic continuation. If the fragment is exhausted it is smaller. For two periodic keys compare up to the sum of their periods by Fine–Wilf, splitting the longer-period side into at most three raw pieces. A single prefixed letter costs one extra comparison and a cyclic shift.

Write $P(Q)=\#\{i:K_i<Q\}$. For a finite suffix $X$ of zero-based suffix rank $t$,

$$
P(X)=t+1-|A(X)|.
$$

Here the size sums group multiplicities. In particular the row at $z$ itself crosses. A strict comparison on the left would omit it even for a one-letter word. For an infinite probe $Q$ (a key or a letter followed by a key), find the greatest finite suffix $X<Q$ by binary search in the suffix array of $W$. Return zero if none exists. From $t+1$ subtract precisely the weight in $A(X)$ whose keys are at least $Q$. This gives $P(Q)$ since $S_i<K_i$.

For slot $j$ let $K$ be its unknown key. Find the last suffix $X$ satisfying $P(X)\le j$, using the finite formula inside binary search. This is the greatest suffix below $K$, since finite and infinite strings never tie. It exists by $S_i<K_i$ for the target row. Every key in $(X,K]$ is represented with its full multiplicity in $A(X)$. Indeed its source suffix is smaller than the key, hence at most $X$. Sort the representatives by periodic key and take weighted offset $j-P(X)$. This uses $\widetilde O(\sqrt m)$ time including all nested searches.

Equal infinite keys arise exactly at one fixed offset in copies of the same Lyndon factor, by primitivity and uniqueness of the least rotation. Break ties by increasing source position. The selected representative describes the last copy, so the offset within its weight gives the actual source position. Conversely a source row has strict rank $P(K_i)$, and adding the number of earlier copies gives its slot.

The label is the cyclic predecessor letter in the source factor. Shifting that position back or forward within the factor and adding the same tie offset to the new strict rank gives LF or its inverse $\Psi$. For a letter $c$ let $B_c$ count letters below $c$ in $W$, available by binary search on first letters of finite suffixes. Then zero-based select of occurrence $k$ is $\Psi(B_c+k)$ for valid $k$. For the prefix ending just before slot $j$ with key $K$ and label $a$, rank is

$$
P(cK)-B_c+[a=c]\,(j-P(K)).
$$

Indeed the rows with predecessor $c$ shift bijectively to the first-column bucket for $c$, in stable order. For the entire output use the bucket size. This proves the claimed query bounds.

## 7. Verification and related work

Run from the repository root with assertions enabled.

```sh
python3 -B BBWT/notes/cut_index_check.py
python3 -B BBWT/notes/fragment_sa_check.py
lake env lean -DwarningAsError=true BBWT/notes/CutIndex.lean
```

[Whole-text tests](cut_index_check.py) compare expanded crossings at every small suffix anchor and exercise both extreme thresholds as well as the balanced one. [Interval tests](fragment_sa_check.py) check finite suffix selection and the composed BBWT queries against a direct oracle with explicit periodic expansion. Views must be reopened after edits. The Python backend rebuilds static suffix arrays and range indexes, so its update time is much higher than the theorem's. [Lean](CutIndex.lean) verifies weighted cut counting, the predecessor bracket and the finite equality case in a model of ordered ranks. The string lemmas, progressions, algorithms and time bounds remain hand proofs.

[Substring Suffix Selection](https://arxiv.org/abs/1309.5618) addresses static text. [Minimal Suffix and Rotation of a Substring in Optimal Time](https://arxiv.org/abs/1601.08051) studies related static minima and significant suffixes. [Dynamic Suffix Array](https://arxiv.org/abs/2201.01285) supplies the whole-text primitives. [Constructing and indexing the bijective and extended BWT](https://koeppl.github.io/bin/paper/infcomp24bbwt.m.pdf) and the [BBWT survey](https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.Manzini.2) provide the transform background. Our [deque construction](deque-index.md) uses local periodic orders that an internal edit can invalidate at many positions. Here we only maintain ordinary suffix arrays and short lists of candidate minima. The proposed contribution is the reduction, particularly the two searches for active blocks and the use of finite predecessor cuts. See the [dated search record](../../research/log/2026-12-30.md#2232-utc05--bbwt-queries-after-arbitrary-substitutions) for scope and uncertainties.
