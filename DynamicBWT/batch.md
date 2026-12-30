# Concentrating the effect of many edits at a single substring length

30 December 2026 · [Binary construction](batch_witness.py) · [Script planner](batch_script.py) · [Tests](batch_check.py) · [Depth bands](bands_check.py) · [Lean lemmas](Batch.lean) · [Log](../research/log/2026-12-30.md#2332-utc05--many-edits-at-one-substring-length)

**Research draft.** Let $d_j(T)$ be the number of distinct factors of length $j$ in $T$, with $d_0=0$ and zero beyond the end. Write $\kappa_j=d_{j-1}-2d_j+d_{j+1}$ for $j\ge1$. For a collection use the union of its factor sets. A change $\Delta$ is final minus initial. All logs are base two.

**31 December correction.** The [frozen proof](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/DynamicBWT/batch.md#L127-L176) allowed an edited first record, which can add a whole-document contribution to the exact join formula. Require a helper first, as in the generator. A repeated factor can enter the serial field when it branches on just one side. The exclusion below now applies only to two-sided branching. See the [audit](../Audit2026/sensitivity.md), [capped charge](../Audit2026/Capped.lean) and [extension to many changed indices](spread.md).

## 1. Proposed bounds

Let $n$ be the larger length and $1\le k\le n$ the edit budget. Set

$$
L=\log(2n),\qquad F(n,k)=\min\left\{n,\sqrt{\frac{nkL}{\log(2+n/(kL))}}\right\}.
$$

For at most $k$ letter edits or moves of contiguous blocks, the maxima of **both** quantities below have order $\Theta(F(n,k))$.

$$
\max_j |\Delta\kappa_j|,\qquad \sum_j |\Delta\kappa_j|.
$$

The same holds for joining pairs of words in a collection up to $k$ times, or reversing these joins, with $n$ the total length. Binary examples suffice separately for substitutions, deletions, insertions, moves of single letters, and joins. The upper bounds are alphabet independent. Thus even a single coordinate can account for the full worst-case order in every $\ell_p$ norm, $1\le p\le\infty$. The [earlier support question](corners.md) counts indices regardless of multiplicity.

**Prescribing the length.** For $1\le m\le n$ put $R=n/m$ and

$$
P(n,k,m)=\min\left\{ km,\frac{R\log(2R)}{\log(2+R/k)}\right\}.
$$

For $256(2+\lfloor\log n\rfloor)\le m\le n/64$ the maxima of $|\Delta\kappa_{m+1}|$ and $\sum_{m\le j-1<2m}|\Delta\kappa_j|$ are both $\Theta(P(n,k,m))$. The upper bound holds for every $1\le m\le n$. The constants delimiting the matching binary construction are conservative.

**Computing a script.** Decorate each slot of the ordinary BWT with two LCP depths defined below. For a single text with a unique least sentinel, we can find an insertion/deletion script of $O(F(n,k))$ complete slots in $\widetilde O(\sqrt{nk})$ worst-case time after near-linear preprocessing, using dynamic suffix array primitives. This also supplies a sharp worst-case size script for plain BWT by forgetting the depths, in view of the [earlier run lower bound](../BBWT/notes/bw-distance.md). The algorithm does not compute a shortest script for an individual pair.

## 2. A direct bound on any band of lengths

### Signed events

In the suffix order of $T\bot$, a row carries its preceding letter, including the wrap at the start. At the right endpoint of each adjacent pair with unequal letters record its LCP depth as a **boundary**. Also record a **gap** depth for each pair of consecutive occurrences of a letter which are nonadjacent in the row order. Use a missing value for absent records. With $e_j$ denoting a unit vector, the [LF recurrence](README.md#2-two-kinds-of-pairs-suffice-for-the-complete-substring-profile) gives

$$
\kappa=-e_1+e_{|T|+1}+\sum_{v\in G}e_{v+1}-\sum_{v\in B}e_{v+1}.
$$

Indeed the affine continuation beyond the last length has slope $-1$ and the predicted value at zero is one. The two corrections impose zero on both sides, also for the empty text.

Group rows by the first $m$ cyclic letters. Only pairs within a group contribute to the band of depths $[m,2m)$. Within it we can use just the **ordered sequence of length-$2m$ contexts and preceding letters**. Pairs with equal such contexts are ignored. Changing the order inside a tied context can affect individual records. It preserves their signed histogram in this band.

**Order within tied contexts.** Use a threshold $t$ with $m\le t\le2m$. In one length-$t$ subinterval containing $s$ rows of $q$ different labels, there are $s-1$ adjacent pairs and $s-q$ consecutive equal-label pairs, with common pairs canceling. Thus the number of gaps minus boundaries of depth at least $t$ in the group is the sum of $1-q$ over these subintervals. Differencing successive thresholds proves invariance of the signed histogram under permutations within tied length-$2m$ contexts. This argument also works after deleting rows and forming records anew.

### Common rows and the cost per group

Describe the two texts by $O(k)$ common disjoint stretches, allowed to change order, with $O(k)$ unmatched letters on each side. Each edit cuts a constant number of stretches. Mark as far the starts with their predecessor and the following $2m$ letters starting there inside one such stretch. All other starts, including the sentinel, are near. There are $O(km)$ near starts and their forward shifts by $0,\ldots,m-1$ together occupy $O(km)$ positions on the cycle. This follows by enlarging each near interval by $m$ to the right.

The far rows have identical multisets of length-$2m$ contexts with labels in the two texts. Hence the signed histograms computed on far rows alone agree by threshold invariance. To compare a full group to its far subsequence let $a$ be its number of near rows and $b$ the number of rows outside a most frequent label. Deleting one row disturbs at most itself, the next row and the next occurrence of its letter. The absolute change costs at most ten events. Deleting the near rows thus costs at most $10a$. Alternatively, both the full and far groups can be made monochromatic with at most $b$ deletions each, giving zero signed events. The cost is at most $20\min(a,b)$.

Inside the group choose a maximal matching of unequal labels with at least one near endpoint per edge. If no unmatched near row remains, $a$ is at most twice the matching size. Otherwise all unmatched rows share the label of an unmatched near row, so $b$ is at most twice that size. It suffices to bound the combined matching size $M$ in each text separately.

### A capped occurrence count

Here is a refinement of the [weighted matching argument](../BBWT/notes/bw-distance.md#2-a-weighted-count-of-matched-edges). Let $N$ be the cycle length. If $N\le m$ there are no matched pairs. Orient each edge with a near start first. Let $S$ contain all forward shifts of near starts by less than $m$. Put $w=\max(1,\lfloor N/(km)\rfloor)$, so $w|S|=O(N)$.

For an endpoint $e$ let $C_t(e)$ count occurrences of its preceding $t$ letters on the cycle. For $\lfloor m/2\rfloor\le t<m$ the following fact is useful.

**At most one left extension of a given context can have more than $B=\lceil 8N/m\rceil$ occurrences.** This is trivial for $m\le8$. Otherwise, if an occurrence has a preceding occurrence within distance $t/2$, that distance is a period of the context and determines the letter just before the current occurrence. Any two such periods have sum at most $t$, so by Fine–Wilf their gcd is a period. They predict the same letter. The cyclic gaps longer than $t/2$ number at most $2N/t\le B$.

Set $C=(w+1)B$ and truncate every count at $C$. Form a potential by multiplying the truncated counts over all endpoints and taking $w$ extra copies for endpoints in $S$. At step $t$ shift the two starts of each edge right by $t$. All shifted endpoints are distinct. Their two old counts agree before truncation, say $s$, and the new counts $u,v$ satisfy $u+v\le s$ because the preceding letters differ. If $s\le C$, the binomial theorem gives

$$
(w+1)u^w v\le s^{w+1}.
$$

If $s>C$, at least one child is at most $B=C/(w+1)$, so the same inequality holds after truncation. Charge $w$ extra copies of the first endpoint and one ordinary copy of the second. Unused factors never increase. The potential falls by a factor at least $(w+1)^M$ at each of at least $m/2$ steps and remains positive. Thus

$$
M=O\left(\frac{N\log(2N/m)}{m\log(2+N/(km))}\right).
$$

We also have $M=O(km)$. One can use the common larger size $n+1$ for both caps and for choosing $w$, since $|S|=O(\min(n+1,km))$. This proves the claimed band bound. The endpoint corrections cost at most two.

**Collections.** Concatenate nonempty words with distinct fresh separators. Keep the same separator between pieces wherever possible. For joins, order the original words by their positions in the final collection, then delete just the joined separators. Empty words can be ignored. The resulting length is at most $2n$. All factors containing separators occur only once, so to recover the union profile subtract

$$
(|T|-j+1)_+ - \sum_i (|W_i|-j+1)_+
$$

at positive lengths, where $T$ now denotes the concatenation. At depths $m\ge1$ a ramp of size $s$ has a single second difference at depth $s$. Unchanged lengths cancel. At most $O(\min(k,n/m))$ relevant terms remain in the band, which fits the bound. At index one the union alphabet is unchanged.

## 3. A short script for the whole decorated transform

Here is a second upper proof and a way to find the script without listing every near position. Use the [dynamic index model](README.md#3-finding-a-short-edit-script-for-the-output) and its disjoint-piece batch description, with $O(k)$ pieces and unmatched letters. Count every descriptor in the budget or omit empty literals. Use the capacity and word-size assumptions of that index, with a polynomial-size integer alphabet for the oracle. The suffix oracle supports character access, LCE, SA, inverse SA and the edits in polylogarithmic time. Keep a balanced sequence of BWT slots with subtree boundary maxima and per-letter neighbor trees.

**Two depths.** Use the [parameters and weighted proof for BW-distance](../BBWT/notes/bw-distance.md#2-a-weighted-count-of-matched-edges). For clarity take $S=n/(kL)$. When $S<16$, replacing the entire output costs $O(F)$ and $\widetilde O(\sqrt{nk})$ time. Otherwise take

$$
w=\lfloor S^{1/4}\rfloor,\quad U=\lceil n/(kw)\rceil,\quad
D=\left\lceil\sqrt{nL/(k\log(w+1))}\right\rceil .
$$

Then $D\le U$ by $w^2\log(w+1)\le S$. Rounding logs to integer bit lengths or choosing comparable dyadic parameters with $D\le U$ only changes constants.

1. Discard unmatched rows and sentinel starts. From each retained stretch discard its first start and the last $D-1$ starts, clipping to its length. Also discard old exceptions to a modal preceding label in each length-$U$ group and their mates. The [modal estimate](README.md#3-finding-a-short-edit-script-for-the-output) bounds this cost by $O(kD+nL/U)=O(F)$. Paired survivors share their label and length-$D$ context across texts.
2. Within each length-$D$ group call a survivor near if fewer than $U$ letters from its start remain in the stretch. Let $a$ count near rows and $b$ count nonmodal rows in this surviving group. Then $\sum\min(a,b)=O(F)$. Indeed apply the same maximal matching argument as in Section 2 to the old rows. Use all shifts $0,\ldots,D-1$, no cap, and extra weight $w$ on the last $U$ positions of each stretch. All shifted near endpoints are there. The initial log potential is $O((n+wkU)L)=O(nL)$, so there are $O(nL/(D\log(w+1)))=O(F)$ matched edges. No matching has to be computed.
3. Drop the $p$ near nonmodal rows and their mates. There are $q=a-p$ near modal rows and $b'=b-p$ nonmodal rows left. Call the latter anchors. They are far. Their label sequence in the two orders agrees. Indeed their length-$U$ contexts survive, and ties have identical labels by step 1.

**Two ways to align a group.** One can drop all $b'$ anchors per side and align the modal letters. Alternatively keep every anchor in order and align the modal stretches between them, including the two ends. Keep the common number of modal letters in each stretch, trimming the excess from its end. The numbers of far modal letters in corresponding stretches coincide. Each far modal letter compares against every anchor within $U$ letters, because otherwise different labels would have survived the modal filtering in the same length-$U$ bucket. Thus the number of excess letters per side is at most $q$. Choose the cheaper alignment from the actual stretch lengths. Counting the $p$ already dropped gives cost per side at most $p+\min(q,b')=\min(a,b)$.

**Depths.** Temporarily form the records on the two filtered lists in a group after step 3, using only neighbors in that group. Their aligned slots disagree in $O(\min(q,b'))$ records before the final trimming, in the following sense.

* If the anchors are dropped, count record disagreements on the matched modal slots only. At most $b'$ such slots on either side can have nonempty records because they must immediately follow an anchor. This option is used only if $b'$ is at most the cost of trimming.
* If the anchors are kept, there are at most $2b'$ slots with records per side by the same run count. For a second bound, conceptually remove all $q$ near modal letters on both sides. The remaining lists agree slot by slot in length-$U$ context and label. Every boundary has unequal contexts at depth $U$. Every gap does too, since its interval contains another label. Thus all within-group records now agree. Removing the near letters touched at most $2q$ other slots per side by the neighbor rule. Anchors still correspond by rank among anchors. Modal stretches containing no near letter on either side also correspond exactly. At most $2q$ stretches contain a near letter somewhere. In those stretches only their first modal slots can carry records. This bounds all disagreements on the matched slots by $O(q)$ as well.

Applying the chosen trimming or anchor deletions disturbs only constantly many additional records per deletion. To concatenate the surviving groups, note that the label sequence and length-$D$ context sequence agree. A predecessor relation crossing groups has the same depth because the contexts already differ. Whether such a record is present is determined by the common label sequence. Within-group records still have their original depths. Finally restore all unmatched slots on both sides. Each insertion affects only itself, its successor and its next equal letter. Hence only $O(F)$ surviving decorations can differ. Replace every such slot by deletion and insertion.

By the signed event formula this proves $\sum_j|\Delta\kappa_j|=O(F)$, also for collections by the ramp correction of Section 2, which costs $O(k)$ overall including index one.

### Finding the alignment

The old mixed groups at depth $D$ can be enumerated in time $\widetilde O(1+nL/D)$ by [reporting deep boundaries](README.md#3-finding-a-short-edit-script-for-the-output). Do the same at $U$. Use the old SA and inverse SA to translate preliminary deletions to text positions and old ranks. For mixed $D$ groups, subtract preliminary deletions from the old constant stretches by rank counting and recompute the mode. List just the nonmodal survivors. Their total number is at most the original nonmodal count because deletion cannot increase the minimum number of exceptions. Classify them as near or far by their stretch endpoints.

After applying the text edits, use new inverse SA to locate the ranks of inserted or removed-from-consideration starts on the new side, and also of the far anchors. A sorted list of skipped ranks supports rank and select in each filtered order by binary search. Every $D$ group has the same projected range on both sides. Sorted projected anchor ranks therefore give the exact modal stretch lengths. Groups originally homogeneous need no processing. The near modal positions are never queried.

Temporarily replay the resulting letter script on the sequence tree. Mark the neighbors affected by the operations and all surviving slots whose **old** boundary depth was at least $D$. Every unmarked surviving slot has the same predecessor relations throughout the deletion and insertion stages. Its boundary, if present, has depth below $D$. Its gap, if present, has depth at most the boundary depth by prefix contiguity. Both values are fixed by the preserved length-$D$ contexts. Query the marked slots by new SA, neighbor and LCE operations and change only actual discrepancies. For instance in `baa` to `baaa` at $D=1,U=2$ the surviving `b` boundary changes from one to two without being exposed by the letter script. The deep check catches it.

This takes $\widetilde O(kD+nL/D+nL/U)=\widetilde O(\sqrt{nk})$ time in the large-$S$ regime, with the same near-linear space as the [dynamic index](README.md). Only $O(F)$ slots need to be written in the output script. The [Python model](batch_script.py) uses rebuilt suffix orders and scans for the oracle and reporting steps. The projection and choice of alignment use the sparse ranks.

## 4. A single large coefficient over two letters

Let $h=2^b\ge4$, $d\ge1$, $1\le f<h$, and $K'=fh^{d-1}$. Make $f$ bundles with $(h+1)K'$ records in total. In each bundle include

* one helper for every vector $x$ of $d$ digits from $0,\ldots,h-1$, with left and right vectors both $x$,
* one edited record for every vector $z$ of $d-1$ digits, with left vector $(z,h-1)$ and right vector $(0,z)$.

A record is the reverse of its left arm, then a marker, then its right arm. Place a helper first, with the remaining records in any fixed order. Begin and end the word with a separator and put a single separator between consecutive records. The ordinary separator is `01111110` and the ordinary marker is `011100`. Helpers always use the ordinary marker. In the edited records use one of the following transitions.

| Operation | Before | After |
| --- | --- | --- |
| Substitute | `011110` | `011100` |
| Delete | `0111100` | `011100` |
| Move | `0111100` | `011100`, moving a one to the following separator to make seven ones |
| Join | `01` ends one word and `1100` starts the next | `011100` |

Reverse deletions for insertions. Each variant uses exactly $K'$ operations. There are no changes to arms.

Choose guards $H_1,H_2\ge16dh$ differing by at most one. On side $i$ an arm read outwards is a zero array of length $H_i+8dh$ or one more. Put the bundle number in the $2b$ letters just before position $H_i$, encoded as $b$ binary digits, each followed by a zero. Number positions from zero. On the left traverse the digits in their given order, on the right in reverse order. For traversal step $s=0,\ldots,d-1$ with digit $v$, put one at

$$
H_1+4hs+2v\quad\text{on the left},\qquad
H_2+4hs+2(h-1-v)\quad\text{on the right}.
$$

In the final $2t$ letters of both arms put the positive serial number of the record, using $t$ bits each followed by zero, where $t$ is the bit length of the total record count. The fields are disjoint since $t\le (d+1)b+1$ and the digit blocks occupy $4dh$ positions. Arm ones are isolated. We optionally prefix the whole word by arbitrary extra zeros.

Consider the depth

$$
m=H_1+H_2+6+4h(d-1)+2(h-1).
$$

**Localizing repetitions.** Sum the [bilateral orders](corners.md#2-a-binary-family-with-many-negative-coefficients) of length-$m$ factors. This equals $\kappa_{m+1}$ also for a union, since every two-sided extension word has a unique middle. A unique occurrence contributes zero unless it is an entire document. No document has length exactly $m$. In the split case the initial document includes a helper, internal documents between cuts contain at least two arms and a separator, and the final one either includes another record or has only a marker fragment, arm and separator, shorter than $m$.

Complete separators fix an occurrence because a full serial tag is visible on at least one side. The run of six or seven ones fixes the alignment. To the left of the first separator any full tag-sized field is all zeros and hence distinct from every serial. Factors in the initial padding that do not contain a full separator have unchanged extension sets. Indeed a length-$m$ factor there consists of zeros and possibly a terminal proper separator prefix, and such a long zero stretch occurs nowhere else. Elsewhere $m$ exceeds an arm length plus two token lengths. Thus a repeated factor of interest contains a complete marker and no separator. It has a unique marker alignment from the run of three or four ones. Reaching an end of a word near a split would require passing a separator. Both sides therefore extend at every occurrence.

**Counting branches.** Nonzero order requires branching on both sides. A branch on side $i$ must be at a bundle bit, a digit position, or after all digits. A repeated factor branching on both sides cannot reach a serial field on either side at this depth. More explicitly, branching on the other side needs at least $H_{3-i}-2b$ letters. This leaves less than $H_i+4hd$ letters, since $2b<2h$. Nor can a bundle bit branch, because the other side would then have to branch beyond its last digit position. For a marker of length seven the available sum decreases by one, and any actual bundle bit lies at least two letters before $H_i$, so the exclusion still holds.

For the ordinary length-six marker the two branching offsets must sum to $4h(d-1)+2(h-1)$. The offsets within a block sum to at most $4(h-1)<4h$. Hence the two completed-block counts sum to $d-1$ and the two tested digits are the same value $v$. An old length-seven marker cannot contribute by parity.

Let $i$ range from one to $d$, so $i-1$ full digits are read on the left and $d-i$ on the right. The completed digits specify a single $z$ in a single bundle. For a helper to match both prefixes its remaining digit must be at least $v$ by the left arm and at most $v$ by the right, thus exactly $v$. Its extension pair is $(1,1)$. The old length-six edited marker differs from the helper marker. With only one possible edited record for the completed digits it has no branching either. Consequently the initial contribution here is zero.

After editing, set $z_0=0$ and $z_d=h-1$. The edited record matches both prefixes exactly when $z_{i-1}\le v\le z_i$. Its extension pair is $([v=z_i],[v=z_{i-1}])$. The order of the factor becomes $-1$ precisely when

$$
z_{i-1}<v<z_i.
$$

Otherwise it is zero. Different choices satisfying strict inequality give distinct factors. The marker offset identifies the level and tested digit, and the prefixes recover the bundle and completed digits. Thus no cancellation occurs at this depth.

The drop for $d=1$ is $K'(h-2)$. For $d\ge2$ it is

$$
K'\frac{(d+4)(h-1)(h-2)}{6h}.
$$

Indeed each interior level has mean $\binom h3/h^2$ per edited record by counting ordered triples of distinct digits. Each end level has mean $\binom{h-1}2/h$. This gives a drop of at least $K'dh/16$ in all cases. For instance $h=4,d=3,f=2$ with minimum guards gives 32 edits and a drop of 56 at index 429.

## 5. Fitting every edit budget

For the unrestricted maximum use $E=2+\lfloor\log n\rfloor$ and $K=\min(k,\lfloor n/(4096E)\rfloor)$. For sufficiently large $n$, $K\ge1$. Choose the largest power of two $h\ge4$ with

$$
128Kdh^2\le n,\qquad d=1+\lfloor\log_h K\rfloor .
$$

Four works since $d\le E$. Use $f=\lfloor K/h^{d-1}\rfloor$, giving $K/2<K'\le K$. With both guards $16dh$ the larger length is at most $8+(h+1)K'(48dh+14)+K'\le128Kdh^2$. Raise both guards uniformly and distribute any remainder as one extra zero per arm before its serial field to reach exactly $n$.

Doubling $h$ fails and cannot increase $d$, so $n=\Theta(Kdh^2)$. Also $h^{d-1}\le K<h^d$ gives $L=\Theta(d\log h)$. Thus $\log(2+n/(KL))=\Theta(\log h)$ and $F(n,K)=\Theta(Kdh)$. If $K<k$, then $n/(KL)$ is bounded and the gain is already $\Omega(n)$. This proves the unrestricted lower bounds. The single-text substitutions also force $\Omega(F)$ changes to decorated slots by the signed event formula.

## 6. Prescribing the depth

For $256E\le m\le n/64$ take $R=n/m$ and $K=\min(k,\lfloor R/64\rfloor)$. Choose the largest power of two $h\ge4$ with

$$
16hK\le R,\qquad 64hd\le m,\qquad d=1+\lfloor\log_h K\rfloor.
$$

Again four works. Use the same $f$ as in Section 5. Choose the two guards as the floor and ceiling of half of $m-6-4h(d-1)-2(h-1)$. Both are at least $16dh$. Use minimum arm lengths. The larger text length is at most $8+(h+1)K'(m+16dh+14)+K'\le n$. Pad with initial zeros to exactly $n$.

If doubling $h$ fails the length condition, $hd>m/128$ so the drop is $\Omega(Km)$. When $K<k$ this suffices since $K\ge R/128$ and $m\ge\log(2R)$. If doubling fails the record count condition instead, then $Kh>R/32$. Now $R<32h^{d+1}$ and $h\le R/(16K)=O(1+R/k)$, hence $d=\Omega(\log(2R)/\log(2+R/k))$. The drop is $\Omega(Rd)$. Either case proves the lower bound at the requested coordinate.

## 7. Verification and provenance

From the repository root run

```sh
python3 -B DynamicBWT/batch_check.py --extended
python3 -B DynamicBWT/bands_check.py
lake env lean -t0 -DwarningAsError=true DynamicBWT/Batch.lean
```

The script tests compare complete decorated outputs to separately sorted rotations. The construction tests count factors directly with substring sets, including multiple documents and both parities of prescribed depth. Large parameter checks use formulas and numerical sanity bounds only. The band test recomputes projected groups independently of the alignment algorithm. Lean checks the digit collision and extension arithmetic, sums the exact interior contribution over all triples, and checks two alignment inequalities. See also the [earlier Lean proof of the uncapped charge](../BBWT/notes/BWDistance.lean). The reductions from words, the capped argument and asymptotic analyses are hand proofs.

[Akagi, Funakoshi and Inenaga](https://arxiv.org/pdf/2107.08615#page=10) study sensitivity of the scalar $\delta$. [Fischer, Kurpicz and Nalbach](https://arxiv.org/pdf/2610.39482#page=3) use slope changes to compute it statically. [Kempa and Kociumaka](https://www3.cs.stonybrook.edu/~kempa/files/FOCS2020.pdf#page=4) count irreducible LCP values by scale. Their [dynamic suffix array](https://arxiv.org/pdf/2201.01285#page=74) provides the required oracle. [Inenaga's single-edit BWT bound](https://hexagonmath.org/pdf/2612.04353v1#page=18) takes the initial run count into account. [Relative suffix trees](https://doi.org/10.1093/comjnl/bxx108) compress indexes including LCP data against a reference.

The proposed additions to our [earlier BW-distance analysis](../BBWT/notes/bw-distance.md) are the sharp sensitivity of the second differences, the prescribed-depth estimates and finding a short script with the two depth fields. The main construction uses opposite digit orders as in the [static breakpoint example](corners.md) but deliberately aligns the contributions at one depth. Neither the prior-work search nor finite tests certify novelty or correctness. See the [dated account](../research/log/2026-12-30.md#2332-utc05--many-edits-at-one-substring-length).
