# How many times can substring complexity change slope?

30 December 2026 · [Construction and joins](corners.py) · [Cut index](cut_queries.py) · [Arithmetic in Lean](Corners.lean) · [Research log](../research/log/2026-12-30.md#2317-utc05--substring-profile-breakpoints-and-edit-sensitivity)

**Research draft.** For a finite word $T$ let $d_j$ count its distinct length-$j$ factors. Set $d_0=0$ and use zero beyond the end. Write

$$
\kappa_j=d_{j-1}-2d_j+d_{j+1}\qquad(j\ge1).
$$

Call an index with $\kappa_j\ne0$ a breakpoint. Changing the endpoint convention affects at most a constant number of indices. The following are proposed bounds with hand proofs.

| Quantity maximized | Order of growth |
| --- | --- |
| Number of breakpoints in one length-$n$ word | $\Theta(\sqrt{n\log(2n)})$ |
| Number of distinct irreducible LCP values | $\Theta(\sqrt{n\log(2n)})$ |
| Number of indices with changed $\kappa_j$ under one edit | $\Theta(\sqrt n)$ |
| Sum of absolute changes in $\kappa_j$ under one edit | $\Theta(\sqrt n)$ |

The upper bounds hold over arbitrary alphabets and binary words suffice for all lower bounds. Each of substitution, insertion, deletion and moving a contiguous block has the stated worst case. For edits $n$ denotes the longer length. These results concern the shape of the whole profile. They give no time lower bound for maintaining its normalized maximum $\delta$.

## 1. Static upper bound

Append a unique least sentinel. In suffix order take adjacent suffixes with different preceding letters, using the sentinel before the first text position. Their LCPs are the irreducible depths $B$. Let $G$ contain the LCPs of pairs consecutive among occurrences of the same preceding letter but nonadjacent in suffix order. Count multiplicity. By the [LF identity](README.md#2-two-kinds-of-pairs-suffice-for-the-complete-substring-profile), for $2\le j\le n$,

$$
\kappa_j=\#G(j-1)-\#B(j-1)
$$

where $\#B(v)$ counts copies of $v$. In particular, a negative coefficient forces an irreducible depth.

There are $O(n\log(2n)/(D+1))$ boundary records at depths at least $D$ by [irreducible LCP summation](https://cpm.cs.helsinki.fi/cpm09/04_karkk.pdf#page=15) or the [context count](README.md#3-finding-a-short-edit-script-for-the-output). Each gap injects into a boundary of at least its depth, namely the adjacent pair ending at its right endpoint. All intervening suffixes share the prefix. Count the first $D$ depths once each and take $D=\lceil\sqrt{n\log(2n)}\rceil$. This proves both upper bounds, including the two possible extra endpoint coefficients.

## 2. A binary family with many negative coefficients

The idea is to encode each index in opposite orders on the two sides of a marker. When just one bit remains hidden, the next symbols on the two sides agree. We spread these events over different lengths and bound cancellation by the events where two or more bits remain hidden.

Choose $b\ge3$, $r=2^b$, $H\ge4br$ and $L=H+3br$. Here $r$ counts records. Use the marker $M=01110$ and separator $D=01111110$. Form

$$
D\prod_{i=0}^{r-1} \operatorname{rev}(A_i)\,M\,B_i\,D.
$$

Each arm has length $L$ or $L+1$, initially filled with zeros. Read outwards from $M$ with zero-based positions. For $A_i$ traverse the $b$ bits of $i$ most significant first. For $B_i$ traverse them least significant first. At step $k$ put the current bit in the indicated position, where $u$ is the integer represented by the preceding $k$ bits in traversal order, first bit most significant.

$$
\alpha_k(u)=H+3kr+u\quad(A_i),\qquad
\beta_k(u)=H+kr+2^{b-1-k}u\quad(B_i).
$$

In both arms use the last $2b$ letters for a tag, the ordinary $b$ bits of $i$ most significant first with a zero after each bit. The bit positions increase with gaps of at least two and finish before $L-2b-1$, by the displayed formulas. The first different traversal bit gives the first differing arm letter. The tag is only used to recognize a record next to a separator.

**Counting extensions.** For $2H+5\le m<n$ sum over distinct length-$m$ factors $w$ the quantity

$$
\#\{(a,d):awd\text{ occurs}\}
-\#\{a:aw\text{ occurs}\}
-\#\{d:wd\text{ occurs}\}+1.
$$

The result is $\kappa_{m+1}$ by counting words of lengths $m+2,m+1,m$. This is the usual [bilateral order calculation](https://arxiv.org/pdf/1103.4051#page=4). A once-occurring factor contributes zero even at an endpoint since $m<n$.

The runs of three and six ones locate complete markers and separators unambiguously. Every such long factor contains one of them since $m>(L+1)+|M|+|D|$. A complete separator fixes the occurrence. Indeed on at least one side it has room for a full tag, which identifies the record on that side. This also covers the prefix and suffix. Without a complete separator there is exactly one complete marker. If the factor extends at least $L$ letters on either side of that marker, all branching bits on that side identify the record even with unequal arm lengths.

Consequently any repeated factor has extensions on both sides at every occurrence and consists of $x$ left letters, $M$, and $y$ right letters. Unless it branches on both sides its contribution vanishes. For branching on both sides the prefix tries require

$$
x=\alpha_k(u),\qquad y=\beta_l(v),\qquad k+l\le b-1.
$$

Indeed the two prefixes fix the first $k$ and last $l$ index bits. If these cover all bits the record is unique. Conversely for each allowed pair of levels every choice of $u,v$ occurs and fixes exactly those bits. The two next bits are independent if $k+l\le b-2$, giving four extension pairs and contribution $+1$. If $k+l=b-1$ the same bit is read on both sides, giving two pairs and contribution $-1$.

**Cancellation.** Each level pair contributes at lengths

$$
m=2H+5+(3k+l)r+u+2^{b-1-l}v.
$$

The offset after the multiple of $r$ lies in $[0,r/2)$ since $k\le b-1-l$. On a negative level pair it takes each integer there exactly once by mixed-radix encoding. Different negative pairs have different band indices $3k+l=b-1+2k$. A positive pair in the same band must have indices $k+t,l-3t$ with $t\ge1$. It can spoil at most $2^{b-1-2t}$ lengths. Summing over $t$ gives at most $r/6$ spoiled lengths per band. Thus at least $br/3$ different coefficients equal $-1$.

**All lengths.** The minimum size for this construction is $n_b=8+r(14br+13)$. Given $n\ge n_3$, choose the largest $b$ with $n_b\le n$. Increase $H$ from $4br$ by the quotient of $(n-n_b)/(2r)$ rounded down and give one extra letter to as many arms as the remainder. Then $n=\Theta(br^2)$ and $br=\Theta(\sqrt{n\log(2n)})$. Section 1 transfers the negative coefficients to distinct irreducible depths.

## 3. What changes at a join?

For a collection of words count the **union** of their factors at each length. Join nonempty $A,B$ to $W=AB$, leaving other words in the collection unchanged. Put $c=|A|$, $m=|W|$ and let $N$ be total length. Intervals of text positions are zero-based and half-open.

Every new factor crosses $c$. Represent it by $W[c-x:c+y]$ at its **leftmost** occurrence in $W$, for $1\le x\le c$ and $1\le y\le m-c$. Discard a point if there is an earlier occurrence in $W$, a later occurrence wholly in $B$, or any occurrence in another word. These rules also discard every old factor occurring in $A$. A later occurrence crossing $c$ is harmless. Hence the remaining points are in bijection with new factors.

For a target word $V$ and internal cut $t$ let $L_t,R_t$ be the longest matching lengths to the left and right of $c,t$ in $W,V$, clipped at the word ends. In $W$ omit $t=c$. Define $X_t=L_t$ except when $V$ is the joined word and $t>c$, in which case $X_t=\min(L_t,t-c)$ to keep the later start inside $B$. Each cut rules out precisely the rectangle $[1,X_t]\times[1,R_t]$. A separate copy of $W$ in the collection is treated as another word.

Retain only coordinatewise maximal positive corners $(x_i,y_i)$, in order of increasing $x_i$ and decreasing $y_i$. With $s$ corners, $x_0=0$ and $(x_{s+1},y_{s+1})=(c,0)$, the remaining points form disjoint strips

$$
(x_{i-1},x_i]\times(y_i,m-c],\qquad 1\le i\le s+1.
$$

Each point adds one at length $x+y$. Multiply the generating polynomial of these counts by $(1-z)^2$. A strip $(a,b]\times(d,e]$ contributes

$$
(z^{a+1}-z^{b+1})(z^{d+1}-z^{e+1}).
$$

The coefficient of $z^{j+1}$ is the change in $\kappa_j$. Thus the sum of absolute changes is at most $4(s+1)$, regardless of the total area.

## 4. Bounding the number of corners

**Claim.** For any integer $h\ge1$ there are $O(h+N/h)$ maximal corners.

Clip the discarded set to $x,y<h$. Its frontier has at most $h-1$ positive corners. Every rectangle with a side at least $h$ has a target cut matching at least one of the source anchors $W[c-h:c]$, $W[c:c+h]$. Skip unavailable anchors. For each anchor, ignore target words shorter than $h$ and split the remaining target cuts into consecutive windows of at most $h$ cuts, treating the two sides of $c$ in $W$ separately. There are $O(1+N/h)$ windows. We show that a constant number of rectangles per window suffice, allowing rectangles already discarded by another cut.

Within a window the anchor hits form an arithmetic progression. Indeed the gaps between consecutive hits are periods of the anchor. Two successive gaps have sum less than $h$, so Fine–Wilf gives their gcd as a period. The overlapping copies then agree with a single repetition of that period throughout their union. An unequal pair of gaps would leave an intermediate hit. This proves the assertion, including the case of two hits. See also [internal pattern matching](https://arxiv.org/abs/1311.6235).

Handle zero or one hit directly. Otherwise let $p<h$ be the step. Extend the source anchor to its maximal $p$-periodic interval $[c-P,c+Q)$ and the target occurrences to their common maximal interval $[u,v)$. The latter exists because the consecutive copies are shifts by exactly $p$ and together form a $p$-periodic word. At a hit $t$ the phases agree. We have

$$
L_t=\min(P,t-u),\qquad R_t=\min(Q,v-t)
$$

except possibly for the left equality at $t=u+P$ and the right equality at $t=v-Q$. These minima are always lower bounds. For unequal distances the shorter periodic interval ends first, at a text end or at a letter disagreeing with the continuation forced by the period. The longer interval still agrees with that continuation. This argument works even when one distance is zero since both intervals contain a full anchor of length greater than $p$.

Test both exceptional hits exactly if present. For ordinary hits the width is $\min(P,t-a)$, with $a=\max(u,c)$ for later hits in $W$ and $a=u$ otherwise. The height $\min(Q,v-t)$ is nonincreasing.

* If $Q=0$ ordinary rectangles are empty. If $P>p$ and $Q>0$, the **source itself** has an earlier occurrence centered at $c-p$ matching at least $P-p$ on the left and $Q$ on the right, by periodicity. Add this valid rectangle. It covers every ordinary rectangle of width at most $P-p$.
* For a positive unsaturated width still to consider we must have $P-p<t-a<P$. There is at most one progression hit there. Test the first hit with $t\ge a+P-p+1$ if present.
* For widths saturated at $P$, test the first hit with $t\ge a+P$. Even if exceptional, its two dimensions are at least the predicted minima, so it dominates all subsequent ordinary saturated rectangles.

This proves the claim. In particular $h=\lfloor\sqrt N\rfloor$ suffices. The earlier source occurrence is important. Merely knowing the anchor hits form a progression would still allow an increasing width and a decreasing height at many consecutive hits.

## 5. Sharp edit sensitivity

Splits reverse joins. Adding or removing a singleton word changes only $d_1$, by at most one. A constant number of splits, singleton changes and joins implements each letter edit, or a cut and paste by splitting at the source endpoints and destination and rejoining in the required order. Skip empty pieces. Total intermediate length is at most $n+1$. The triangle inequality and Sections 3–4 give the $O(\sqrt n)$ bound in absolute sum, hence also for the number of changed integer coefficients.

For the converse use the [two words of Section 6 of the dynamic note](README.md#6-a-single-binary-substitution-can-change-many-slopes). Start with

$$
11\,0^{3q}\,1\,0^{3q}\,11\prod_{i=1}^{q-1}(0^i\,1\,0^{3(q-i)}\,11)
$$

and append at least $3q$ ones. Choose the largest $q\ge4$ fitting this requirement and pad to exactly $n$, so $q=\Theta(\sqrt n)$. Change the displayed central one to zero, delete it, or move it to the very end. Reverse the deletion for insertion. For $q+3\le j\le3q$ the change in each case except the reversed operation is

$$
2-j+\lfloor(3q-j+1)/2\rfloor .
$$

Indeed the interior words $0^a1\,0^{j-1-a}$ with $1\le a\le j-2$ survive precisely for $a\le\lfloor(3q-j+1)/2\rfloor$ by the isolated ones in the product. The two endpoint words survive next to the long zero blocks. New all-zero words were already present. The padding creates no isolated one, and extending the final run adds no short word. The reversed operation changes the sign. Thus every $q+4\le j<3q$ has absolute second difference change one.

The same example is sharp for a **single split** just before the central one. The lost factors in the stated range are exactly those with positive zero flanks that have no other occurrence. Each endpoint case and the all-zero word already occur within one side. Hence the same formula holds. The four-event bound per strip now forces $\Omega(\sqrt n)$ strips for this cut, even allowing any disjoint rectangles in these coordinates.

## 6. An index for a cut in a substring

Given $T[l:r]$ and $l<c<r$, report a disjoint representation of all distinct factors **every occurrence of which within that interval uses letters on both sides of the cut**. A point gives a leftmost witness. Summing strip areas counts the words. Sorting and accumulating the signed events of Section 3 gives their complete length distribution as a piecewise linear function.

On an ordered alphabet with constant-time comparisons use prefix doubling on $T$ and its reversal, and a merge sort tree of starts in suffix order. This takes $O(n\log^2(2n))$ preprocessing time and $O(n\log(2n))$ words for $n=|T|$. Longest common extensions either way cost $O(\log(2n))$ by the doubling tables. Two binary searches recover the rank interval for a source substring in $O(\log^2(2n))$. In the same bound count occurrences in a given start range and find both extreme starts by searching the sorted lists at the canonical tree nodes.

Set $m=r-l$ and $h=\lfloor\sqrt m\rfloor$. For each $1\le x\le\min(c-l,h-1)$ binary search the greatest discarded $y$ up to $\min(r-c,h-1)$, taking zero if none. The test is existence of $T[c-x:c+y]$ starting in $[l,c-x)$ or $[c,r-x-y+1)$, with inverted intervals empty. It is monotone by prefix truncation. For the long anchors, a count and two extremes per window give the progression, including its step. Extend a hit at anchor start $i$ by comparing $i$ with $i+p$ to the left and right, obtaining the interval from $i$ minus the left match to $i+p$ plus the right match. Clip comparisons to $[l,r)$. Only constantly many other matches per window are needed. Sort the resulting corners and scan for maximal ones.

The total query time is $O(\sqrt m\log^3(2n))$ with $O(\sqrt m)$ output strips. The [implementation](cut_queries.py) uses the [existing static suffix index](../BBWT/notes/cycle_rank.py) and never enumerates long progressions. For example, in `aaaa` cut after two letters the answers are `aaa` and `aaaa`, represented by $(2,1)$ and $(2,2)$. The former has two crossing occurrences.

## 7. Evidence and scope

From the repository root with Python 3 and the pinned Lean toolchain run

```sh
python3 -B DynamicBWT/corners_check.py --extended
python3 -B -m DynamicBWT.cut_queries_check
lake env lean -t0 -DwarningAsError=true DynamicBWT/Corners.lean
```

The [construction checks](corners_check.py) compute the profile independently by suffix doubling and Kasai's algorithm. They compare **all** predicted long coefficients, including zeros, and check negative ones against unequal preceding letters. Other tests compare all target cuts against progression pruning, compute union profiles by sets and check the sharpness examples. The [index checks](cut_queries_check.py) reconstruct the exact set of coordinates from the strips and compare with direct occurrence enumeration. [Lean](Corners.lean) checks eight arithmetic facts about the collision count, geometric series, shifts, width bounds and first differences. The word construction, periodicity, representation and complexity proofs are by hand.

**Prior work.** [Fischer, Kurpicz and Nalbach](https://arxiv.org/pdf/2610.39482#page=4) already aggregate static slope events using PLCP intervals. The static upper bound follows from earlier machinery. [Akagi, Funakoshi and Inenaga](https://doi.org/10.1016/j.ic.2022.104999) study sensitivity of repetitiveness measures including the scalar $\delta$. [Fujimaru, Mieno and Inenaga](https://arxiv.org/abs/2508.16092) give tight square-root bounds for minimal unique substrings covering a position. Our canonical occurrences can be nonunique and need not be minimal. [Umezaki et al., Theorem 18](https://arxiv.org/pdf/2506.22728#page=12) sweep noncrossing counts in a fixed word. Their intermediate union of a prefix and a suffix gives the complement of our count at a fixed cut. Their updates add or remove intervals of lengths, also relevant to computing whole profiles. Our query allows both outer endpoints to vary and reports a compact set of witnesses. It does not improve the fixed-word sweep.

The proposed contributions are the binary lower construction, the per-join frontier bound with its consequences for second differences, and the arbitrary-interval query. I found no matching statements in the [search recorded here](../research/log/2026-12-30.md#2317-utc05--substring-profile-breakpoints-and-edit-sensitivity). Priority remains uncertain.
