# Where an edit happens matters

30 December 2026 · [Witnesses](edit_window.py) · [Tests](edit_window_check.py) · [Lean lemmas](EditWindow.lean) · [Research log](../../research/log/2026-12-30.md#2117-utc05--location-of-edits)

Research draft. Statements below are proposed hand proofs. Only the local lemmas listed at the end have been checked in Lean.

## 1. An asymmetry between the two ends

Over a binary alphabet, the worst absolute change in the number of linear BBWT runs is

* $\Theta(\sqrt n)$ when **appending** one character,
* $\Theta(n/\sqrt{\log n})$ when **prepending** one character.

The same orders hold for the insertion/deletion distance of the two output words as well. A substitution at the corresponding end has the same order. The larger input length is $n$. A [follow-up](oscillation.md) shows that square-root changes can recur every three appends along a single text. More generally, over an ordered alphabet of size at most $\sigma\ge2$ the prepend bound is $\Theta(J(n,\sigma))$ where

$$
J(m,\sigma)=m/\sqrt{1+\log_\sigma m}\quad(m\ge1),\qquad J(0,\sigma)=0.
$$

A useful stronger upper bound holds for every word $P$. The BBWT of $P$ and the BBWT of **any** extension $PU$ share a subsequence of length $|P|-O(\sqrt{|P|})$, independent of the extension length. The corrected argument in Section 4 uses a single cycle for the clipped suffix. No bound on the number of factors of $U$ is needed. A [follow-up](universal.md) gives one fixed choice of surviving starts for all continuations and a matching lower bound for each positive continuation length.

## 2. A window of edits

Let the inputs be $PXS$ and $PYS$, with $|P|=p$, $|S|=s$, $\max(|X|,|Y|)=t\ge1$ and $n=p+t+s$. Assume at most $k$ insertions, deletions and substitutions turn $X$ into $Y$, where $1\le k\le t$. The outer parts are fixed between the inputs. They need not be maximal common parts. We maximize over all such inputs for the given lengths and budget.

For each transform, the table gives the order of **both** the maximum absolute difference in linear run counts and the maximum output insertion/deletion distance. Use a common fresh least sentinel for the sentinel convention. Put $L=\log_2(2n)$ and

$$
F(n,k)=\min\left\{n,\sqrt{\frac{nkL}{\log_2(2+n/(kL))}}\right\},\qquad
W=\min\{t,F(n,k)\}.
$$

| Transform | Worst-case order |
| --- | --- |
| Circular BWT | $\Theta(\sqrt n+W)$ |
| Sentinel BWT | $\Theta(\min\{p+t,\sqrt n\}+W)$ |
| BBWT | $\Theta(J(n-p,\sigma)+\sqrt n+W)$ |

The constants are uniform for all sufficiently large $n$. All orders are attained by substitutions alone, using only two letters except for the alphabet dependence of $J$. In particular, if just position $i$ (one-based) may be substituted, the sentinel answer is $\Theta(\min(i,\sqrt n))$ and the BBWT answer is $\Theta(\sqrt n+J(n-i+1,\sigma))$.

We upper-bound output distance and lower-bound run changes. For words $u,v$, the distance is $|u|+|v|-2\operatorname{LCS}(u,v)$. A single output insertion or deletion changes the number of runs by at most two.

## 3. Comparing two lists of rows

We spell out the form of the [weighted matching argument](bw-distance.md#2-a-weighted-count-of-matched-edges) used here. On the first side take positions on a collection of cycles of total length at most $N$. A row is ordered by the infinite cyclic reading from its start, and emits its predecessor on that cycle. We may omit rows. Pair some starts injectively with starts on the second side. Equal periodic keys always emit equal letters.

Suppose that, apart from $b$ discarded positions on each side, paired labels agree. Some pairs may have identical infinite keys. For the others suppose there are at most $c$ stretches of positions, each contiguous on one first-side cycle, with $1\le c\le N$. At a position with $r$ symbols remaining in its stretch, the keys agree through at least $r$ symbols. Discarded positions may be holes in a stretch. Then the distance is $O(b+F(N,c))$.

To check the generalization, take $1\le D\le U$. Discard the last $D-1$ starts of each stretch. A pair with fewer than $U$ symbols remaining is near, except that pairs declared exact in advance are counted as far. In every length-$U$ group of far rows keep only a modal predecessor. This costs $O(N\log(2N)/U)$ by restricting the predictor on the whole collection. Take a maximal matching of pairs of vertices with equal $D$-prefix, unequal labels and at least one near vertex. Delete both endpoints on both sides. The remaining order of every two distinct labels agrees by maximality and the far filtering, so the remaining words coincide.

For a matching of size $m$, charge the first (near) endpoints inside the pool of the last $U$ positions of the stretches. At depth $j<D$ shift each endpoint by $j$ on its own cycle. All shifted positions are still distinct and the near ones stay in the pool. The mass of a position counts occurrences of the preceding $j$ symbols in all first-side cycles. On a matched edge the equal masses $M$ refine to disjoint left extensions of masses $u,v$ because the predecessors differ. Hence $(a+1)u^av\le M^{a+1}$ for integer $a\ge1$. Multiplying all masses with $a$ extra copies for the pool and telescoping as in the earlier proof gives

$$
(a+1)^{mD}\le N^{N+acU}.
$$

This proves the claim with the [same parameter choice](bw-distance.md#2-a-weighted-count-of-matched-edges), replacing the earlier stretch budget by $c$. In particular a constant number of stretches costs $O(\sqrt N)$. Exact pairs use no pool space. For $c$ a constant multiple of $k$, the cost is $O(F(N,k))$ by the formula, using the trivial bound when $k$ is a constant fraction of $N$.

For either ordinary BWT use the usual alignment, discarding the first start of each matching stretch to ensure predecessor agreement. There are $O(k)$ stretches and discards. Alternatively discard the whole window and use only $P,S$, giving $O(t+\sqrt n)$. The minimum is $O(W+\sqrt n)$. For the sentinel BWT we can also delete everything outside the common suffix, plus its first start and the sentinel row. The remaining suffixes are sorted identically. This gives $O(p+t)$ and proves the sentinel row of the table.

## 4. Separating a prefix from a suffix in BBWT

BBWT sorts the periodic rotations of the nonincreasing Lyndon factors. For a split $PT$, define a list $H(P,T)$ by merging the periodic rows of the Lyndon factors of $P$ and the rows of the cycle $T\$$, omitting the start at the sentinel. Each row emits its own cycle predecessor. This is a joint sort of the two kinds of rows.

**Claim.** The distance from $\operatorname{BBWT}(PT)$ to $H(P,T)$ is $O(J(|T|,\sigma)+\sqrt{|PT|})$.

For nonempty $P$ let $M$ be the Lyndon factor of $PT$ containing the last character of $P$. Write

$$
PT=A\,M\,R,\qquad M=ZV,\qquad P=AZ,\qquad T=VR
$$

with $Z$ nonempty, allowing empty $V$. For empty $P$ take just $R=T$ and omit the clipping step.

**First replace only the factors of $R$ by the cycle $R\$$**, excluding its sentinel start. The cost is $O(J(|R|,\sigma))$, just as in the [same-word sweep](bijective-sensitivity.md#1-sweeping-the-lyndon-factors). The point needing care is that there may be many external rows in $A,M$. During that sweep a moving row changes from $DG^\infty$ to $DF^\infty$, for a suffix $D$ of the remaining prefix of $R$ and two consecutive distinct roots $G<F$, possibly with $G$ the sentinel. A crossed external row must begin with $D$. Shifting along its own cycle by $|D|$ leaves a rotation of a factor in $A,M$, at least $F^\infty$ because all those factors are at least $F$. Thus the row cannot be passed. At equality place external rows after the moving row. This is compatible with the final equal-key labels and handles copies of $M$ straddling the cut. The sweep's modal predictor and endpoint charges can therefore use $R$ alone. The function $J$ increases with length, so this cost is $O(J(|T|,\sigma))$.

**Now compare to $H(P,T)$**. All factors of $A$ stay intact when $P$ is factored. Indeed the first factor of $Z$ is a prefix of $M$, no greater than $M$. By the [clipped Lyndon prefix lemma](rotation-index.md#why-there-are-few-distinct-factors), when $Z=v^a Z'$ starts with a maximal block of identical Lyndon factors, $Z'$ is a proper prefix of $v$. Recursing leaves at most $\lfloor\log_2 |Z|\rfloor+1$ blocks. More importantly, **every** cyclic row in that block reads all the way to the end of $Z$ correctly. For $v=ab$ a start with $b$ left in the current copy reads $b\,v^j Z'$ for the remaining $j$ copies, a prefix of $(ba)^\infty$. Only the first position of a block can change predecessor.

The rows in $A$ are exact. Use $Z,V,R$ as three stretches. Starts in $Z$ match through its end by clipping. Starts in $V$ match through the end of $M$, and starts in $R$ match through its end. The two periodic readings from $R$ can differ **after** the sentinel. Agreement up to the end of $R$ suffices. Discard the changed block starts and the first starts of $V,R$ when present. Section 3 now gives $O(\sqrt{|PT|})$, proving the claim.

**Correction, 31 December.** In the [original proof](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes/edit-window.md#L79) the prefix-only comparison treated all of $Z$ as one stretch on the old cycles of $P$. It can span several cycles and a shift can exit the pool of Section 3. See the [counterexamples](../../Audit2026/edits.md). For the prefix claim take the cycles of $A$ and **one auxiliary cycle $Z$** as the first side in two comparisons. On the other side use first the cyclic rows of $P$, then the rows of $PT$ restricted to $P$. In each comparison the $A$ rows are exact. The $Z$ rows agree through its end by clipping in the first comparison and by $Z$ being a prefix of $M$ in the second. Omit the clipped block starts, including the first start of $Z$, so all remaining labels agree. The mass universe has size $|P|$ and all near shifts now stay in the pool. Twice the one-stretch bound gives $O(\sqrt{|P|})$ distance between the two equal-length projections, which proves Section 1. For empty $P$ this is immediate.

Apply the claim to the two inputs with $T=XS,YS$. Comparing the two $H$ lists costs $O(W+\sqrt n)$ by Section 3, since the identical $P$ rows are exact and we can either align the two tails or discard the window. This proves the BBWT upper bound.

## 5. A binary append and a specified sentinel position

Here is a direct square-root construction. Fix $h\ge2$ and let $G=0001$. Write $E(j)$ for the unsigned binary representation of $j$ using the bit length of $h$, encoding each bit $\beta$ as $\beta1$. Make two helpers for each $1\le j\le h$,

$$
0\,1^j G\,01\,E(h-j),\qquad 0\,1^j G\,11\,E(j).
$$

Write $Q$ for all these helpers in any fixed order. The word

$$
x=000001\,1^r\,Q\,0\,1^{h+1}G
$$

and $x1$ are Lyndon, since their unique initial five zeros beat every proper suffix. Compare $x$ with $x1$ for an append. For a circular substitution compare $x0$ with $x1$. For sentinel BWT a substitution also works with a different layout below.

For $1\le d<h$ the rows starting with $1^dG$ are the helpers of sizes $j\ge d$ and one row from the final long run. Only the helpers of size exactly $d$ emit zero. The first helper family orders sizes decreasingly and the second increasingly. The row from the long run emits one. After $G$ its old continuation sorts before both families, while its new continuation sorts between them. For the circular version the continuation originally starts with at least five zeros and now with 10. For the sentinel version it may instead reach the sentinel. With $u=h-d\ge1$ the groups change from

$$
1^{u+1}\,00\,1^u\quad\text{to}\quad 1^u\,010\,1^u .
$$

This gains exactly two transitions and keeps both boundary letters.

Here are details controlling other rows. Drop starts at the changed or added bit and its successor if present, the four starts in the special final $G$, and the first two starts of the special $1^{h+1}$ run. Also omit a sentinel row if present. At most ten starts per side are lost. None belongs to the displayed groups. Every other comparison outside those groups is stable. To reach the changed continuation from elsewhere, one must already have read the unique pattern $1^{h+1}G$ (or, for a linear suffix on the right, stop at the sentinel). No distinct row matches through that pattern at the same offset. Membership in the indicated intervals is decided before any changing bit. In particular no other bounded run of three zeros preceded by 1 and followed by 1 is introduced by the header. Restoring rows leaves a gain of at least $2(h-1)-20$.

The length without padding is $\Theta(h^2)$, so take $h$ a small constant times $\sqrt n$ rounded down and pad to the target length. For BBWT the append lower bound follows directly. To place a substitution just after a prefix of length $p\ge n/2$, build $x$ to length $p$ and compare $x0^{n-p}$ with $x1\,0^{n-p-1}$. Each padding zero is a singleton Lyndon factor and adds its label at the front. This changes the gain by at most a constant. For circular BWT rotate the pair $x0,x1$ of length $n$ to any required position.

For **sentinel BWT**, put the changed bit at position $i=p+t$. Set $h$ to a sufficiently small constant times $\min(i,\sqrt n)$ rounded down. Use the same helpers and the special run but no header. Put $0\,1^{h+1}G$ immediately before the bit. If the helpers fit before that run, use initial padding ones, the helpers, the special run, the bit and then padding zeros. Otherwise use initial padding ones, the special run, the bit, four zeros, the helpers and padding zeros. There is room in this case since the helpers cost at most $n/4$ and the special run fits in $i-1$ positions once $i$ is sufficiently large. The bit 0 is followed by 0 or the sentinel, and the bit 1 likewise. Thus the two sorted helper families surround the moving row after the change. The four zeros prevent an extra bounded triple. The preceding counting argument applies verbatim using suffix order. For bounded $i$ a constant lower bound suffices, witnessed by $0^n$ versus the word with a single 1 at $i$.

## 6. Prepending and the cost of the right-hand part

Modify the [shared-tail construction](bijective-sensitivity.md#4-a-family-with-many-simultaneous-changes) with depth $h$. Remove its nine-character header. Immediately after the six zeros and 1 starting the tail insert $2b$ more ones, where $b$ is the bit length of $h$. Call the result $z$.

The old descending factors are unchanged except for the missing header and the modified tail. Prepending 0 makes $0z$ Lyndon. The first marker now starts with six zeros. Against the tail's six zeros it wins because the following index code contains a zero (the index is at most $h-1$), while the tail has ones throughout that field. All other suffixes have fewer initial zeros. The additional ones create no new marker or bounded run of three or four zeros. Omit the new start, the first old start whose predecessor changes, and the same record and tail starts as in [the earlier group count](bijective-sensitivity.md#5-counting-the-gain-without-assuming-that-other-groups-behave-well). The first old start begins in zero and is outside all moving groups. Thus the filtered gain is again $2mh$ for $m$ keys at a loss of only $O(m)$ restored rows. The [same size estimates](bijective-sensitivity.md#6-every-length-and-alphabet-bound) absorb the $O(\log h)$ extra symbols before padding.

This proves the prepend result. For substitution use $1z$ versus $0z$. The leading 1 of $1z$ is a singleton Lyndon factor since $z$ starts with zero. Its row changes the count by at most two. To get the $J(n-p,\sigma)$ lower term build this pair to length $n-p$ and prepend $p$ copies of the alphabet maximum to each. These singleton factors add a common constant-letter suffix to the outputs, up to harmless equal-key ties. The edit lies at $p+1$. When $p<n/2$ this lower bound already dominates $\sqrt n$. For $p\ge n/2$ use Section 5 for the square-root term, which also handles bounded $n-p$.

## 7. Concentrating a budget of edits in the window

It remains to attain $W$. We detail the packing since a bound for unrestricted edits need not remain sharp in a short prescribed window. The [binary multi-edit construction](bw-distance.md#3-binary-records) for length $N$ and budget $j$ uses equal-length records in arbitrary physical order under a unique header. Only flags in designated records change. Its run gain is $\Omega(F(N,j))$ on both ordinary transforms and BBWT. The **total length of the edited records** is $O(F(N,j))$. Indeed in the [parameter choice](bw-distance.md#6-fitting-every-budget-and-length) there are $K'$ edited records of length $2hd+7+2W_{\rm tag}=O(hd)$, and $K'hd=\Theta(F(N,j))$, including the capped regime. The header and dummy tag cost $O(\log N)$ more. Padding ones can be placed after the header before the dummy tag as well as after all records. This preserves marker locations relative to payloads and still gives a full unique tag before every payload. The leading five zeros are unchanged.

Use $N=\lfloor n/8\rfloor$ and $j_{\max}=\min(k,N)$. Then $F(N,j_{\max})=\Theta(F(n,k))$ by the formula. Choose a fixed constant $C$ large enough that the edited records plus header and dummy tag use at most $C F(N,j)$ symbols. If $t<C F(N,1)$, the previous lower bounds suffice. In particular $t=O(\sqrt n)$, and for sentinel BWT the available lower bound is $\Omega(\min(p+t,\sqrt n))$.

Otherwise take the largest $1\le j\le j_{\max}$ with $C F(N,j)\le t$. Doubling the budget at most doubles $F$, since $\log_2(2+u/2)\ge\frac12\log_2(2+u)$. Hence $F(N,j)=\Omega(W)$ even if $j<j_{\max}$. Discard padding for now.

* If $p\ge n/4$, put all helpers first. Insert enough ones after the header to make the edited block begin at offset $p$ (zero-based), and pad the end. The entire edited block fits in the window.
* Otherwise put all edited records first, inserting $p$ ones after the header. The edited block ends by offset $p+t$ (exclusive), and the whole unpadded construction plus those ones uses at most $N+p<n$. Pad the end.

Thus the same localized pair works for all three transforms. Taking the maximum of the lower bounds for the separate terms gives their sum up to constants. This proves the table.

## 8. Prior work and checks

**Priority correction, 31 December.** [Jeon and Köppl, Lemma 37 and §7.1, Theorem 10](https://www.mdpi.com/2227-7390/13/7/1070) already imply the binary absolute append and final substitution lower bounds. Removing the last $b$ changes $6k-12$ runs to $8k-17$. Reverse this pair for an append. Appending $a$ instead duplicates the last singleton $a$ of the truncated word as a Lyndon factor, leaving the run count unchanged. Compare the two completions for a substitution. Prefixing both inputs by any number of $b$'s adds maximal singleton factors, hence a trailing block of $b$'s to each output and at most one run to each count. Taking the largest fitting $k$ gives the square-root order for all sufficiently large lengths. Section 5 gives a different binary family with an increase on append.

[Jeon and Köppl, §7.2.1](https://www.mdpi.com/2227-7390/13/7/1070) already have an append example over three letters. Lemma 37 and Theorem 12 give $6k-12$ and $8k-12$ runs on a quadratic-length family, hence a square-root change. The sentence after Theorem 12 says logarithmic, which is inconsistent with those formulas. Section 7.2.1 itself opens with the square-root claim. We credit that earlier construction.

There is also a finite qualification. Definition 1 starts at $k>5$. At $k=6$, forming $C_6$ by the explicit expansion of Lemma 36 gives length 66. Both $C_6$ and $C_6c$ are strictly smallest among their rotations. Sorting and counting gives **24 and 34 runs**, whereas the two formulas evaluated at six give 24 and 36. Thus the latter formula needs an exception if applied throughout Definition 1's range. The [Lean calculation](EditWindow.lean) checks rotation minimality and the two counts on the literal input by kernel reduction. Deriving that input from the paper is a separate transcription step. The [test](edit_window_check.py) constructs it from the formula via `literature(6)`. The two formulas agree with the counts for $7\le k\le32$ in that test. This boundary case does not affect the asymptotic comparison.

[Inenaga, Hexagon v2, §1 and Theorem 14](https://hexagonmath.org/pdf/2612.04353v2#page=16) discusses rotating a circular edit to the end, edits near the endmarker and a one-edit upper bound for ordinary BWT. [Online BBWT indexing](https://koeppl.github.io/bin/paper/cpm19indexing.pdf#page=3) processes Lyndon factors in order. Our candidate contribution is the dependence on the allowed window, the BBWT prefix upper bound and the localization arguments. See the [priority review](../../research/log/2026-12-30.md#2117-utc05--location-of-edits). Search does not certify novelty.

Run `python3 -B BBWT/notes/edit_window_check.py` and `lake env lean -DwarningAsError=true BBWT/notes/EditWindow.lean`. Python checks the intermediate sorts, clipped contexts, binary groups, localized witnesses and earlier append counts. Lean checks the periodic reading of a clipped copy, the block-count estimate under geometric shrinkage, and the two-transition calculation. The theorem as a whole is a hand proof.
