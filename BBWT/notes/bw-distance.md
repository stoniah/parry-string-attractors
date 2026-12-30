# How far can $k$ edits move the BWT?

30 December 2026 · [Witnesses](bw_witness.py) · [Checks](bw_distance_check.py) · [Arithmetic in Lean](BWDistance.lean) · [Log](../../research/log/2026-12-30.md#2047-utc05--bw-distance-after-several-edits)

Research draft. The main argument is a hand proof. The literature comparison below does not establish priority.

## Proposed theorem

Let $n$ be the larger **input** length and $1\le k\le n$. Allow at most $k$ single-letter insertions, deletions and substitutions in total. Use either circular BWT for both texts or a common fresh least endmarker for both. Take ordinary linear run counts, with no merging across the output boundary. BW-distance is the sum of output lengths minus twice their LCS length, equivalently the insertion/deletion distance of the two outputs.

Write $L=\log_2(2n)$ and

$$
F(n,k)=\min\left\{n,\sqrt{\frac{nkL}{\log_2(2+n/(kL))}}\right\}.
$$

For each convention, both of the following maxima have order $\Theta(F(n,k))$, uniformly for all sufficiently large $n$ and all such budgets.

* BW-distance.
* Absolute difference of BWT run counts.

The upper bounds are alphabet independent. **The same two binary Lyndon words of length exactly $n$ witness both lower bounds using substitutions alone.** Thus the order is also sharp for BBWT restricted to Lyndon pairs, since on one Lyndon factor BBWT is circular BWT. The construction gives lower bounds for unrestricted BBWT. The upper proof here does not cover changes of Lyndon factorization. A [follow-up](bijective-sensitivity.md) handles that case with an additional term.

For any fixed $\epsilon>0$, the answer is $\Theta_\epsilon(\sqrt{nk})$ for $k\le n^{1-\epsilon}$. For $k$ of order $n/\log n$ the answer is already linear. This rules out a uniform $O(\sqrt{nk})$ bound and sharpens the [earlier estimate](multiple-edits.md). A single insertion or deletion changes linear runs by at most two, so it suffices to upper-bound BW-distance and lower-bound the run increase.

## 1. Keeping a common subsequence

In the upper proof only, write $N$ for the larger transformed length and $\ell=\log_2(2N)$. Using $N$ in place of $n$ changes the target by at most a constant factor. The case of an empty input costs $O(k+1)$, so take nonempty texts. Include any endmarker as a matched letter. Each transform sorts cyclic starts and emits their predecessors. Equal full rotations have the same predecessor, so ties are harmless.

Use integers $1\le D\le U$. The alignment has at most $k+1$ matching stretches, with at most $k$ unmatched positions on either side. Discard these unmatched starts. From each stretch discard its first start and its last $D-1$ starts, clipping to its length. Each retained pair has the same predecessor and the same length-$D$ forward context on both sides. A start is *far* if at least $U$ matching letters remain in its stretch including itself, and *near* otherwise.

For each length-$U$ context of far starts, retain only the pairs with a modal predecessor among those starts. At most $N\ell/(U+1)$ pairs are lost. Indeed the best predictor for the whole first cycle can be restricted to this sample. For completeness, the minimum number of errors on the full cycle cannot increase with context length. Over lengths $0,\ldots,U$, shift each start right by the context length, modulo the cycle. At a fixed shifted endpoint the number of occurrences of its preceding context starts at the cycle length and never increases as we extend left. Each modal error at that endpoint at least halves the number, which stays positive. Sum over endpoints and use monotonicity. See also the [context lemma](optimal.md#2-few-rows-need-exact-ranks).

Make a graph on the remaining pairs of starts. Join two vertices when they have equal length-$D$ contexts, distinct predecessors and at least one near vertex. Choose a maximal matching of size $m$. Orient each edge with a near vertex first. Discard both endpoints of every chosen edge in both texts.

The remaining output subsequences are identical. In fact two surviving vertices with distinct labels have the same relative order in both transforms. A difference within $D$ letters settles their comparison identically. Otherwise maximality implies both must be far, and their contexts of length $U$ must differ by the modal filtering. This too gives the same order. To see sufficiency, turn one ordering into the other by adjacent swaps of inverted pairs. Each swap exchanges equal labels. We have proved

$$
\mathrm{BWD}\le 2\left(k+(k+1)D+\frac{N\ell}{U+1}+2m\right).
$$

## 2. A weighted count of matched edges

Use only the first text. Let $B$ contain the last $\min(U,s)$ positions of every matching stretch of length $s$. Thus $|B|\le(k+1)U$. At each endpoint $e$ of the cycle let $M_t(e)$ count occurrences of the $t$ letters immediately before $e$, including the occurrence there and allowing wraparound. Define for any integer $a\ge1$

$$
P_t=\prod_e M_t(e)\ \prod_{e\in B} M_t(e)^a.
$$

Fix $0\le t<D$. For an oriented matched edge with starts $i,j$, take $e=i+t$ and $f=j+t$. Then $e\in B$ and the endpoints of all these shifted edges are distinct at this depth. The equal forward contexts give $M_t(e)=M_t(f)=M$. Their left extensions have different letters. Hence $u=M_{t+1}(e)$ and $v=M_{t+1}(f)$ satisfy $u+v\le M$. One term of the binomial expansion gives

$$
(a+1)u^av\le(u+v)^{a+1}\le M^{a+1}.
$$

Use the $a$ extra copies of the near endpoint and one ordinary copy of the other endpoint. Every unused factor is nonincreasing. Consequently $(a+1)^m P_{t+1}\le P_t$. Multiplying over depths gives

$$
(a+1)^{mD}\le P_0 \le N^{N+a(k+1)U}.
$$

This is where using two lengths helps. We can assign a large weight to the short region near edit boundaries while paying only a linear total weight.

Put $R=N/k$, $S=R/\ell$. For $S<16$ the trivial bound $2N$ suffices. Otherwise choose

$$
a=\lfloor S^{1/4}\rfloor,\qquad
U=\lceil R/a\rceil,\qquad
D=\left\lceil\sqrt{R\ell/\log_2(a+1)}\right\rceil .
$$

Here $a\ge2$, $a^2\log_2(a+1)\le a^4\le S$, and $\log_2(a+1)=\Theta(\log_2(2+S))$. Thus $D\le U$, $a(k+1)U=O(N)$ and $N\ell/U\le ka\ell\le kD$. The product bound gives $m=O(N\ell/(D\log_2(a+1)))=O(kD)$. Substitution proves the upper bound.

## 3. Binary records

Choose $h=2^b$ with $b\ge20$, depth $d\ge1$, and $1\le f<h$ bundles. We use $K'=fh^{d-1}$ substitutions. Indices of digits start at one. Every digit is in $\{0,\ldots,h-1\}$. In each bundle create the following records with payload vector $x$ and sorting key $z=(z_0,\ldots,z_d)$.

| Type | Payload | Sorting key | Flag before and after |
| --- | --- | --- | --- |
| Helper | Each $x=(x_1,\ldots,x_d)$ twice | $(0,x)$ and $(1,x)$ | $0\to0$ |
| Edited | Each $x=(h-1,x_2,\ldots,x_d)$ once | $(0,x_2,\ldots,x_d,0)$ | $1\to0$ |

Sort first by bundle, then by $z_0$ increasing. At the first differing later digit $z_i$, sort increasingly if the common $z_{i-1}$ is odd, decreasingly if even. Break equal keys with the helper first. Assign distinct ranks $1,\ldots,M$ in this order, where $M=(2h+1)K'$. This order determines tags, independently of physical layout.

Set $W=\lceil\log_2(M+1)\rceil$. Write $E(r)$ for the $W$-bit binary representation of $r$ with each bit $\beta$ encoded as $\beta1$, most significant first. Encode each payload digit $x_i$ by the $h$ bits $[x_i=j]$ in **decreasing** order $j=h-1,\ldots,0$, again encoding each bit as $\beta1$. Denote the concatenation by $C(x)$. A text starts with `000001` followed by $E(0)$, then all records in a common fixed physical order, then any common number of ones. A record is

$$
C(x)\ G\ \mathrm{flag}\ 1\ E(\mathrm{rank}),\qquad G=\mathtt{10001}.
$$

Only the designated flags change. Each text is Lyndon, since every nonempty proper suffix has fewer than five initial zeros. The suffix order is therefore also the rotation order. Indeed when one suffix is a proper prefix of another, the shorter wraps to the whole Lyndon word, smaller than the nonempty suffix still to be compared. A least endmarker gives the same order of original starts, with an extra first row and a changed label for start zero. The first two original starts in order are positions zero and one (five and four leading zeros). Their circular labels are always 1 and 0, so the endmarker changes the run count by the same amount in both texts.

## 4. Which groups can gain or lose runs?

The only occurrences of $G$ are the indicated markers. Outside the header all other zeros are isolated, and the header's five zeros cannot realize a bounded run of three zeros. Group payload starts by their prefix through the end of their own $G$, including that marker. These are disjoint contiguous intervals in both sorted lists, in fixed relative order. In fact a matching prefix must reach a marker at exactly that offset. This forces the same position in a payload. No group's prefix can be a proper prefix of another, since the first marker terminates it.

Temporarily remove the following starts in both words for each edited record.

* The $2W$ positions of the tag immediately **before** its payload, using the dummy tag if necessary.
* Its five marker starts, the flag and the following guard.
* Its $d$ payload guards immediately after a data bit equal to one.

All other nonpayload starts keep their labels and relative order. Indeed any such suffix reaching a changed flag must already have read the preceding complete tag, the entire payload and the marker. Equality up to this flag in another suffix forces marker alignment and equality of the preceding tags. Those tags uniquely identify the record, hence also the start. Thus an order comparison between distinct surviving nonpayload starts cannot first change there. A nonpayload suffix also cannot pass a payload group. It cannot match the group's prefix, and if it reaches a changed flag, its own first marker has already occurred at a different offset or the prefix has already differed. This argument uses suffix order, so no comparison needs to wrap.

Payload starts at a data bit emit 1. A start at its guard emits the data bit. For a guard in digit $i$ at bit $j$, if the remainder of this digit contains a one then all rows in the group emit zero. Otherwise the group consists of records with $x_i\ge j$ and fixed later digits $x_{i+1},\ldots,x_d$. Helpers in the group emit $[x_i=j]$. All surviving edited rows here emit zero and have $x_i>j$.

Before the edits, helpers appear in tag order followed by the edited zeros. After the edits, those zeros merge into the helpers in tag order. **Removing the old trailing zeros costs no transitions.** Whenever they occur, $j<h-1$. The last helper in the final bundle has $z_0=1$, then $z_1=\cdots=z_{i-1}=h-1$, all odd. Its $z_i$ is maximal, namely $h-1$, so its label is already zero. Erasing the trailing copies leaves the same letter at the boundary. Inserting zeros elsewhere cannot decrease the number of runs, even at group boundaries.

## 5. Counting forced separations

Fix a bundle, $i$ and $h/4\le j<h/2$. Set $x_{d+1}=0$ for convenience. Use edited records satisfying $x_{i+1}<h/4$ and either

* $i=1$, or
* $i\ge3$, $x_{i-1}$ odd and $x_i$ even with $x_i\ge h/2$.

These rows survive and emit zero. Inside the relevant group of Section 4, helper bins are indexed by prefixes $(z_0,\ldots,z_{i-1})$. Every bin occurs, since later payload digits are fixed and $z_i$ ranges from $j$ through $h-1$. The edited prefix ends in an even digit. Its bin is followed by the bin with that digit increased by one. For $i=1$ the two bins are 0 and 1. For $i\ge3$ the preceding digit is $x_{i-1}$, odd, so this increase is indeed the next bin. This is why we skip level two.

In the even bin the last helper has $z_i=j$ by decreasing order. In the next bin the first helper also has $z_i=j$ by increasing order. Both emit one. The edited key has $z_i=x_{i+1}<j$, so its zero enters exactly that gap between consecutive helpers. Different selected records at this level and bit give different gaps, since bundle, bin and later payload digits recover the whole edited record. Different levels or bits use disjoint groups.

The first level uses at least $K'/4$ records per bit. Each level from three on uses at least $K'/32$ by independent digit choices (the final level has the automatic last-digit test). There are $h/4$ bit choices. Thus at least $K'dh/256$ distinct gaps gain two transitions each, including when $d=1,2$. On restoring the deleted rows, each insertion can increase the old count by at most two and cannot decrease the new one. The total increase is at least

$$
2K'\left(dh/256-(2W+7+d)\right)\ \ge\ K'dh/256.
$$

Indeed $K'<h^d$ gives $W\le(d+1)b+2\le4db$, and $2(8b+8)\le2^b/256$ for $b\ge20$.

## 6. Fitting every budget and length

Let $A=256\cdot4^{20}$ and $K=\min(k,\lfloor n/(AL)\rfloor)$, positive for all sufficiently large $n$. Choose the largest integer $b\ge20$ satisfying

$$
64 K d\,4^b\le n,\qquad d=1+\lfloor(\log_2 K)/b\rfloor .
$$

The choice 20 works since $d\le L$. Set $h=2^b$, $p=h^{d-1}$ and $f=\lfloor K/p\rfloor$. Then $p\le K<h^d$, $1\le f<h$ and $K/2<K'=fp\le K$. Before padding the length is

$$
6+2W+(2h+1)K'(2hd+7+2W)\le64 K d h^2.
$$

Pad with ones to exactly $n$. Since $b+1$ fails and its associated depth is at most $d$, we have $n<256 K d h^2$. Therefore $n=\Theta(Kdh^2)$ and $L=\Theta(db)$ by the bounds on $K$. This gives $n/(KL)=\Theta(h^2/b)$, whose logarithm after adding two has order $b$. Thus $F(n,K)=\Theta(Kdh)$, achieved up to constants by Section 5. If $K<k$, then $n/(KL)$ is bounded by an absolute constant, so the gain is already $\Omega(n)$. This completes the uniform bound. The numerical constants are deliberately conservative.

## 7. Scope and prior work

[Relative FM-indexes](https://citeseerx.ist.psu.edu/document?doi=9bb08f60b6b3328406574e12a50d1ada843d9f1f&repid=rep1&type=pdf#page=10) asks about relating BW-distance and invariant subsequences to input differences. We consider the ordinary output LCS. The [invariant version](multiple-edits.md#why-source-order-matters) additionally constrains source order. [Giuliani et al.](https://arxiv.org/pdf/2404.10426#page=22) gave square-root run changes for one edit. [Inenaga, Hexagon v2 Theorem 14](https://hexagonmath.org/pdf/2612.04353v2#page=16) (formerly [v1 Theorem 18](https://hexagonmath.org/pdf/2612.04353v1#page=18)) gives an even finer one-edit common subsequence bound involving the starting run count. Our argument shares the idea of looking at differently labelled pairs. It bounds a matching by weighted occurrence counts and does not retain that run parameter. [Multiple edits for LZ77](https://arxiv.org/abs/2611.39263) address another measure. The proposed contribution here is the uniform interpolation and matching binary construction. See the [dated search](../../research/log/2026-12-30.md#2047-utc05--bw-distance-after-several-edits) for limitations.

Run `python3 -B BBWT/notes/bw_distance_check.py` and `lake env lean -DwarningAsError=true BBWT/notes/BWDistance.lean` at the project root. The tests reconstruct alignments, weighted products and survivor words, directly sort finite witnesses and check large symbolic sizes numerically. Lean proves the binomial charge, aggregation over an edge list with unused factors and the implication from per-depth inequalities to the budget. The graph, occurrence interpretation, construction and asymptotic estimates remain informal.
