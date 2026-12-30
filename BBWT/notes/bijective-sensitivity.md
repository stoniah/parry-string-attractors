# A single edit can change almost linearly many BBWT runs

30 December 2026 · [Construction](bijective_witness.py) · [Checks](bijective_check.py) · [Lean lemmas](BijectiveSensitivity.lean) · [Log](../../research/log/2026-12-30.md#2102-utc05--additive-sensitivity-of-bbwt)

Research draft. The main proofs are by hand. The priority review is provisional.

## Proposed results

Use a totally ordered alphabet of size **at most** $\sigma$, with $\sigma\ge2$. For outputs $u,v$ let $\Delta(u,v)=|u|+|v|-2\operatorname{LCS}(u,v)$ be insertion/deletion distance. Count linear runs, without joining the ends. One insertion or deletion changes this count by at most two.

Write $B$ for BBWT, $C$ for circular BWT and $S$ for BWT with one fresh least endmarker. Put

$$
J(n,\sigma)=\frac{n}{\sqrt{1+\log_\sigma n}} .
$$

Each comparison below has worst-case output distance **and** worst-case absolute run difference of order $\Theta(J(n,\sigma))$, uniformly for all sufficiently large $n$.

| Outputs | Allowed inputs |
| --- | --- |
| $B(x),S(x)$ or $B(x),C(x)$ | $|x|=n$ |
| $B(x),B(y)$ | $y$ a rotation of $x$, $|x|=n$ |
| $B(x),B(y)$ | One substitution, insertion or deletion, with larger length $n$ |

Each edit type suffices separately for the absolute difference. In particular one **binary substitution** can increase the run count by $\Omega(n/\sqrt{\log n})$. With an alphabet of polynomial size $n^\epsilon$ for fixed $\epsilon>0$, the order is linear. The [window theorem](edit-window.md) treats edits at specified positions, including a smaller upper bound at the right endpoint. The statement concerns additive changes. It does not resolve multiplicative sensitivity.

More generally, with at most $1\le k\le n$ edits and larger input length $n$, the two BBWT maxima are

$$
\Theta\!\left(J(n,\sigma)+F(n,k)\right),\qquad
F(n,k)=\min\left\{n,\sqrt{\frac{nk\log_2(2n)}{\log_2(2+n/(k\log_2(2n)))}}\right\}.
$$

This last statement uses the [ordinary multi-edit theorem](bw-distance.md). The single-edit result only needs the [simpler context bound](multiple-edits.md).

## 1. Sweeping the Lyndon factors

We first bound $\Delta(S(x),B(x))$. Write the nonincreasing Chen–Fox–Lyndon factorization as blocks of equal factors. The distinct factors decrease strictly. Write $F^\infty$ for periodic repetition. We use the usual facts that Lyndon words are primitive, strictly smaller than any nonempty proper suffix, and ordered as their periodic repetitions. For the last fact, if $F<G$ and $F$ is a prefix of $G=FU$, then $G<U$ by the suffix property, so $FG<GF$ and $F^\infty<G^\infty$. Otherwise a mismatch settles it.

Use one row per text position, with ties broken by **larger source index first**. Drop the sentinel start, and mark for deletion the first position of every block of equal factors. This takes care of all predecessor changes, including the first character of the text. All other labels are original predecessors throughout. BBWT sorts cyclic rotations of each factor by their infinite repetitions and emits the predecessor in the same factor.

Process entire blocks from right to left. At a step write $P$ for the still unprocessed prefix, ending in copies of $F$. Let $G$ be the next distinct factor to the right, or the endmarker if none. The processed part already has its final periodic keys. A start in $P$ with remaining suffix $V$ of length $d$ changes key from $VG^\infty$ to $VF^\infty$. This simultaneously fixes all copies of $F$ and gives the desired continuation for the next step. The initial keys order positions as ordinary suffixes with a least endmarker.

The internal order of $P$ is unchanged. For any nonempty suffix $U$ of $P$, we have $U^\infty\ge F^\infty$. Indeed it consists of a possibly partial factor followed by whole factors. Each piece $W$ satisfies $WF^\infty\ge F^\infty$, since a proper nonempty suffix of a Lyndon factor beats that factor at a strict mismatch, and each whole factor is at least $F$ in periodic order. Concatenate from the right. Here we use $WZ\ge Z$ iff $W^\infty\ge Z$ for an infinite word $Z$, obtained by removing common copies of $W$. If a shorter remaining suffix is a prefix of a longer one, compare their continuation $Z$ to $UZ$ for this leftover suffix $U$, with $Z=G^\infty$ or $F^\infty$. The shorter one comes first both times, including equality by the tie rule. All other internal comparisons are decided earlier.

Thus only comparisons with already cyclic rows matter. Suppose a row in $P$ passes a differently labelled cyclic row. The cyclic row must begin with $V$. Shift its start forward $d$ positions on its own cycle to an endpoint $e$, and let $E$ be the periodic key there. Then

$$
G^\infty < E < F^\infty.
$$

At the low equality the cyclic row was already first by the tie rule. High equality is impossible since a strictly smaller Lyndon factor cannot have a rotation equal in periodic order to $F$. These open intervals are disjoint across the steps.

We may delete the moving start for each such crossing. Once there are no inversions of different labels among survivors, the outputs agree there. Adjacent swaps of inverted pairs then exchange only equal labels.

## 2. Why the relevant endpoints are separated

Fix integers $1\le q\le D$. Call a step good if $|F|>q$ and $G^\infty,F^\infty$ agree through $2q$ symbols. Discard moving starts with $d<q$ at each good step. For each remaining moving start that passes a different label at that step, select one witnessing cyclic row and its endpoint as above. Ignore any already deleted starts.

**Separation lemma.** Selected endpoints are distinct and on each cycle are spaced at least $q$ positions apart, including the wraparound gap.

Coinciding endpoints would use the same gap and hence the same cut. Two different distances $d<d'$ ending there are impossible. The longer match would force agreement of the predecessors of the shorter pair. For equal distances the moving start is identical.

Now suppose the second endpoint lies $0<t<q$ steps forward from the first, possibly returning to the same endpoint on a short cycle. Denote the two upper Lyndon words by $A,B$. Read the $t$ symbols starting at the first endpoint as $U$ and the next $t$ as $V$. Their concatenation agrees with the first $2t$ symbols of $A^\infty$ by goodness. Thus $U\le V$, since a Lyndon word is minimal among its rotations. But $V$ is the length-$t$ prefix of $B$ by goodness of the second gap, and $U$ is its length-$t$ suffix because the second match reaches at least $q$ positions back. A Lyndon word beats its shorter proper suffix at a strict mismatch, giving $V<U$. This contradiction proves the lemma.

Consequently, across **all** good steps we pay at most $n/q$ such deletions. The [Lean proof](BijectiveSensitivity.lean) verifies the conflicting prefix and suffix comparisons by first mismatches.

## 3. Paying for the remaining steps

Very long matches can be covered in advance. Use the multiset of cycles consisting of the full text as one cycle and all individual factors as separate cycles, of total length $2n$. Group all starts by length-$D$ forward context and predict one modal predecessor per group. Mark a text position for deletion if either representation errs. This costs at most

$$
\frac{2n\log_2(2n)}{D+1}
$$

by the [halving argument](optimal.md#2-few-rows-need-exact-ranks). Briefly, when extending contexts to the left at a fixed endpoint, every modal error at least halves the number of occurrences. Summing the errors at depths $0,\ldots,D$ and using monotonicity under right refinement gives the claim. Any crossing with $d\ge D$ would compare a full-text start to a factor start with equal length-$D$ contexts and different labels, so it is covered. For each bad step discard the remaining starts with $d<D$.

Put $L=\log_\sigma n$. If $L<64$ use the trivial linear bound. Otherwise take $q=\lfloor\sqrt L\rfloor$ and $D=\lceil\log_2^2(2n)\rceil$. There are $O(n/L)$ distinct Lyndon factors. Those shorter than $L/2$ have only $O(\sqrt n)$ possible values, and longer ones use at least $L/2$ symbols each. There are $O(\sigma^{2q})$ bad steps. Indeed the consecutive periodic roots are sorted, so a change of length-$2q$ prefix happens at most $\sigma^{2q}$ times, including the final endmarker. The number of words of length at most $q$ is at most $2\sigma^q$. Since $2q\le L/4$, all bad steps together cost $O(n^{1/4}D)$. Including both copies of each deleted position and the sentinel, the distance is

$$
O\!\left(1+\frac{qn}{L}+\frac nq+n^{1/4}D+\frac{n\log_2(2n)}{D+1}\right)=O(J(n,\sigma)).
$$

## 4. A family with many simultaneous changes

The idea is to move a one between two zeros in each of many sorted groups. A single substitution merges a descending list of factors into one Lyndon word. Each high record then wraps into its low partner instead of itself. A shared tail supplies the zeros. Each tail entry serves many groups at once.

Fix $h\ge32$ and $f\ge1$. Use alphabet symbols $0,\ldots,\sigma-1$. A code is a fixed-width numeral, most significant digit first, with each digit followed by a 1. All codes below use binary numerals except for a name $N$ of width $W\ge1$ in base $\sigma$, with $f\le \sigma^W$ distinct names. Use one fixed width for indices $0,\ldots,h-1$ and another for ranks $0,\ldots,2h+2$, in each case the bit length of $h$ or $2h+2$ respectively.

There are $2h+1$ choices $x$, with a size $s(x)$, ordered by their rank codes $R(x)$ as follows. The two unused ranks have codes $L_0,H_0$.

| Choice | Size | Rank |
| --- | --- | --- |
| $A_j$ for $j=h,\ldots,1$ | $j$ | $h-j$ |
| Low delimiter $L_0$ | | $h$ |
| $B_j$ for $j=1,\ldots,h$ | $j$ | $h+j$ |
| High delimiter $H_0$ | | $2h+1$ |
| $C_*$ | $h+1$ | $2h+2$ |

Let $M_i$ be $0^5 1$ followed by the index code of $i$. Use
$P_i(x)=R(x)\,0\,1^{s(x)}M_i$.
For every name and every vector of $h$ choices, put one entry into the tail, in any fixed order,

$$
P_0(x_0)\cdots P_{h-1}(x_{h-1})\,N\,R(x_0)\cdots R(x_{h-1}).
$$

For each index $i$ define a key, omitting precisely $x_i$,

$$
K=M_i P_{i+1}(x_{i+1})\cdots P_{h-1}(x_{h-1})\,N\,R(x_0)\cdots R(x_{i-1}).
$$

There are $m=fh(2h+1)^{h-1}$ distinct keys. They are prefix-free because the markers identify the index and the other fields can be parsed deterministically. In particular, a forward block stores its full rank as well as a unary length. Otherwise choices $A_j$ and $B_j$ would be indistinguishable there.

For each key, in **decreasing** order, put down the following pair of records, high first.

$$
K\,H_0\,000\,1^{h+1},\qquad K\,L_0\,000\,1.
$$

The old word $x$ is the concatenation of

1. `0001` and `00001`,
2. all the record pairs,
3. one final factor consisting of `0000001`, all tail entries, any desired number of padding ones, and `00001`.

These are exactly its Lyndon factors. In each record only the initial marker and later markers can start with five zeros. Later markers have strictly larger indices. Every other proper suffix loses earlier. The tail has a unique initial six zeros and its other zero runs are shorter. These Lyndon words are in strictly decreasing order. Replace the first 1 of the header by 0 to obtain $y$ starting with eight zeros, or delete it to obtain a header with seven zeros. Either result is Lyndon. The reverse deletion gives an insertion example.

## 5. Counting the gain without assuming that other groups behave well

Temporarily drop corresponding starts on both sides. Drop the initial header, the final five positions of the tail, and the three separator zeros and first following one in every high and low record. At most $8m+14$ starts are dropped per side. All remaining labels agree at corresponding starts because each old factor ends in 1. Call the last $h$ starts of each high record moving. These emit one.

**Other starts keep their relative order.** Within a record, a retained nonmoving start reads through a first bounded run of three zeros (`10001`) at its separator. In the tail it reads through a first bounded run of four (`100001`) at the terminal marker. Neither pattern occurs elsewhere before those markers. A comparison agreeing through the first such pattern must align the same kind of ending at the same offset. Two tail starts would then coincide. For two record starts, different trailer lengths are distinguished just after the first trailer one, since a low trailer is followed by a zero in both words. For the same trailer length, the old continuation is the record's own beginning and the new continuation is the next record's beginning, or the tail after the last record. Both lists are strictly decreasing in the same physical order. This proves stability even for comparisons that reach the end of a record.

For each key $K$ and $1\le d\le h$, consider the prefix $1^d K$. These disjoint sorted intervals contain the moving starts, one per interval. They remain in the same order relative to all outside starts. Here is the full membership check.

* Exactly five zeros preceded by 1 and followed by 1 locate a marker. For a terminal high row the marker belongs to its own key before editing and the partner's identical key afterwards.
* A marker strictly inside some record's key, say at index $i$ inside a key starting at index $j<i$, cannot realize a complete key starting at $i$. In the echo list it has a delimiter at slot $j$, where the required key must have a valid choice rank.
* The remaining occurrences are at tail markers of index $i$ with the other choices and name fixed, and $s(x_i)\ge d$. The row there emits zero for $s(x_i)=d$ and one for $s(x_i)>d$. Its next field after $K$ is $R(x_i)$. A start outside these cases cannot cross into the interval, since membership is decided by these same fields before any changing continuation, including the delimiter mismatch for an internal marker.

The $A$ choices contribute $1^{h-d}0$ and the $B$ choices contribute $01^{h-d}$. The final choice contributes 1. The moving one initially has rank $H_0$, between the $B$ choices and the final one. It now has rank $L_0$, between the $A$ and $B$ choices. Writing $p=h-d$, the interval changes from

$$
1^p\,00\,1^{p+2}\quad\text{to}\quad 1^p\,010\,1^{p+1}.
$$

This gains exactly two transitions and preserves both endpoints, also for $p=0$. There are $mh$ intervals. Restoring each old start can add at most two runs and restoring a new start cannot decrease the count. The full increase is at least $2mh-2(8m+14)=\Omega(mh)$. This calculation concerns the two BBWTs directly.

## 6. Every length and alphabet bound

Take $h=\max(32,\lfloor\sqrt{\log_\sigma n}\rfloor)$ and $W=\max(1,\lceil\log_\sigma n\rceil)$. Then $W\le4h^2$. With $m_0=h(2h+1)^{h-1}$, choose

$$
f=\left\lfloor \frac{n}{1024h^2m_0}\right\rfloor .
$$

Uniformly in $\sigma\ge2$, $\log_2(h^2m_0)=O(h\log_2 h)=o(\log_2 n)$, so $f\ge1$ for sufficiently large $n$. There are enough names. The unpadded construction fits. Indeed each marker and rank code costs at most $2h$ symbols, each forward block at most $6h$, and each key or tail entry at most $16h^2$ including the name. There are two records and fewer than three tail entries per key on average. The fixed header and terminal symbols also fit the displayed allowance. Pad to length $n$. Since $m=fm_0=\Theta(n/h^2)$, the gain is $\Omega(n/h)=\Omega(J(n,\sigma))$. Even when $\sigma$ is large, only the name field needs the larger alphabet.

## 7. Transfer to the other comparisons

Circular BWT and sentinel BWT of the same word differ by $O(\sqrt{n\log(2n)})$ in output distance by viewing the endmarker as one insertion into a circular text. This is uniformly $o(J)$. The same estimate applies to the change in ordinary circular BWT under our one substitution. Since $B(y)=C(y)$ for the edited Lyndon word, the triangle inequality and the run bound give the claimed **lower** run gaps between $B(x)$ and both ordinary transforms of $x$. Rotating $x$ to its smallest rotation gives $C(x)$ as BBWT, also for powers because the smallest rotation is a power of a Lyndon word. Circular BWT is rotation invariant, so the rotation upper bound follows from two applications of the same-word bound.

For edits use the triangle inequality through the two sentinel BWTs and [their distance bound](bw-distance.md). The function $J$ increases with length for $\sigma\ge2$. For the reverse inequality take the larger of the one-edit lower bound here and the binary Lyndon multi-edit lower bound there. The maximum is at least half the sum. Run gaps imply output distances at least half as large. Empty smaller inputs cause no problem since then $k=n$.

## 8. Prior work and reproduction

[Jeon and Köppl, §7](https://www.mdpi.com/2227-7390/13/7/1070) established square-root additive lower bounds for BBWT. [The BBWT survey](https://drops.dagstuhl.de/storage/01oasics/oasics-vol131-manzinis-festschrift/html/OASIcs.Manzini.2/OASIcs.Manzini.2.html) reviews sensitivity, rotation and the comparison of the two transforms. [Badkobeh, Bannai and Köppl](https://arxiv.org/abs/2406.16475) study run ratios and optimal rotation. The [one-edit bound for ordinary BWT](https://hexagonmath.org/pdf/2612.04353v1#page=18) does not address the simultaneous change of many Lyndon boundaries. Our proposed addition is the alphabet-dependent additive order with the matching distance estimate. See the [dated review](../../research/log/2026-12-30.md#2102-utc05--additive-sensitivity-of-bbwt) for search coverage and uncertainty.

Run `python3 -B BBWT/notes/bijective_check.py` and `lake env lean -DwarningAsError=true BBWT/notes/BijectiveSensitivity.lean`. The Python tests check the sweep, factorization, row order, filtered gains and full counts on finite examples. [Lean](BijectiveSensitivity.lean) checks only the local separation and two-transition lemmas. The reductions, construction and asymptotic analysis are informal.
