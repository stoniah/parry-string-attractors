# Counting smallest attractors with arbitrary flanks

30 December 2026 · [Exact algorithm](flanks.py) · [Finite proofs](flank_check.py) · [Research log](../research/log/2026-12-30.md)

Let $D=0100010101000100\cdots$ be the period-doubling word with $D[2i-1]=0$ and $D[2i]=1-D[i]$. A string attractor marks positions of a word so that each distinct nonempty substring has some occurrence containing a mark. Write $\gamma$ for its smallest size and $N$ for the number of distinct sets of that size.

**Main result.** At length scale $n$, period-doubling factors requiring three marks can have as few as order $n\log n$ or as many as order $n\log^2 n$ minimum attractors. The position of the length within each exceptional band determines the order of growth, uniformly over all the distinct words of that length requiring three marks. We give an exact counting algorithm, formulas for the four minima and a uniform estimate with an additive error.

## Statements

Fix $h=2^k$ and $16h\le n<32h$. By the [size classification](factors.md) exactly the following factors have $\gamma=3$. Take the indicated seed $s$ of length $c$ beginning at position $p$ in $D$, and form

$$
F_i(h,x,y)=D[ph-x\,..\,(p+c-1)h+y],\qquad 0\le x,y\le2h-2.
$$

| Row $i$ | $p$ | $c$ | Seed | $b_i$ |
|---|---:|---:|---|---:|
| 1 | 48 | 17 | `00100010101000100` | 1 |
| 2 | 8 | 17 | `10100010001000101` | 2 |
| 3 | 6 | 21 | `101010001000100010101` | 2 |
| 4 | 44 | 25 | `0010001000101010001000100` | 2 |

The **core** is $F_i(h,0,0)$. The flanks are the $x$ and $y$ added letters. Write $N_i(k,x,y)=N(F_i(h,x,y))$.

**Theorem 1.** Given a start and length $n$ in $D$, `minimum_count` computes $N$ using $O(1+\log n)$ operations on indices, counts and bounded-size tables. The initial reduction constructs words of at most 32 letters. At small lengths it can construct the complete factor. This counts word operations, including bit-length operations. Costs on arbitrarily long integers depend on the representation.

**Theorem 2.** Within each row the unique minimum of $N_i$ occurs at the core. For $k\ge1$ put $\epsilon=(-1)^k$ and $g=2^{\lfloor k/2\rfloor}$. Six times the minimum equals

$$
h(Ak+B+C\epsilon)+D_1 k+E+G\epsilon+g\,H_k.
$$

| $i$ | $A$ | $B$ | $C$ | $D_1$ | $E$ | $G$ | $H_k$ even $k$ | $H_k$ odd $k$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 36 | 132 | −4 | 6 | −5 | −27 | 180 | 120 |
| 2 | 42 | 120 | 2 | 12 | −2 | 54 | 132 | 396 |
| 3 | 72 | 240 | −8 | 12 | −10 | 54 | 156 | 468 |
| 4 | 96 | 384 | 0 | 12 | −81 | −57 | 432 | 288 |

At $k=0$ the four counts are $46,69,84,113$. **Row 1 always has the smallest count among factors needing three marks in the block.** For instance, for lengths 64 through 127 the minimum is 190 at length 65 and the [maximum](triples.md) is 1,261 at length 109.

**Theorem 3.** Uniformly in the allowed $x,y$ as $k$ grows,

$$
N_i(k,x,y)=\frac{3b_i}{2}(x+y)k^2+O(hk),
\qquad
N_i(k,x,y)=\Theta\big(hk+(x+y)k^2\big).
$$

Thus with $t=n-(c-1)h-1$, the growth changes around $t=h/k$. If $t$ is a fixed positive fraction of $h$, the leading term depends only on the row and $t$, even though the exact count can depend on the split. In particular the ratio between row 2 and row 1 tends to two when $t$ is a fixed positive fraction of $h$. At $t=0$ use Theorem 2. The additive error alone would not give the lower bound near zero.

## 1. Exact counting

We use two results from [the proof for maximal flanks](triples.md). First, any attractor of a member of the family still works after either flank is extended within the allowable range. Second, at $h\ge4$ every attracting triple of the longest word lies in the core, with its marks in three distinct cells of the top grid. A cell of that grid is a grid point, a midpoint, or an open half-gap. It follows that every minimum triple of a shorter member is also in the core and separated in this way. For $h=2$ direct enumeration in the regression checks the four longest words, and every cell is a single position. At $h=1$ there are just the seeds.

### Which tests to make

Recall the [dyadic substring decomposition](triples.md#1-substrings-at-dyadic-scales). At spacing $d=2,4,\ldots,h$ the support for a word $v$ and paddings $a,b$ is the union of

$$
[di-a,dj+b]\quad\text{over all occurrences }D[i..j]=v
$$

that fit in the given factor. Here $0\le a,b<d$. The top spacing uses every $v$ containing a zero. Smaller spacings use the zero runs of lengths 1 through 3. For the singleton `0` and $d\ge4$ require $\max(a,b)\ge d/2$. This ensures that successive expansions keep the one needed for parity alignment. Spacing one only tests the ordinary zero runs. At a smaller spacing we can drop the length-two test because each padded triple-zero occurrence is the union of its two padded double-zero occurrences, and these tests always have occurrences in the core. At spacing one the triple also covers the singleton.

The parent bounds are

$$
\left[\frac{ph}{d}+\left\lceil\frac{a-x}{d}\right\rceil,\quad
\frac{(p+c-1)h}{d}+\left\lfloor\frac{y-b}{d}\right\rfloor\right].
$$

For fixed bounds larger paddings only enlarge the support. Thus we need just the three possible left paddings $0,d/2,(x+1)\bmod d$ and their right analogues using $y$. The last value is the first padding that can change the parent endpoint, with zero denoting no change. At $d=1$ use zeros.

### The finite description of a mark

For each mark $m=qd+r$ partition the integer residues $0\le r<d$ into half-open intervals at the following cuts, sorting and removing duplicates.

$$
0,\quad 1,\quad \lfloor d/2\rfloor,\quad \lfloor d/2\rfloor+1,\quad
(-x-1)\bmod d,\quad (y+2)\bmod d,\quad d.
$$

These distinguish grid points, half-gaps and the comparisons with padded interval ends. For example, a positive left padding $a$ reaches into the preceding gap as far as residue $d-a$. A right padding $b$ stops just before residue $b+1$. Membership is constant on every cell. Each cut at spacing $2d$ reduces modulo $d$ to a cut at spacing $d$, so refinement never straddles a previous cut.

At the top use one representative per cell in the core and compute the union of occurrence intervals for each test. Keep exactly the triples of distinct cells hitting every union. The number of cells is bounded independently of $h$ since the core spans just $c-1$ grid spacings. The groups of positions represented by a surviving triple are disjoint.

At spacing $d$ retain for each cell its first residue and

$$
L=\min(4,q-ph/d),\qquad R=\min(4,(p+c-1)h/d-q),\qquad D[q-2..q+3].
$$

A run of length $s\in\{1,3\}$ hitting the mark must start at $q+i$ with $1-s\le i\le1$. With $j=i+s-1$ the required letters lie in the recorded context. Check that they are zero and that

$$
di-a\le r\le dj+b,\quad d(L+i)+x\ge a,\quad d(R-j)+y\ge b.
$$

Truncation at four is exact since $i\ge-2$, $j\le3$ and both paddings are below $d$. These endpoint checks matter. For example in row 3 at $h=2,x=y=0$ the positions $18,40,51$ in $D$ pass the top tests and the unrestricted local tests, but miss every occurrence of `000` inside the actual word. A hit on a zero triple extending beyond the word cannot be used.

To halve the spacing, the new quotient has the form $2q+e$ with $e$ the half indicator of the old residue. The new distances are $2L+e,2R-e$ capped at four. The new context follows directly by doubling and complementing, putting zeros between samples. Refine each cell into its child cells, retaining triples that jointly satisfy every local test. Group by the sorted triple of descriptions, retaining all multiplicities. This sorting loses no information since future tests are symmetric and cells already have disjoint positions. At spacing one each surviving path represents one triple.

There are only a bounded number of cell labels per level, using the rank of the cut to name a residue class. All remaining fields have bounded domains. This proves Theorem 1 for the given family. To locate the family of an arbitrary input use [the seed test](factors.md) and the position of the first retained sample to recover $x$, then the length to recover $y$. When the minimum is two the earlier algorithm lists at most 44 pairs. In a unary word all singleton positions work.

## 2. At the core

Take $x=y=0$. For $d\ge8$ the cuts in order are $0,1,2,d/2,d/2+1,d-1,d$. Their roles are independent of $d$. In particular moving from $2d$ to $d$, the cuts in each half reduce to the same ranks in the new list for every $d\ge8$. The parent bounds depend only on whether each padding is positive. The top tests, the child lists and the three inequalities above therefore have identical answers at corresponding ranks. This gives one stationary transition $T$ for the steps down to spacing eight.

In [`core_proof`](flank_check.py) take the top vectors $A_i$ at spacing eight as representatives. To obtain the children of a state, rename its residues by the corresponding cuts at spacing sixteen and apply the step down to eight. Close the union of the four starting sets under this operation. There are 2,156 reachable states. Compute a terminal column $E$ by applying the three remaining steps to four, two and one. For $k\ge3$ the answer is $A_i T^{k-3} E$.

The finite check verifies in every coordinate, with integer arithmetic,

$$
(T^2-2I)(T-2I)^2(T-I)^2(T+I)(T+2I)E=0.
$$

This proves an eighth-order recurrence for all subsequent counts. The formulas of Theorem 2 satisfy it. In particular the term involving $g$ and $H_k$ doubles every two steps. The first eight values from $k=3$ determine the rest. The check compares through $k=11$ and evaluates the three smaller scales separately.

### Why the minimum is unique

The extension result gives the weak minimum. For $h\ge2$ add a single letter on the left. With the first core position labeled zero, the following triple now works and failed before.

$$
0,\quad ah,\quad bh-2,
\qquad (a,b)=(6,12),(4,14),(6,16),(10,16)
$$

in row order. For $h=2,4$ check directly. For $h\ge8$ the top tests pass after extension and fail before, checked at $h=8$ by `gain_proof`. Indeed the only paddings needed are zero, half, 1 or 2. The comparisons at these marks and the available parent ranges are unchanged for all $h\ge8$.

At any smaller spacing $d$ the three grid indices corresponding to $0,ah,bh$ are even. The first and third letters agree and the second is opposite, by the seeds and simultaneous complementation. When the second is zero, its triple and singleton tests have room for all paddings. Otherwise the first and third are zero. At $d=1$ the new letter completes the first zero triple. At $d\ge2$ the third mark lies in the unpadded triple centered at the third grid index, with all paddings available. The singleton at the first grid index covers tests with left padding at most one. For left padding at least two the singleton at the third index meets the third mark. Reflection handles a one-letter extension on the right, since the seeds and their flanks are symmetric by the valuation formula. Further extensions preserve all these sets.

For the comparison between rows 2 and 1 their difference at even $k\ge2$ is $h(k-1)+k+14-8g$, positive at two and plainly positive from four on. At odd $k$ it is $h(k-3)+k-13+46g$, positive already at one and from three on. Rows 3 and 4 exceed row 1 by direct subtraction, using $g\le h$ and $k\ge1$. The four values at zero settle that case.

## 3. Uniform dependence on flank lengths

We return to the [five-variable recurrence for maximal flanks](triples.md#an-exact-identity-and-a-smaller-recurrence). We use $U,V,W,X,Y$ with initial values $1,0,1,1,0$. The needed facts are recalled here to separate two sources of growth.

At a spacing at least four, ignore the ends and divide a gap into its midpoint and open halves. The marks are either points, midpoints or in open halves. For a point record whether it is a zero in a triple, an isolated zero or a one. For other marks record the pair of surrounding letters. Refining these types with the unrestricted tests of the maximal-flank proof gives the number of completions from a triple of types at spacing $2^{j+2}$. For the states used there these numbers are among $0,1,U_j,V_j,2V_j,W_j,X_j,Y_j$.

The simultaneous updates are

$$
\begin{aligned}
U'&=1+2U,& V'&=2+W,\\
W'&=1+4U+4V,& X'&=1+3U+2V,\\
Y'&=4+4W+4X+2Y.
\end{aligned}
$$

The non-$Y$ terms are $O((j+1)2^j)$, by the formula for $U$ and the two-step recurrence $V_{j+2}=4V_j+3+4U_j$. Only $Y$ can contribute to the larger leading term. All valid triples for shorter flanks also occur for maximal flanks, so we may count how many of the maximal-flank triples survive.

### Which of the leading cells survive?

Use a top coordinate $4q+t$ relative to the core, where $q$ is a gap number starting at zero and $t=1,3$ means its lower or upper open half. The starting triples labeled $Y$ use only open halves. Partition them into left and reflected right groups. The table gives the possible **first gap numbers** of the left triples and an associated bit $\delta$.

| Row | $\delta=0$ | $\delta=1$ |
|---|---|---|
| 1 | 1 | 0 |
| 2 | 0 | 1 |
| 3 | 2 | 3 |
| 4 | 1, 5 | 0, 4 |

For each side, bit and choice of open half of the farthest mark from that side, there are exactly $b_i$ starting triples. This gives $8b_i$ in all.

**Threshold lemma.** Let $r_1,r_2,r_3$ be the residues modulo $h$ of a maximal-flank solution in a $Y$ triple, in increasing order of the marks. A left triple survives exactly when

$$
x\ge \delta h+h-1-r_3.
$$

The reflected condition is $y\ge\delta h+r_1-1$.

**Top tests.** The stated partition and multiplicities are checked by `leading_cells`. For the thresholds, the only values to compare within a gap are the three residues and

$$
\theta=h-1-(x\bmod h),\qquad \eta=1+(y\bmod h).
$$

Keep the integer parts $\lfloor x/h\rfloor,\lfloor y/h\rfloor$ and the weak order of these five values together with $0,h/2,h$. This determines the top test. Indeed the nonstandard left padding is $h-\theta$ when $\theta>0$ and zero otherwise. The right one is $\eta$ when $\eta<h$ and zero otherwise. The parent ranges, the singleton restriction and the comparisons for each mark follow from this order. The proposed inequalities also depend only on this data. The restrictions $x,y\le2h-2$ simply exclude the top quotient with $\theta=0$ or $\eta=h$ respectively.

Every such order can be represented at $h=16$ by placing the distinct interior values in order in the seven slots of each open half. At sixteen `threshold_proof` checks every flank pair and every occupied combination of residue cells for each $Y$ triple. It tests 276,920 cases, using the exact support masks. They give precisely the claimed thresholds.

**Smaller scales.** It remains to justify that no finer test is lost. For left triples the last mark is more than $h$ from the right core endpoint, as checked in `leading_cells`. If the first mark lies more than $d$ from the left core endpoint then all unrestricted hits needed at spacing $d<h$ still work. Indeed a marked unpadded zero triple must have its even center at least two grid steps inside each endpoint, which are themselves even grid indices. It then fits with all paddings. A singleton hit with the required smallest padding must likewise be at least one step inside. All marks lie in the core.

Only a first mark in gap zero needs attention. When $\delta=1$, the threshold gives $x\ge h$, enough for all relevant hits even at a triple centered on the left endpoint. When $\delta=0$ this is row 2. The first and last marks are in the same choice of half, the last in gap 13. If they use upper halves, the first is already more than $h/2$ inside. Otherwise $r_3<h/2$ and $x\ge h-1-r_3\ge h/2$. This gives enough room at all spacings below $h/2$.

At $d=h/2$ the only possible lost test is a triple centered on the left endpoint with left padding $a>x-d$. Necessarily $a\ge d-r_3$. The third mark lies $r_3$ letters beyond grid index $2(8+13)=42$. Grid letters 43 through 45 spell `000`, and that occurrence with padding $a$ reaches the mark and fits with any right padding. The singleton tests already have room. This proves the lemma on the left and reflection proves the other side.

### Distribution within a half-gap

Fix one of the three coordinates of a $Y$ state. Of its accepted children exactly two are again $Y$. For this coordinate they occupy opposite open halves of its current interval, one each. The finite check `leading_cells` verifies this for all eight $Y$ states **before sorting the children**, so the coordinate is tracked correctly.

For a cut keeping a fraction $\lambda$ of the interval from one end, the number of surviving completions is

$$
\lambda Y_j + O((j+1)2^j)
$$

uniformly over cuts, including cuts at integer positions. Indeed, the two continuing children have equal weight $Y_{j-1}$. At most one is partially cut, so only one recursive discrepancy remains. The other children have total weight $O((j+1)2^j)$ by the non-$Y$ bounds. This includes any midpoint mass. Summing these errors down the successive refinements gives the claim.

The two half-gaps for a fixed left bit together contribute the selected length in a full gap, divided by $h/2$. Summing over both bits amounts to taking the length $x+1$ across two consecutive gaps. Multiply by $b_i$ for multiplicities and add the reflected contribution. With $j=k-2$ this gives

$$
N_i(k,x,y)=\frac{2b_i(x+y+2)}{h}Y_{k-2}+O(hk).
$$

For maximal flanks all $8b_i$ starting triples contribute fully. The [exact maximum in each row](triples.md#four-families) gives $8b_iY_{k-2}=6b_i h k^2+O(hk)$. Substitution gives the first estimate in Theorem 3. For the second, the core counts give a uniform lower bound of order $hk$. When $(x+y)k^2$ exceeds a sufficiently large constant times $hk$, the first estimate supplies the other lower bound. This proves both estimates.

## Reproduction and scope

**31 December correction.** The original [Theorem 1](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/PeriodDoubling/flanks.md#L26) excluded even short complete factors. For example `minimum_count(1,2)` spells `01`. The operation bound is unchanged. See the [audit](../Audit2026/triples.md) for a separate automatic-sequence derivation of the asymptotic operation count.

From the repository root with Python 3.11 or later run

```sh
python3 -B PeriodDoubling/flanks.py 192 65
python3 -B PeriodDoubling/flanks.py 170 109
python3 -B PeriodDoubling/flank_check.py --extended
```

The first two calls give the two extrema quoted for $h=4$. The last call verifies the finite steps in the proofs and compares against exhaustive enumeration on 1,136 distinct three-mark words through $h=8$, plus 36 larger examples. It checks the threshold lemma against actual sets of marks, including the smaller scales. A separate position-signature test checks all words in the four families through $h=4$ and every factor through length 32. The [repository checks](../check.sh) run the finite proof and a smaller regression.

These are computer-assisted mathematical proofs. The earlier [Lean formalization](Factors.lean) covers the sharp size bound. The new counting arguments have not been formalized in Lean. Automatic enumeration in principle is already available through [Charlier, Rampersad and Shallit](https://arxiv.org/abs/1102.3698), together with the attractor predicates of [Schaeffer and Shallit](https://arxiv.org/abs/2012.06840). In particular fixed-size tuples of marks can be counted by projecting the accepting paths of a deterministic automaton with a fixed digit length. [Banbara et al.](https://arxiv.org/abs/2602.16152v3) give exact counts at complete iterates and characterize prefix pairs by automata. The contributions proposed here are the explicit boundary calculation, exact lower extrema and dependence on the two flanks. Priority is provisional. See the [dated search record](../research/log/2026-12-30.md).
