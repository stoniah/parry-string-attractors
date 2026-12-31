# When do the two ends of a period-doubling factor interact?

30 December 2026 · [Finite proof and direct checks](interaction.py) · [Lean lemmas](Interaction.lean) · [Earlier counting algorithm](flanks.md) · [Research log](../research/log/2026-12-30.md)

Write $D=0100010101000100\cdots$ for the period-doubling word with $D[2i-1]=0$ and $D[2i]=1-D[i]$. A string attractor marks positions so that every distinct nonempty substring has some occurrence containing a mark.

The previous [classification](factors.md) gives four families of factors needing three marks. Fix $h=2^k$ and $M=2h-2$. Each family starts with a core $D[ph..(p+c-1)h]$ and permits $x$ extra letters at its left and $y$ at its right, independently in $[0,M]$. Number positions relative to the first core position, which has coordinate zero. Write $L=(c-1)h$ for the last core coordinate.

| Row | $p$ | $c$ | Seed $D[p..p+c-1]$ |
|---|---:|---:|---|
| 1 | 48 | 17 | `00100010101000100` |
| 2 | 8 | 17 | `10100010001000101` |
| 3 | 6 | 21 | `101010001000100010101` |
| 4 | 44 | 25 | `0010001000101010001000100` |

Let $S(x,y)$ be the set of all smallest triples and $N(x,y)$ its size, suppressing the row and $k$. By the [extension theorem](triples.md) these sets increase by inclusion in both variables. In particular every triple under consideration belongs to $S(M,M)$ and lies in the core. For such a triple call its zero-one membership function on the square its **profile**.

## Results

**Theorem 1.** In rows 1 and 3, every profile depends on at most one variable. Thus each additional triple is acquired by extending a specific end, and one end cannot make the other acquire that triple earlier. In particular

$$
S(x,y)=S(x,0)\cup S(0,y),\qquad S(x,0)\cap S(0,y)=S(0,0).
$$

All four rows have the following description. Write a triple as $(a,b,L-z)$ with $a,z$ measuring distances from the two ends. All profiles depend on at most one variable except possibly those in the following list. The rules apply to triples already known to be in $S(M,M)$.

* **Row 2.** Take $b\in\{4h,8h,12h\}$. Require either $0\le a,z\le h$ with $(a,z)\ne(h,h)$, or one distance zero and the other strictly below $2h$. The triple is present exactly when at least one of the following coordinatewise inequalities holds, ignoring a line with a zero distance in its guard.

$$
\begin{aligned}
(x,y)&\ge(2h-1-a,a-1) &&\text{if } a>0,\\
(x,y)&\ge(z-1,2h-1-z) &&\text{if } z>0.
\end{aligned}
$$

* **Row 4.** Take $b=12h$ and $2h<a,z<4h-1$. The triple is present exactly when $x\ge 4h-1-a$ or $y\ge 4h-1-z$.

The row 2 list includes single thresholds at $(M,0)$ and $(0,M)$ that depend on just one end. Every profile in all four families has at most two minimal extension pairs. The case $h=1$ has no choice of extension, so the dependence statements are trivial there.

**Theorem 2.** Define the correction and the local mixed difference by

$$
\begin{aligned}
C(x,y)&=N(x,y)+N(0,0)-N(x,0)-N(0,y),\\
B(x,y)&=N(x,y)+N(x-1,y-1)-N(x-1,y)-N(x,y-1),
\end{aligned}
$$

where $B$ uses $x,y\ge1$.

| Row | $C(x,y)$ | $B(x,y)$ |
|---|---|---|
| 1 and 3 | zero | zero |
| 2 | positive exactly if $x,y>0$ and $x+y\ge M$, zero elsewhere | zero below $x+y=M$, a multiple of three at least six on it, and either zero or $-3$ above it |
| 4 | nonpositive | zero or $-1$ |

In row 4, $B(x,y)=-1$ exactly when $(4h-1-x,12h,20h+1+y)\in S(M,M)$. For instance at $h=4$ and $x=y=3$, the four corrections are $0,12,0,-8$. In row 2 the positive correction can coexist with negative local differences.

**Theorem 3.** Let $J_i(k)$ count the triples in row $i$ whose membership genuinely depends on both variables. For $k\ge1$ write $\epsilon=(-1)^k$ and $g=2^{\lfloor k/2\rfloor}$. Then

$$
\begin{aligned}
J_1=J_3&=0,\\
J_2&=(3k+12-\epsilon)h-17,\\
6J_4&=(12k+12+4\epsilon)h+5+3\epsilon-(30+6\epsilon)g.
\end{aligned}
$$

For $k=0$ all four counts vanish. In rows 2 and 4 the fraction of triples on the longest word that depend on both ends tends to zero, of order $1/k$, by the [exact total counts](triples.md). At $h=8$ the two counts are 159 of 2,865 and 51 of 3,549.

## 1. Profiles of individual triples

We use the [grid description and test reduction](flanks.md#1-exact-counting). At spacing $d$ a test with padding $0\le u,v<d$ asks for a mark in a lifted occurrence $[di-u,dj+v]$ inside the actual word, using absolute indices temporarily. At $d=h$ the parent word $D[i..j]$ can be any substring of the available samples containing zero. At finer scales it suffices to test `000` and the singleton `0`, omitting the singleton at scale one. For a singleton at $d\ge4$ require $\max(u,v)\ge d/2$. Only the smallest paddings of each distinct parent window and the half-spacing cut need be used. The lower tests all have occurrences for all flank choices. Write $P_T(x,y)$ for success on the top tests alone.

### Finite reduction at the top

For $h\ge4$ the maximal-word top candidates are already described by the [quarter representatives](triples.md#the-top-scale). Within each sample gap the four classes are the starting grid point, lower open half, midpoint and upper open half. The final point is included separately.

The finite lemma below is checked by `finite_proof` in [interaction.py](interaction.py). For a candidate outside the two lists of Theorem 1, at least one of the following tests passes.

* For every $x$, $P_T(x,0)=P_T(x,M)$.
* For every $y$, $P_T(0,y)=P_T(M,y)$.

If $a\le h/2$ then the first test passes and $z\ge h$. The reflected statement holds for $z\le h/2$.

For a listed candidate in row 4 the top condition is the stated rule. For one in row 2 it is the stated rule with two relaxations. If $a=h$ omit $y\ge h-1$ in the first line. If $z=h$ omit $x\ge h-1$ in the second.

Here is why one value $h=16$ suffices for the lemma. Hold fixed the sample gap numbers of the marks and the quotients of $x,y$ by $h$. The top tests compare the three mark residues with the midpoint and two thresholds

$$
\theta=h-1-(x\bmod h),\qquad \eta=1+(y\bmod h).
$$

These comparisons determine all available parent intervals and all hits, as in the [earlier threshold proof](flanks.md#which-of-the-leading-cells-survive). The comparisons in the lists use the same order data. For example, $x+1\ge z$ compares $(\lfloor x/h\rfloor+1)h-\theta$ with $L$ minus the last mark. Keep also $1,h-1$ for the end cases and for substituting zero or $M$ for a flank. Any failure of **both** bulleted tests has simultaneous witnesses $x,y$. The very same order realizes both witnesses. Each open half has seven integer slots at spacing sixteen, enough to preserve the weak order of all these values. The designated values 1 and $h-1$ remain at the outermost slots. This argument also covers spacing four, where several values can coincide.

More explicitly, write $a=Ah+r_1$ and $L-z=Qh+r_3$. Rearrange the row 2 inequalities as $x+1+a\ge2h$, $y+1\ge a$, $x+1\ge z$ and $y+1+z\ge2h$. Once the integer parts are fixed, equality of the coarse parts reduces these to $r_1\ge\theta$, $\eta\ge r_1$, $r_3\ge\theta$ and $\eta\ge r_3$, respectively. Row 4 replaces $2h$ by $4h$ in the two sums. The endpoint case $\eta=h$ can also give equality across a one-step coarse difference if the other residue is zero. Both endpoints are distinguished. This uses only the single weak order above.

The checker expands every possible position in the maximal top cells at sixteen, then tests the two boundary equalities for unlisted candidates and all $31^2$ flank pairs for listed candidates. The candidate counts below precede the smaller-scale tests.

| Row | Unlisted | Listed |
|---|---:|---:|
| 1 | 17,895 | 0 |
| 2 | 32,161 | 951 |
| 3 | 34,931 | 0 |
| 4 | 36,201 | 297 |

The checker also verifies in row 2 that substituting any of the three allowed middle positions preserves top candidacy for listed triples. It checks all triples of the forms $(a,b,L)$ and $(0,b,L-a)$ with $1\le a<2h$, and $(1,4h,L-z)$ for $1\le z\le h$. These auxiliary checks use the same order reduction. The program treats $h=1,2$ directly by complete sets of actual attractors.

### The finer scales

At every $d<h$ both ends of the core are even grid indices. If both outer marks are more than $h/2$ from their respective ends, the smaller-scale tests hold already on the core. Indeed an unpadded zero triple meeting a mark has its center at least two grid steps inside each end. It still fits with any padding. A hit on a singleton with the smallest required padding is also at least one step inside. These observations use that the triple works on the longest word.

For an unlisted triple near the left end, all marks are at least $h$ from the right end by the finite lemma. Even a padded zero triple centered at the right endpoint cannot reach them, since $2d-1<h$. Every other zero triple that can hit them has room at the right. The same holds for singletons. Consequently at fixed $x$, if the full test succeeds at $(x,M)$ then its finer tests still pass at $(x,0)$, as do the top tests by the boundary equality. Monotonicity gives independence of $y$. Reflect for the other end. When both ends are distant either boundary equality suffices. This proves the unlisted assertion, and the distant case also settles row 4.

For row 2 first restore the missing restriction when $z=h$. Use $d=h/2$. In absolute grid coordinates the endpoints are 16 and 48. The middle mark is at 24, 32 or 40 and the right mark is at 46. These are all ones. The first mark has $a<h$, and index 18 is a one. Thus the only possible unpadded zero triple through a mark is centered at 16, forcing $x\ge d$. If $x<2d-1$, give that test left padding $x-d+1$ and right padding zero. The triple at 16 no longer fits. The next possible center is at least 20 and its padded occurrence cannot reach the first mark. Nor can such padding reach a grid point carrying a one. This forces $x\ge h-1$. Reflection treats $a=h$.

For sufficiency suppose the first line in row 2 holds. If $a>h$ then there is ample space on the right since $y\ge a-1$, and no mark is close enough to need left padding outside the core. Otherwise $x\ge h-1$, enough on the left at every $d<h$. Consider a hit from the longest word lost at the right boundary. Its center must be the right endpoint. Its radius $r$ before padding is zero for a singleton and $d$ for a triple. Then $r+v>y\ge a-1$, so $r+v\ge a$. The same run centered at the left endpoint exists since the two grid letters agree and their immediate neighbors are zeros. It fits since $r+u\le2d-1\le x$ and it reaches the first mark. Reflect for the second line. This proves Theorem 1.

In particular the baseline triples $(a,b,L)$ and their reflections mentioned in the finite lemma really work on the longest word. The end and middle samples have opposite letters at every smaller scale, and the zero among them lies in a zero triple with room for all paddings. The three middle choices are interchangeable for all listed triples. At any finer scale they are even grid points carrying the same letter. A zero handles every finer test there and a one cannot hit any such test.

## 2. From profiles to signed differences

Write $[p,q]$ for the indicator of $x\ge p,y\ge q$. Its local mixed difference is a single positive unit at $(p,q)$ if both coordinates are positive. The union of two incomparable thresholds $(p,q),(r,s)$ with $p<r$ and $q>s$ is

$$
[p,q]+[r,s]-[r,q].
$$

A one-variable profile contributes zero to both differences. This proves additivity in rows 1 and 3. In row 4 each listed triple gives precisely one negative unit at $(4h-1-a,4h-1-z)$, and the coordinates recover the triple. Summation gives the sign of $C$.

In row 2 the positive units all lie on $x+y=M$. A negative unit comes from the intersection of two distinct thresholds, strictly above that line. Its coordinates are $(2h-1-a,2h-1-z)$, so there is only one possible pair of outer marks. The three interchangeable middle marks account for multiplicity three. At every interior point $(p,q)$ of the line there are at least six positive units. Use the three baseline triples with $a=q+1,z=0$ and the three with $a=0,z=p+1$.

For the sign of $C$ below the line the sum of local differences is zero. On or above it with $x,y>0$ the rectangle from the origin contains some interior point of the line. The six baseline profiles there each contribute one to $C$. The only way for a profile to contribute negatively is to work already at both $(x,0)$ and $(0,y)$ while failing at $(0,0)$. This requires $a=z=1$, so there are at most three losses. This proves Theorem 2.

## 3. Counting profiles that depend on both ends

### The corner calculation

For $k\ge1$ put $C_i^*=C_i(M,M)$. The exact values are

$$
\begin{aligned}
C_2^*&=(3k+12-\epsilon)h-11-(12-6\epsilon)g,\\
6C_4^*&=-(12k+12+4\epsilon)h-5-3\epsilon+(30+6\epsilon)g .
\end{aligned}
$$

To verify them write $C_i^*=N(M,M)+N(0,0)-2N(M,0)$, using reflection. The first two terms are in the [maximal-flank](triples.md) and [core](flanks.md) formulas. For the third, use the [cell transition](flanks.md#the-finite-description-of-a-mark) with $x=M,y=0$. At each spacing $d\ge8$ the ordered cuts are

$$
0,1,2,d/2,d/2+1,d.
$$

On the left, $x\equiv-2\bmod d$ and all finer tests have sufficient room. On the right there is no extension. Thus the top cell ranks are independent of $h\ge8$, and all transitions down to spacing eight agree after renaming by rank. In detail the half-grid and the first two residues retain their order, all distances to the core are capped at four as before, and the only padding comparisons needed on the left are with zero, $d/2$ and $d-1$. The last three steps from eight to one are fixed.

The function `corner_proof` starts at the four top vectors for spacing eight. It uses the transition from sixteen to eight to generate the reachable states and a terminal column $E$ for the remaining three steps. On all 5,327 states the transition matrix $T$ satisfies

$$
(T^2-2I)(T-2I)^3(T-I)^2(T+I)(T+2I)E=0.
$$

This gives a ninth-order recurrence starting at $k=3$. The known extrema and the proposed corner values satisfy the same recurrence. Checking the first nine values there and the smaller cases suffices. The code checks through $k=12$. The formulas above start at $k=1$.

### Why the row 2 corner needs a correction

Every row 4 profile depending on both ends contributes $-1$ to the corner. Thus $J_4=-C_4^*$. In row 2 a single threshold strictly inside the diagonal contributes one, and an endpoint threshold depends on only one variable. For two thresholds there are three possibilities.

| Distances | Corner contribution | Contribution to $J_2$ |
|---|---:|---:|
| $a,z>1$ | 1 | 1 |
| Exactly one of $a,z$ equals 1 | 0 | 1 |
| $a=z=1$ | −1 | 1 |

Let $G_k$ count $z\in[1,h]$ for which $(1,4h,16h-z)$ works on the longest word. The table counts a missing unit per distance equal to one. By reflection and the three choices of middle mark,

$$
J_2=C_2^*+6G_k.
$$

We claim $G_k=g-1$ for even $k$, and $G_k=3g-1$ for odd $k$. This cancels the entire term of order $\sqrt h$ in $J_2$.

### A binary description of the edge triples

For $k=1$ both values $z=1,2$ work. Assume $k\ge2$. The finite top test admits every $z$ in the indicated range. At a finer spacing $d=h/2^j$, $1\le j\le k$, the middle sample has index $12\cdot2^j$ and the endpoints have indices $8\cdot2^j,24\cdot2^j$. When $j$ is even the middle mark covers all the required tests. When $j$ is odd both endpoint samples are zeros and the first mark, one position after the left sample, covers the zero triple. At $d=1$ this suffices.

Suppose $j$ is odd and $d\ge4$. For the singleton zero, the first mark handles the test with right padding $d/2$. Only the last mark can handle the one with left padding $d/2$. Its next sample, including the mark itself if aligned, has index $24\cdot2^j-\lfloor z/d\rfloor$. Thus we need

* $z\bmod d\le d/2$, and
* $t=\lfloor z/d\rfloor$ is zero or its exponent of two is even.

The second condition uses $D[i]=v_2(i)\bmod 2$ and $t\le2^j$. At $d=2$ with odd $j$, the singleton is unpadded, so require $z$ even and the same condition on $t$. Taking $j=1$ already excludes $z=h$.

Write $d=2^\ell$. For every tested spacing with $j\ge3$, bit $\ell+1$ of $z$ must vanish, counting from bit zero. If it were set, the remainder condition at spacing $4d$ would force all lower bits to vanish. Then $t$ would have exponent one, a contradiction. Conversely these forced zero bits ensure that every nonzero $t$ has even exponent, since among the bits from $\ell$ upward only every other bit can be set. They also give the remainder tests except at the smallest tested spacing.

* For even $k$ the last test is at two. Bit zero must also vanish. The freely chosen bits are $1,3,\ldots,k-1$.
* For odd $k$ the last singleton test is at four. The low two bits can be `00`, `01` or `10`, with bits $2,4,\ldots,k-1$ free.

Exclude the all-zero choice. This proves the claimed $G_k$ and Theorem 3.

## Checks and priority

Run from the root with Lean 4.19 and Python 3.11 or later.

```sh
lean -t0 -DwarningAsError=true PeriodDoubling/Interaction.lean
python3 -B PeriodDoubling/interaction.py --extended
```

The [Lean file](Interaction.lean) verifies algebraic and boundary lemmas. They include additivity given one-variable profiles, the local mixed differences for two thresholds, the six-witness positivity argument given at most three losses, and the inequality transferring a lost boundary hit. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The profile classification, the recurrence and the edge count use the mathematical arguments above and the finite Python checks. These are computer-assisted proofs with partial formalization.

The extended run independently enumerates the actual triples in 1,136 distinct factors through $h=8$, checks their membership throughout the square, and checks every local difference. It compares with a second implementation using position signatures through $h=4$, tests the two-sided and binary counts directly on the longest words through $h=32$, and makes 48 comparisons with the earlier arbitrary-flank algorithm.

[Schaeffer and Shallit](https://arxiv.org/abs/2012.06840) and [Banbara et al.](https://arxiv.org/abs/2602.16152v3) treat period-doubling prefixes and complete iterates. [Work on Thue–Morse certificates](https://arxiv.org/abs/2610.10950) also uses coverage sets. Here the question is how the same three positions behave under two independent extensions of an internal factor. The [research log](../research/log/2026-12-30.md) records the priority search and its limitations. The results are research drafts.
