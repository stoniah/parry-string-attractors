# When three exceptional letters need four forward BBWT calls

Research draft, 30 December 2026. [All-length verifier](four_steps.py) · [Direct finite computation](four_finite.py) · [Earlier gap lemma](three-exceptions.md) · [Research log](../../research/log/2026-12-30.md)

> **Follow-up.** The [sharp bound](sharp.md) reduces the three remaining estimates of five to four and proves that the family in Theorem 1 attains the maximum for every multiplicity.

Count forward applications of the bijective Burrows–Wheeler transform $B$. Any cyclic rotation is free, including before the first and after the last application. We take the maximum shortest distance over **ordered pairs** of rotation classes of the given content. No inverse moves are allowed.

## Results

**Theorem 1.** Let $a<b<c<d$ and let $D(k)$ be this diameter for anagrams of $a b^k c d$, with $k\ge1$. Then

$$
D(k)=\begin{cases}
2 & k=1,\\
3 & 2\le k\le20\ \text{or}\ k\in\{23,24\},\\
4 & k\in\{21,22\}\ \text{or}\ k\ge25.
\end{cases}
$$

In particular the diameter can decrease as the multiplicity increases. At $k=21$ exactly one of the $506^2$ ordered pairs needs four calls.

**Theorem 2.** For $k\ge1$ copies of any letter $p$ together with three other letters different from $p$, which may coincide with each other, **five** calls always suffice. **Four** suffice in nine of the twelve order types, including every case with exceptions on both sides of $p$. Four is sharp over that last group. The [subsequent proof](sharp.md) rules out five in the remaining types.

Each row uses consecutive letter ranks. The exceptions in column two specify a multiset. The proof checks every ordering of its letters.

| $p$ | Exceptions | Upper bound | Method |
|---|---|---:|---|
| a | bbb | 4 | Universal centers |
| b | aaa | 4 | Universal centers |
| a | bbc | 4 | Universal centers with an extra center for $k\ge14$ |
| b | aac | 4 | Rectangles |
| c | aab | 4 | Universal centers |
| a | bcc | 4 | Universal centers |
| b | acc | 4 | Rectangles |
| c | abb | 5 | Boundary and rectangles |
| a | bcd | 5 | Boundary and rectangles |
| b | acd | 4 | Rectangles |
| c | abd | 4 | Rectangles |
| d | abc | 5 | Boundary and rectangles |

## The first obstruction

Write $(s, (x,y,z))$ for three exceptional letters in circular order $s$, followed respectively by $x,y,z$ copies of $p$. For example $(acd,(8,6,7))$ denotes $a b^8 c b^6 d b^7$. With $p=b$, a path realizing the first distance of four is

| Left rotation before $B$ | Exceptional order after normalizing to start at $a$ | Gaps |
|---:|---|---|
| start | acd | 8, 6, 7 |
| 0 | acd | 2, 19, 0 |
| 0 | adc | 5, 0, 16 |
| 11 | adc | 4, 4, 13 |
| 7 | acd | 0, 8, 13 |

The [finite check](four_finite.py) constructs all $2\binom{k+2}{2}$ classes, using the unique $a$ to choose the starting point. For each vertex $v$ it computes the closed outgoing neighborhood $N(v)$ by applying the [least-suffix reference transform](../verify.py) at every cut and including $v$ itself. Replacing a table of sets $T(v)$ by $\bigcup_{w\in N(v)} T(w)$ increases its radius by one. Bit sets make the computation small. This checks both the claimed path length and the absence of a shorter path.

The run for $1\le k\le44$ covers 1,167,474 cuts and 41,160,152 ordered pairs. The counts of ordered pairs missed after three calls are zero through 20, followed by

~~~text
 k      21 22 23 24 25 26 27 28 29 30 31 32
 missed  1  1  0  0  3  1  1  1  2  2  3  2

 k      33 34 35 36 37 38 39 40 41 42 43 44
 missed  4  5  3  4  7  7 10  6 12 14 14 12
~~~

This computation proves Theorem 1 through 41 and gives three overlapping checks of the infinite argument below. For an independent check of the witnesses at 42–44, 60–62 and 99–101, the script also inverts every cut of the target and checks each inverse by a forward call. This enumerates possible last steps without using the affine maps.

## All lengths

Use the [affine gap lemma and the construction of the one-call relation](three-exceptions.md#1-why-finitely-many-samples-describe-every-length). For each exceptional order, the universe $U$ consists of nonnegative integer triples of positive sum $k$. Rotate the exceptional sequence to its least cyclic order. When all three letters coincide, include the cyclic aliases of each gap triple. The relation $R$ includes **all cuts**, obtained from permutations and the 149 weak orders of four cut gaps relative to zero. The lemma justifies the interpolation at the origin and unit spacings of each order. The verifier checks that $R$ preserves the total.

Write $F(X)=X\cup R(X)$ and $P(X)=X\cup R^{-1}(X)$, closing under aliases. Thus $P(X)$ collects sources reaching $X$ in at most one forward call. The [verifier](four_steps.py) represents these families by integer sets using [isl](https://libisl.sourceforge.io/user.html).

### Upper bound by covering ordered pairs

A center code such as `adc0*0` specifies the order $adc$ and gaps $(0,k,0)$. A star receives the remaining copies of $p$. If the remainder would be negative the center is absent. At each total there is at most one rotation class for a given code. For example, the eight codes for Theorem 1 are

~~~text
adc0*0  acd0*1  acd11*  adc20*  acd1*0  adc10*  acd00*  adc1*0
~~~

For each such family $H$, a pair in $P^2(H)\times F^2(H)$ of equal total can be joined in at most four calls. The two paths meet at the **same** rotation class because the total fixes the center.

Start with $U\times U$ for every pair of orders, always implicitly requiring equal totals. To remove a covered rectangle $I\times O$ from $X\times Y$, keep

$$
((X\setminus I)\times Y)\ \cup\ (X\times(Y\setminus O)).
$$

Discard products whose two sets of possible totals are disjoint. The finite lists in the verifier leave no products. In the three rows marked boundary we first check $U\subseteq P(E)$, where $E$ has a zero gap. We then start with $E\times U$, restricting the first call from $E$ to sources in $E$. This costs at most one extra call.

For the universal-center rows, there is only one canonical exceptional order. We check that every listed center reaches all targets of its total in at most two calls. For $p=a$ with exceptions $bbc$, an additional center `bbc1*1` is used only at totals at least 14, where the same property is checked. We then check that every source reaches some eligible center within two calls by taking preimages of their union. This avoids computing separate incoming sets for each center.

In these coverage checks the procedure can omit expensive parts of a covering set. Such omissions only enlarge the remainder. Each successful check requires an empty remainder.

### Lower bound from multiplicity 42 onward

The [parity theorem](parity.md) now gives a separate hand proof for these pairs, including a four-step path.

Write $k=3m+r$ with $0\le r\le2$. Consider

$$
S_k=(acd,(m-3,m,m+3+r)),\qquad T_k=(adc,(4,0,k-4)).
$$

Let $S,T$ be the unions of the respective classes over these $k$. In gap coordinates $S$ has $y\ge14$, $x=y-3$, $y+3\le z\le y+5$. The target set has $x=4$, $y=0$, $z\ge38$. Both project onto exactly the integers $k\ge42$.

Any path of at most three calls would give a point in $F^2(S)\cap P(T)$ by splitting after at most two calls. The verifier computes these sets in full and checks disjointness for each of the orders $acd$ and $adc$. **No piece is omitted in this test.** This proves the claimed lower bound. Combining it with the upper bound and the finite calculation gives the formula.

## Reproduction and limits

Run from the repository root with assertions enabled, using a Python environment with islpy for the symbolic checks.

~~~sh
python3 -B BBWT/notes/four_finite.py
python3 -m pip install islpy==2026.2.2
python3 -B BBWT/notes/four_steps.py
python3 -B BBWT/notes/four_steps.py --reference
~~~

The two symbolic runs use different factorizations and row comparisons. They share the gap lemma, relation builder and integer-set library. The finite calculation uses the standard library only and is independent of the affine relation. These are computer-assisted proofs without a Lean verification. A separate certificate checker would reduce the dependence on the integer-set engine.

The [original reachability question](https://link.springer.com/article/10.1007/s00224-025-10235-w) and [Zheng's question about polynomial forward length](https://doi.org/10.5281/zenodo.25117531) motivate these sparse cases. The results here concern free rotations and the full directed diameter. [Shen's computations](https://github.com/huberyshen1/bbwt-reachability/blob/1ce64b75276779de5cc824f6cdb5d9a98160c55e/en/manuscript.md) include eccentricities from a fixed vertex with unit shifts. See the [priority search](../../research/log/2026-12-30.md) for overlap and remaining uncertainty. The general forward-only question remains open here.
