# Secondary terms for universal attractor counts

31 December 2026 · Research draft · [Leading terms](counting.md) · [Shape bijection](shapes.md) · [Checks](shape_check.py)

Let $T_k(n)$ count length-$n$ words on exactly $k$ letters up to bijective renaming, for which **every** choice of one occurrence of each letter is a string attractor. In other words, each choice must meet some copy of every nonempty factor. Put $N=n+1$, $F_q=N^{q-1}/(q-1)!$, $H_j=\sum_{i=1}^j 1/i$ and $\sigma_s(N)=\sum_{d\mid N}d^s$. All logarithms are natural. The alphabet size is fixed.

## Results

**Even alphabets.** For $q\ge2$,

$$
T_{2q}(n)=F_q\left(q\log N+B_q+2\sigma_{1-q}(N)\right)+O_q(N^{q-3/2}),
$$

where $\gamma$ is Euler's constant and

$$
\begin{aligned}
B_q={}&q-1+\frac{q+\binom{q+1}{2}}{2}+q(2\gamma-3-H_{q-1})\\
&+\sum_{r=2}^{q-1}
\left(\frac{\binom{q-r+1}{2}}{2^r}
+\left(\binom qr+q-r+1\right)(\zeta(r)-1)\right).
\end{aligned}
$$

The [four-letter formula](shapes.md) is $q=2$. For $q\ge3$, $T_{2q}(n)/F_q-q\log N$ has lower and upper limits $B_q+2$ and $B_q+2\zeta(q-1)$, by taking $N$ prime and factorial respectively. Thus arithmetic fluctuations survive at every even alphabet size here, but remain bounded from six letters onward.

**Odd alphabets.** For $q\ge2$,

$$
T_{2q+1}(n)=\binom{n-2q-2}{q}
+ F_q\log^2 N\left(C_q(N)+o(1)\right),
\qquad C_q(N)=
\begin{cases}
1+\sigma_{-1}(N)/\zeta(2)&q=2,\\
q^2/2&q\ge3.
\end{cases}
$$

In particular the error in the parentheses tends to zero **absolutely**, even for five letters along highly composite lengths. The exceptional term occurs because two independent products must then add to exactly $N$. Starting at seven letters there is at least one free summand to average this constraint.

## From shapes to equations

Use the [normal ordered grammar](linear.md#a-unique-description-up-to-renaming). Each reachable rule introduces a distinct letter. Its adjusted length is a sum of two inputs for an addition or an input times a variable $x\ge3$ for a multiplication. The empty input has adjusted length one. No addition may have a left input that is itself an addition with just one incoming reference. Hence an addition tree with single-use internal vertices is a right comb, meaning all internal children are on the right. The order of the leaves matters.

Let $a,t$ be the numbers of additions and multiplications. A shape with variables assigned gives one word up to renaming. Conversely a qualifying word determines its shape and all variable values. The [Lean reconstruction lemma](Ranked.lean) verifies uniqueness for unfolded trees **given** the common strict rank condition. Deducing that condition and recovering sharing use the hand argument in the normal-form proof.

Expand along paths from the root to empty inputs. The result is a sum of square-free monomials with positive coefficients. Order multipliers by reachability. Write $w$ for the width, the maximum size of a set of pairwise incomparable multipliers. Keep one incoming reference per nonroot vertex. In this spanning tree an antichain needs disjoint descendant leaves, so

$$
w\le\min(t,a+1).
$$

We use two bounds. The [fixed-shape estimate](counting.md#an-upper-bound-for-any-fixed-arrangement-of-rules) gives $O_{k,\epsilon}(N^{\min(t-1,a)+\epsilon})$ assignments when $t>0$. Also, for each fixed shape with $w<q$ the count is $o(N^{q-1})$. Indeed by [Dilworth's theorem, Theorem 1.1](https://mathweb.ucsd.edu/~asuk/dilworth.pdf#page=2) partition the multipliers into $w$ chains. Each chain product is at most $N$ since its vertices lie along one path. A largest variable has size at least a constant times $N^{1/t}$ because the number of paths is bounded for fixed $k$. Designate it, choose all other variables, then solve uniquely for it by strict increase. The remaining product in its chain is $O_k(N^{1-1/t})$. The elementary divisor bound for ordered factorizations gives $O_{k,\epsilon}(N^{w-1/t+\epsilon})$ choices. Take $\epsilon<1/t$. Without multipliers there is only one possible length per shape.

**Saturated width.** When $w=a+1$, fix an antichain $x_1,\ldots,x_w$. Every addition has both slots retained in the tree. Each of the $w$ leaves descends from a different $x_i$, so all branching is above the antichain. An omitted reference must leave a multiplier at a tree leaf. Its target cannot reach an antichain vertex, by acyclicity and incomparability. In particular it cannot reach any addition, since each addition has antichain descendants in the tree. Restoring those references can only extend or share terminal chains. The polynomial has exactly $w$ terms, each containing exactly one $x_i$ with coefficient one.

## Even case

Assume $q\ge3$. The four-letter case follows by substituting $q=2$ into the constant and using [the exact table](shapes.md#deriving-the-refinement). For $t\le q-1$ fix all but one variable. For $t\ge q+2$ apply the fixed-shape bound. Both give $O_{q,\epsilon}(N^{q-2+\epsilon})$.

At $t=q$ any comparable pair has the same bound after fixing the other variables. Indeed a bilinear equation $Dxy+Ax+By+C=N$ with $D>0$ has $(Dx+B)(Dy+A)=D(N-C)+AB$, a positive integer of polynomial size on any solution. At $t=q+1$ a disjoint pair of comparable pairs can be handled by choosing one pair in $O(N\log N)$ ways and solving for the other by the same argument. A triangle means a chain of three with product at most $N$. Choose it in $O(N\log^2 N)$ ways, then determine one outside variable after fixing the others. Both costs are $O_{q,\epsilon}(N^{q-2+\epsilon})$. A nonempty simple graph with neither a triangle nor disjoint edges is a star plus isolated vertices. The comparability graph is nonempty at $t=q+1$ by the width bound.

### All remaining shapes

In the table $X=\sum_{i=1}^q x_i$ and $X_r=\sum_{i=1}^r x_i$ after permuting variables. Counts refer to ordered shapes. Variable assignments are still ordered.

| Multipliers | Polynomial | Range | Multiplicity |
| --- | --- | --- | --- |
| $q$ | $1+X$ | | $q+1$ |
| $q$ | $X+X_r$ | $1\le r\le q$ | $L_r=\binom qr+\binom{q-r+2}{2}$ |
| $q+1$ | $X+(z-1)X_1$ | | $q$ |
| $q+1$ | $X+(z-1)X_r$ | $2\le r\le q$ | $M_r=\binom qr+q-r+1$ |

For $q$ incomparable multipliers let $u$ count additions reached before any multiplication. Their $2u$ slots must cover $u-1$ upper additions and all $q$ multipliers. Thus $u\ge q-1$. If $u=q-1$, one lower addition with both slots empty is shared by a nonempty subset of $r$ multiplier inputs. The upper tree is a right comb. This gives $\binom qr$ possibilities. If $u=q$, the one extra slot is empty or duplicates a reference. An empty leaf has $q+1$ possible positions. Otherwise take the subtree rooted at the twice-referenced vertex, containing $r$ multiplier leaves. Its interior and the outer skeleton are both right combs. The two references occupy any two of $q-r+2$ outer leaves, since the shared root may be a left child. This includes $r=1$ when the shared vertex is a multiplier.

For a star, delete its central multiplier $z$, redirecting every reference to its input, including a possible root reference. The remaining $q$ incomparable multipliers and $q-1$ additions force a full tree with no sharing. The spliced tree need not be normalized. If $z$ is above $r$ multipliers it has a single parent or is the root. The inner and outer addition trees in the **original** shape are right combs, giving $q-r+1$ positions for the special subtree. If below $r$ multipliers it has empty input and a choice of $\binom qr$ parents. Both directions at once are impossible by transitivity. For a single edge either designation of its center describes the same chain, giving just $q$ shapes.

### Evaluating the table

For $1\le r<q$, fix $2\le z\le N$ in $zX_r+X-X_r=N$ and solve for an unweighted variable. The number of choices is

$$
F_q/z^r+O_q(N^{q-2}/z^{r-1}).
$$

To see this shift all coordinates down by three. In the $q-1$ remaining coordinates use boxes of widths $z$ in the scaled directions and one in the others. The union of feasible boxes lies between simplices of radii $N-3(rz+q-r)$ and that quantity plus $rz+q-r-1$, with negative radii clamped to zero. Divide the volumes by $z^r$. This proves the uniform error. The $1+X$ terms give $F_q+O_q(N^{q-2})$ each.

For $2\le r<q$, summing over $z\ge3$ and adding the linear terms at $z=2$ gives the normalized contribution

$$
M_r(\zeta(r)-1)+(L_r-M_r)2^{-r}
$$

up to an unnormalized error $O_q(N^{q-2}\log N)$ including the tail. For $r=q$, $L_q=M_q=2$. Together these give exactly two copies per divisor $z\ge2$ of $N$. Counting compositions of $N/z$ into $q$ parts at least three gives $2F_q(\sigma_{1-q}(N)-1)+O_q(N^{q-2}\log N)$. This is where the parity correction cancels.

At $r=1$, the linear term contributes $L_1 F_q/2+O_q(N^{q-2})$. For a product of two variables let $A(u)$ count ordered pairs with both entries at least three and product at most $u$. By the [Dirichlet hyperbola estimate](https://encyclopediaofmath.org/wiki/Divisor_problems), removing entries one and two in either coordinate costs $3u+O(1)$ and gives

$$
A(u)=u(\log u+2\gamma-4)+O(\sqrt u).
$$

The remaining $q-1$ parts contribute $(N-u)^{q-2}/(q-2)!+O_q((1+N-u)^{q-3})$ at product $u\le N$. Sum against $dA(u)$. The composition error totals $O_q(N^{q-2}\log N)$. By integration by parts the square-root error contributes $O_q(N^{q-3/2})$. The smooth density is $\log u+2\gamma-3$. The average of $\log(u/N)$ under the main weight is $-H_{q-1}$, by integrating the power series for $\log(1-v)$ at $v=1-u/N$. Hence each copy gives $F_q(\log N+2\gamma-3-H_{q-1})$ to the stated precision. Combining the four rows gives $B_q$.

## Odd case

Here $a+t=2q+1$ and $w\le q+1$. Width $q+1$ forces $t=q+1$ and saturation. There is a right comb with $q+1$ independent variable leaves. Compositions of $N$ into $q+1$ parts at least three yield exactly $\binom{n-2q-2}{q}$ for large $n$.

At width $q$, $t=q$ gives $O_q(N^{q-1})$. When $t=q+1$ at least one pair is comparable. Choose that pair in $O(N\log N)$ ways and solve for one other variable after fixing the rest. This costs $O_q(N^{q-1}\log N)$. Thus the second term comes from $t=q+2$, $a=q-1$, again saturated. With the two remaining variables $y,z$, the equation is

$$
N=\sum_{i=1}^{q}x_i y^{[i\in I]}z^{[i\in J]}
$$

for nonempty subsets $I,J$ of the $q$ paths. If both are singletons, no rule is shared, since a shared rule and every multiplier below it would lie on multiple paths. A multiplier above an addition would likewise be on more than one path. Thus the shape is a right comb with one chain of three multipliers among the $q$ leaves, or chains of two at two chosen leaves. This gives $q$ and $\binom q2$ shapes respectively. The choice of a particular antichain is only for the proof, with no extra multiplicity.

### Discarding all other supports

Write $r=|I|,s=|J|$ and suppose $r+s\ge3$. The target error is $o(F_q\log^2 N)$. We will use the estimates

$$
\sigma_{-1}(N)=O((\log N)^{1/3}),\qquad
\sum_{d\mid N}\frac{1+\log d}{d}=O((\log N)^{1/3}(1+\log\log N)^2).
$$

For an elementary proof, order the distinct primes dividing $N$ as $p_1<\cdots<p_m$. There are at most $\log_2 N$ of them. Since all except possibly 2 and 3 lie in two residue classes modulo six, $p_i\ge3i-O(1)$. The logarithm of the product of $(1-1/p_i)^{-1}$ is at most $\frac13\log(m+1)+O(1)$. This product bounds the first sum. Weighting each geometric series in turn by exponent times $\log p_i$ shows that the second sum is bounded by the same product times $1+\sum_i \log p_i/(p_i-1)$. The latter factor is $O(1+\log^2(m+1))$ by monotonicity of $\log x/(x-1)$.

* If any $x_i$ is unscaled, solve for it. For fixed $y,z$ the other variables have at most $N^{q-1}/(y^r z^s)$ choices. Summation gives $O_q(N^{q-1}\log N)$.
* If $I$ is full but $J$ is proper, take $y\mid N$, divide by $y$ and solve for a variable outside $J$. Summing gives $O_q(N^{q-1}\sigma_{-1}(N)\log N)$. For both supports full, $yz\mid N$ and the estimate is $O_q(N^{q-1}\sigma_{-1}(N)^2)$. Exchange $y,z$ if necessary.
* Otherwise the union is full and neither set is full. Reserve a $y$-only and a $z$-only variable. The remaining $q-2$ have at most $N^{q-2}/(y^{r-1}z^{s-1})$ choices. For the reserved pair there are at most $1+N\gcd(y,z)/(yz)$ solutions by the spacing of integer solutions on a line. The unit term sums to $O_q(N^{q-1}\log N)$ since at least one of $r-1,s-1$ is positive. For the other term, group by $d=\gcd(y,z)$. Dropping coprimality after division gives
$$
\sum_{y,z\le N}\frac{\gcd(y,z)}{y^r z^s}
\le\sum_{d\le N}d^{1-r-s}
\left(\sum_{i\le N}i^{-r}\right)
\left(\sum_{j\le N}j^{-s}\right)=O(\log N).
$$

These bounds all meet the target. For a different uniform estimate see the [independent derivation](../Audit2026/sh-odd.md).

### Single-path products

Let $A_j(X)$ count ordered products of $j$ integers at least three with product at most $X$. We have $A_2(X)=X\log X+O(X)$ and $A_3(X)=X\log^2 X/2+O(X\log(2X))$ for $X\ge1$. For the latter, sum $A_2(X/u)$ over $3\le u\le X$ and compare $\log(X/u)/u$ with its integral. For two products, the cumulative count with sum at most $X$ is

$$
\int_0^X A_2(X-t)\,dA_2(t)=\frac{X^2\log^2 X}{2}+O(X^2\log(2X)).
$$

Indeed $A_2(v)=v\log X+O(X)$ uniformly over $0\le v\le X$. Substitute this for $A_2(X-t)$, then integrate the linear weight by parts.

To count exact sums with one more variable at least three, use these cumulative counts at $N-3$. Each further free variable sums the preceding function over a shifted interval. Integral comparison takes a main term $X^j\log^2 X$ to $X^{j+1}\log^2 X/(j+1)$ up to $O_j(X^{j+1}\log(2X))$. Thus each triple chain gives $F_q\log^2 N/2$ at the required precision. When $q\ge3$, each pair of double chains gives $F_q\log^2 N$. Together the normalized coefficient is $q/2+\binom q2=q^2/2$.

### Why five letters are exceptional

At $q=2$ the two double chains have no unscaled variable left. The equation $ab+cd=N$ is the classical [sum of two products problem, Estermann 1930](https://doi.org/10.1112/plms/s2-31.1.123). Here is a direct estimate to track the absolute error for this application.

Allowing coordinates one and two costs $O(N\log N)$ solutions. Fix such a coordinate, choose the other product and solve for its partner. For all positive coordinates orient each pair with its lesser factor first and multiply by four. Squares cost $O_\epsilon(N^{1/2+\epsilon})$ by the divisor bound. For fixed lesser factors $u,v\le R=\sqrt N$ the first product must be in $[u^2,N-v^2]$, congruent to zero modulo $u$ and to $N$ modulo $v$. With $g=\gcd(u,v)$ the congruences are consistent exactly for $g\mid N$. The interval count then differs from $(N-u^2-v^2)_+g/(uv)$ by $O(1)$.

The summed rounding error is $O(N)$. Replacing the positive part by $N$ costs

$$
O\left(\sum_{g\mid N,\,g\le R}g\sum_{i,j\le R/g}(i/j+j/i)\right)
=O(N\log N\,\sigma_{-1}(N)).
$$

The main sum becomes $4N\sum_{g\mid N,\,g\le R}C(R/g)/g$, where by Möbius inversion

$$
C(X)=\sum_{\substack{i,j\le X\\\gcd(i,j)=1}}\frac1{ij}
=\sum_{d\le X}\frac{\mu(d)}{d^2}H_{\lfloor X/d\rfloor}^2
=\frac{\log^2 X}{\zeta(2)}+O(1+\log X).
$$

The last estimate uses absolute convergence of $\sum_d(1+\log d)^2/d^2$. Replacing $\log^2(R/g)$ by $\log^2 R$ and including divisors above $R$ costs at most a constant times $N\log N\sum_{g\mid N}(1+\log g)/g$, which is $o(N\log^2 N)$ by the earlier estimates. Using $4\log^2 R=\log^2 N$ proves the exceptional contribution. The two triple-chain shapes supply the other unit in $C_2(N)$.

## Evidence and scope

The [independent even review](../Audit2026/sh-even.md) checks the linear and star multiplicities and the boundary divisor. The [odd review](../Audit2026/sh-odd.md) gives a separate upper bound for the weighted tail. Run `python3 -B Transversals/shape_check.py --extended` to check the relevant shape families up to eight letters. The checks concern the finite classification. All asymptotic estimates are hand arguments.

The originality question concerns the way a specific word class selects these multiplicities. Hyperbola estimates, additive divisor sums, the width decomposition and source counting are existing tools. See the [audit](../Audit2026/counts.md) and [priority search](../Audit2026/sh-priority.md). No claim of global priority or uniformity in growing alphabet size is made.
