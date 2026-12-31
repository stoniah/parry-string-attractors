# Fresh check of the proposed odd-alphabet second term

For fixed $q\ge2$ write $N=n+1$ and $B=N^{q-1}\log^2 N/(q-1)!$. I get
$$
 T_{2q+1}(n)=\binom{n-2q-2}{q}+
 B\begin{cases}
 1+\sigma_{-1}(N)/\zeta(2)&q=2,\\
 q^2/2&q\ge3
 \end{cases}
 +o(B).
$$
Here the remainder is absolute even on highly composite $N$. The following check assumes the canonical grammar bijection (linear.md 57–65, shapes.md 23–29) and uses the path expansion and divisor bound (counting.md 36–48). It does not rely on any shape count computed by the implementation. This is a hand proof, with no Lean or priority claim.

## Shape classification

Write $t,a,w$ for the multiplier count, addition count and multiplier width under reachability. Retain one parent per nonroot vertex. Every incomparable set occupies disjoint subtrees and the tree has at most $a+1$ leaves. Thus $w\le\min(t,2q+2-t)$. Shapes with $t=0$ are bounded in length. For $0<w<q$, partition into $w$ chains by Dilworth. Each chain product is at most $N$ since the chain lies on a path. A largest variable is $\gg_q N^{1/t}$ by the bounded number of paths. Designate it in at most $t$ ways. The remaining product on its chain is $O_q(N^{1-1/t})$. Choosing all remaining chain products, factoring them and solving for that variable costs $O_{q,\epsilon}(N^{w-1/t+\epsilon})$, a power saving for small enough $\epsilon$.

When $w=a+1$, take a maximum antichain $x_1,\ldots,x_w$. Every addition has both arcs retained. Each leaf descends from a unique $x_i$, and no $x_i$ has a branching descendant in the tree. Every omitted arc therefore starts at a multiplier leaf below some $x_i$ (allow equality). Its target cannot reach an antichain member, by incomparability or acyclicity. In particular it cannot reach an addition, since each addition has antichain descendants in the tree. Thus restoring omitted arcs only extends terminal chains without further branching. The full expansion has precisely $w$ terms, each with a distinct $x_i$ and coefficient one. This argument covers shared suffixes.

For $w=q+1$, $t=q+1$ and the terms are exactly the antichain variables. The addition tree is the unique right comb by the canonical condition. Ordered compositions with parts at least three give the displayed binomial. For $w=q$, $t=q$ gives $O(N^{q-1})$ by monotonicity. For $t=q+1$ the extra variable $z$ is comparable with an $x_i$, so $zx_i\le N$. Sum $O(N\log N)$ choices for this pair and solve uniquely for another antichain member after choosing the remaining $q-2$. No assumption of unit coefficients is needed here.

For $w=q$, $t=q+2$ one has saturation $w=a+1$. Thus
$$
 N=\sum_i x_i y^{[i\in I]}z^{[i\in J]}
$$
for nonempty $I,J$. If each is a singleton, each extra variable is on only one path. No rule is shared, since a shared rule would have a multiplier on multiple paths. A multiplier lying above any addition would likewise be on at least two paths. This leaves a right comb with either a triple chain on one of $q$ arms or double chains on two of $\binom q2$ arms. Variables are the actual vertices in order, and neither choosing the antichain nor swapping its auxiliary names creates additional shapes.

## All nonsingleton cases

Assume $r=|I|,s=|J|$ with $r+s\ge3$. If an unscaled variable exists solve for it, giving $O(N^{q-1}\sum_{y,z\le N}y^{-r}z^{-s})=O(N^{q-1}\log N)$. If $I$ covers all arms and $J$ is proper, take $y\mid N$ and solve for an arm outside $J$. The bound is $O(N^{q-1}\sigma_{-1}(N)\log N)$. If both cover all arms use $yz\mid N$ for the bound $O(N^{q-1}\sigma_{-1}(N)^2)$. The symmetric cases follow by swapping $y,z$.

Otherwise reserve a $y$-only arm and a $z$-only arm. For fixed remaining variables the lattice spacing of solutions permits at most $1+N\gcd(y,z)/(yz)$ pairs. The other arms give at most $N^{q-2}/(y^{r-1}z^{s-1})$ choices. The unit contribution sums to $O(N^{q-1}\log N)$ since at least one exponent is positive. For the other contribution group by $d=\gcd(y,z)$ to get
$$
 \sum_{y,z\le N}\frac{\gcd(y,z)}{y^r z^s}
 \le \sum_{d\le N}d^{1-r-s}
 \left(\sum_{u\le N}u^{-r}\right)\left(\sum_{v\le N}v^{-s}\right)=O(\log N).
$$
The following bound ensures every discarded term is $o(B)$.

## Elementary uniform divisor estimate

Put $L=\log\log N$, $\eta=1/L$ for sufficiently large $N$. Then
$$
 \sum_{g\mid N}g^{-1+\eta}\le\prod_{p\mid N}(1-p^{-1+\eta})^{-1}=\exp(O(L)).
$$
For primes up to $\log N$, sum $e/p$ using the harmonic bound. Above that range each $p^{-1+\eta}\le e/\log N$ and there are at most $\log_2N$ such primes. Consequently $g>\exp(L^3)$ contributes $o(1)$ to $\sum_{g\mid N}(1+\log g)^2/g$, using the factor $\exp(-L^2)$ even after multiplying by $(1+\log N)^2$. Below the cutoff harmonic summation gives $\sigma_{-1}(N)=O(L^3)$ and $\sum_{g\mid N}(1+\log g)/g=O(L^6)$. In particular shifts in the squared logarithm below cost $o(\log^2 N)$.

## Singleton contributions

Let $A_j(X)$ count ordered products of $j$ factors at least three with product at most $X$. Direct summation gives $A_2(X)=X\log X+O(X)$ and $A_3(X)=X\log^2 X/2+O(X\log(2X))$ for $X\ge1$. For the latter sum $A_2(X/u)$ over $3\le u\le X$, comparing $\log(X/u)/u$ to its integral. For two products the count with sum at most $X$ is
$$
 \int_0^X A_2(X-t)\,dA_2(t)=\tfrac12 X^2\log^2 X+O(X^2\log(2X)).
$$
Indeed uniformly for $0\le t\le X$, $A_2(t)=t\log X+O(X)$ by boundedness of $u\log u$ on $[0,1]$. Substitute this for $A_2(X-t)$, then integrate by parts for the remaining linear weight.

An exact equation with one extra unscaled part at least three replaces $X$ by $N-3$ in the cumulative count. Every further such part sums the count over a shifted interval, replacing $X^j\log^2 X$ by $X^{j+1}\log^2 X/(j+1)+O_j(X^{j+1}\log(2X))$ by integral comparison. Thus each triple arm gives $B/2+o(B)$ and, for $q\ge3$, each pair of double arms gives $B+o(B)$.

## Exceptional pair of double arms at $q=2$

For $ab+cd=N$, restoring coordinates one or two costs $O(N\log N)$ by fixing one such coordinate, choosing the opposite product at most $N$, and solving for its partner. For all positive coordinates, orient each pair with its lesser factor first and multiply by four. Squares introduce $O_\epsilon(N^{1/2+\epsilon})$ error by the divisor bound. For fixed smaller factors $u,v\le R=\sqrt N$ the first product lies in $[u^2,N-v^2]$ and is $0\bmod u$, $N\bmod v$. This is feasible modulo the lcm iff $g=\gcd(u,v)$ divides $N$. The interval count is $(N-u^2-v^2)_+g/(uv)+O(1)$. The summed rounding error is $O(N)$. Replacing the positive part by $N$ costs
$$
 O\left(\sum_{g\mid N,\,g\le R}g\sum_{i,j\le R/g}(i/j+j/i)\right)
 =O(N\log N\,\sigma_{-1}(N)).
$$
The remaining sum is $4N\sum_{g\mid N,\,g\le R}C(R/g)/g$, where
$$
 C(X)=\sum_{i,j\le X,\,(i,j)=1}\frac1{ij}
 =\sum_{d\le X}\frac{\mu(d)}{d^2}H_{\lfloor X/d\rfloor}^2
 =\frac{\log^2 X}{\zeta(2)}+O(1+\log X).
$$
Here $H_m$ is the harmonic sum and $\sum_d(1+\log d)^2/d^2$ converges. Replacing $\log^2(R/g)$ by $\log^2 R$ and including divisors above $R$ costs $O(N\log N\sum_{g\mid N}(1+\log g)/g)=o(N\log^2 N)$, by the uniform estimate. Since $4\log^2 R=\log^2 N$, the contribution is $N\log^2 N\,\sigma_{-1}(N)/\zeta(2)+o(N\log^2 N)$.

The strongest potential objection was the last replacement on highly composite lengths. A relative asymptotic there would be insufficient for the requested absolute remainder. The weighted divisor bound settles that issue. The combinatorial coefficients follow from $q/2+\binom q2=q^2/2$ for $q\ge3$, with the exceptional contribution above for $q=2$.
