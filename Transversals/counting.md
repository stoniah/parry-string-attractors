# Counting words on which every transversal works

30 December 2026 · [Structural theorem](recognition.md) · [Extremal problem](README.md) · [Formulas](transversals.py) · [Tests](check.py)

Let $T_k(n)$ count length-$n$ words on exactly $k$ letters, up to bijective letter renaming, for which **every** choice of one mark per letter is a string attractor. Multiply by $k!$ for a fixed labeled alphabet. This counts words, a different statistic from the number of attractors on a given word. Put $T_k(n)=0$ for $n<k$.

**Theorem.** For fixed $q\ge2$ and $n\to\infty$,

$$
T_{2q-1}(n)\sim\frac{n^{q-1}}{(q-1)!},\qquad
T_{2q}(n)\sim\frac{q\,n^{q-1}\log n}{(q-1)!},
$$

where the logarithm is natural. In particular $T_3(n)\sim n$ and $T_4(n)\sim 2n\log n$. The binary count is the number of positive divisors of $n+1$ for $n\ge3$.

The [secondary terms](secondary.md) refine these estimates for every fixed $k\ge4$. For $k=0$ we count only the empty word, so $T_0(0)=1$.

## Exact small alphabets

Write $\tau(N)$ for the divisor count and $D_j(N)$ for the number of divisors $d$ with $j\le d<N$. For $n\ge3$ the binary words with a singleton at an end give two classes. All others have form $a^i(xa^i)^p$ with $i,p\ge1$. Indeed the reduction at a single $x$ requires the two nonempty unary sides to agree, and for $p\ge2$ use the least frequent letter. Thus the remaining classes correspond to $(i+1)(p+1)=n+1$ with both factors at least two. This gives $\tau(n+1)$ in total. Also $T_2(2)=1$.

For three letters $T_3(3)=1$, and for $n\ge4$,

$$
\begin{aligned}
T_3(n)={}&3+3[2\mid n]+[3\mid n-2]+n-4\\
 &+\sum_{\substack{d\mid n+1\\d\ge2}}T_2((n+1)/d-1)
 +2D_3(n)+2D_4(n+1).
\end{aligned}
$$

To see this, apply the [distinct-block reduction](recognition.md).

* Two singleton letters leave three unary gaps. All nonempty gaps must be equal. For each of one, two or three positive gaps dividing the total $n-2$, choose their locations. This gives the first three terms.
* With no singleton, or with one singleton separating two identical blocks, write $U(xU)^{d-1}$ for a qualifying binary word $U$ and $d\ge2$. The length plus one is $d(|U|+1)$, yielding the divisor sum. The separating letter is unique in each case.
* With one singleton and unequal sides, disjoint unary runs of lengths at least two give $n-4$ classes. In any other case the least frequent remaining letter $y$ occurs on just one side. This side must be $z^i(yz^i)^p$ for $i\ge1$, $p\ge2$. The opposite side must be empty or $z^i$, since the remaining nonempty unary blocks must agree. In the first case $n=(p+1)(i+1)$, and in the second $n+1=(p+2)(i+1)$. Choose the mixed side in two ways. This yields the final two terms.

## An upper bound for any fixed arrangement of rules

Use the [grammar theorem](recognition.md). Represent rules by a rooted directed acyclic graph. Arcs point from a word to the earlier words used to construct it. Use the adjusted length $N=|W|+1$, so the empty word has value one. Each rule is now either an addition of two earlier values, or multiplication of one earlier value by an integer variable $d=p+1\ge3$. There are $a$ additions and $t=k-a$ multipliers. With $k$ fixed there are finitely many graph shapes. A shape and its multiplier values determine a single word up to renaming.

Expanding the root gives a polynomial with nonnegative integer coefficients, a sum of products along paths to empty inputs. Each variable occurs at most once in any monomial. Every variable occurs somewhere and the output increases strictly in each variable. Two variables occur together in some monomial exactly when one can reach the other. Call such variables comparable.

For fixed shape, $t\ge1$ and any $\epsilon>0$, the number of assignments giving $N$ is

$$
O_{k,\epsilon}\left(N^{\min(t-1,a)+\epsilon}\right).
$$

The $t-1$ bound follows by fixing all but one variable. For the other bound, keep just one incoming arc to each rule except the root, omitting empty inputs. The result is a rooted tree with at most $a+1$ leaves. Assign each multiplier to a descendant leaf, possibly itself. Multipliers assigned to one leaf occur along a common path, hence their product is at most $N$. A group of bounded size and fixed product at most $N$ has $O_{k,\epsilon}(N^\epsilon)$ assignments by the divisor bound. Indeed $\tau(L)=O_\delta(L^\delta)$ for any $\delta>0$, since for large primes $p$, $e+1\le 2^e\le p^{\delta e}$, and for the finitely many smaller primes the ratios $(e+1)/p^{\delta e}$ are bounded. Apply this repeatedly, taking smaller exponents for each use.

With at most $a$ leaves we can therefore choose all group products and factor them within the claimed bound. With $a+1$ leaves every addition has both children retained. Pick a leaf and reserve its terminal chain of consecutive multipliers up to the nearest addition, or the whole chain when there is no addition. All other multipliers can be assigned to the other $a$ leaves, since any ancestor above the chain has another descendant leaf. Fix those variables first.

Every path meeting the reserved chain contains its last variable. In fact each multiplier has only one outgoing arc, so a path that enters the chain follows it to its end. If $x_1,\ldots,x_j$ are the remaining variables in root-to-leaf order, the equation is

$$
N=C_0+C_j x_j+C_{j-1}x_{j-1}x_j+\cdots+C_1 x_1\cdots x_j,
$$

with nonnegative fixed coefficients and $C_1>0$. This allows paths entering partway down the chain. Choose $x_j$ as a divisor of $N-C_0$, divide, subtract the next constant and repeat. Each dividend is positive and at most $N$ on any solution. The remaining choices cost $O_{k,\epsilon}(N^\epsilon)$, as required. Shapes without any multiplier have bounded length.

## Odd alphabets

For $k=2q-1$ only $t=q$, $a=q-1$ can contribute at order $n^{q-1}$. If two multipliers are comparable their product is at most $N$. For $q\ge3$ choose this pair in $O(N\log N)$ ways and solve uniquely for a third variable after fixing the rest. The result is $O_k(N^{q-2}\log N)$. When $q=2$ the equation has form

$$
Dxy+Ax+By+C=N,\qquad D>0.
$$

Then $(Dx+B)(Dy+A)=D(N-C)+AB$ gives $O_\epsilon(N^\epsilon)$ choices. The same argument applies with other variables fixed, since the right side is polynomially bounded in $N$.

If the $q$ multipliers are incomparable they must occupy distinct leaves of the retained tree. All $q-1$ additions therefore have two retained children, and each multiplier acts on the empty input. Any omitted arc from a multiplier to a nonempty rule would reach another multiplier, which is impossible. The word consists of $q$ disjoint constant runs of lengths at least two, separated by $q-1$ different singleton letters. Every such word works. Up to renaming the ordered run lengths specify it uniquely regardless of the parenthesization of the additions. This contributes exactly

$$
\binom{n-2q}{q-1}
$$

for sufficiently large $n$. The error from all other shapes is $O_{k,\epsilon}(n^{q-2+\epsilon})$.

## Even alphabets

For $k=2q$ and $q\ge2$, shapes with $t\le q$ give $O_k(N^{q-1})$ directly. Shapes with $t\ge q+2$ have $a\le q-2$. It remains to consider $q+1$ multipliers and $q-1$ additions. At least one pair is comparable because the retained tree has at most $q$ leaves.

### Two or more comparable pairs give lower order

For $q\ge3$, if two pairs share a variable, write $xy,xz\le N$. This allows at most $\sum_x(N/x)^2=O(N^2)$ triples. Fix the others except for a fourth variable, which is determined, obtaining $O_k(N^{q-1})$. For disjoint pairs, fix one pair in $O(N\log N)$ ways and all other variables except the second pair. Use the bilinear divisor argument on that pair. This contributes $O_{k,\epsilon}(N^{q-2+\epsilon})$.

For $q=2$ there are three multipliers and one addition. If all three are comparable then $xyz\le N$. Fix a smallest variable in $O(N^{1/3})$ ways, then use the bilinear argument. If exactly two pairs are comparable, the two incomparable variables must occur in the separate branches of the only addition. The common variable lies either above the addition or below both branches, so in either case $N=x(y+z)$. The number of choices is at most

$$
N\sum_{d\mid N}1/d=o(N\log N).
$$

Indeed the part with $d\le N^\delta$ is bounded by $1+\delta\log N$ and the remaining sum by $\tau(N)/N^\delta=o(1)$ for every fixed $\delta>0$.

### Exactly one comparable pair

At least $q$ paths are needed to cover the multipliers. Thus the tree has exactly $q$ leaves and every addition has two retained children. The sole internal multiplier must have a multiplier as child, since an addition below it would give at least two comparable pairs. All leaves act on empty inputs. An extra outgoing arc from a leaf would either create a cycle or introduce another comparable pair.

Consequently there are $q$ blocks separated by distinct singleton letters. All but one are constant runs of length at least two. The remaining block is $a^{u-1}(ba^{u-1})^{v-1}$ with $u,v\ge3$. Its length is $uv-1$. The alphabets of the blocks are disjoint. The singleton positions identify the separators, and the mixed block determines its two parameters. Thus there is no overcount from different derivations. The exact contribution is

$$
q\sum_{u,v\ge3}\binom{n-uv-2q+2}{q-2},
$$

with terms zero when the upper index is too small. For fixed $u$, summing over $v$ gives

$$
\frac{n^{q-1}}{u(q-1)!}+O_q(n^{q-2})
$$

uniformly for $3\le u\le n$. To check the estimate, sum the decreasing function $(n-uv)^{q-2}/(q-2)!$ on $0\le v\le n/u$ by integral comparison. Shifting the lower endpoint by three and the cutoff by a fixed amount in $uv$ costs $O_q(n^{q-2})$. For $q\ge3$ the lower-degree terms in the binomial polynomial contribute $O_q(n^{q-3}(n/u+1))$. For $q=2$ this just counts admissible $v$ with bounded rounding error. Summing over $u$ gives the claimed leading term.

## Verification and limitations

The [independent generator](check.py) enumerates forward rules, identifies words up to renaming and compares them with direct substring tests on small inputs. It checks the binary and ternary formulas through lengths 120 and 64 respectively, and aggregate lower bounds for four and five letters through 30 and 12. The [independent audit](../Audit2026/counts.md) also checks individual witnesses. The asymptotic estimates are hand proofs. They concern fixed alphabet size as length grows. [Search record](../research/log/2026-12-30.md).
