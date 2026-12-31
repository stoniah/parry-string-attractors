# Exact counting by grammar shapes

30 December 2026 · [Normal form](linear.md) · [Evaluator](shapes.py) · [Independent checks](normal_check.py) · [Earlier asymptotics](counting.md)

Write $T_k(n)$ for the number of length-$n$ words on exactly $k$ letters, up to renaming, on which every choice of one mark per letter is a string attractor. Put $N=n+1$.

**Theorem.** For each fixed $k$ there is a finite list of multilinear polynomials with nonnegative integer coefficients such that $T_k(n)$ equals the sum of their numbers of solutions at value $N$, with every variable an integer at least three. Multiplicities in the list matter. The algorithm below constructs it without enumerating words.

For four letters the list reduces to 44 different polynomials with total multiplicity 232. It gives an exact formula and the following refinement for every fixed $\epsilon>0$,

$$
T_4(n)=2D(N)+2\sigma(N)-\tfrac52 N+O_\epsilon(N^\epsilon),
$$

where $D(N)=\sum_{j\le N}\tau(j)$ counts ordered positive pairs of product at most $N$ and $\sigma(N)$ sums the positive divisors of $N$. In particular by [Dirichlet's divisor formula](https://encyclopediaofmath.org/wiki/Divisor_problems),

$$
T_4(n)=2N\log N+(4\gamma-\tfrac92)N+2\sigma(N)+O(\sqrt N).
$$

Thus even after subtracting the leading $2N\log N$, the remainder divided by $N$ has no constant limit. Along primes $\sigma(N)/N$ tends to one, while along factorials it is at least the harmonic sum over the initial divisors.

**31 December update.** [Counting the shapes directly](sources.md) uses cubic arithmetic cost through size $K$. See also [the second terms for larger alphabets](secondary.md), [ranked reconstruction in Lean](Ranked.lean) and the [audit](../Audit2026/counts.md). For $k=0$ the empty shape contributes the constant 1 at adjusted length $N=1$. The original generator omitted this boundary case.

## Constructing the list

Each rule is either an addition $UxV$ or a repetition $U(xU)^p$ with $p\ge2$ and a fresh $x$. Generate rooted ordered graphs of $k$ such rules. Starting at the root, recursively fill inputs in left-to-right order. For an input, choose empty, reuse a completed vertex, or create a new rule within the remaining budget. Number vertices when completed. Reject a left child of an addition if it is itself an addition with just one incoming reference. This is precisely the [canonical grammar condition](linear.md#a-unique-description-up-to-renaming).

A graph prescribes all the choices of its depth-first traversal. No reference can point to an unfinished ancestor since the graph is acyclic. Conversely these instructions generate only reachable acyclic graphs. Thus each eligible ordered shape appears once. For $k=1$ through six the shape counts are $2,7,35,232,1938,19691$.

Compute the adjusted length of each vertex in completion order. Empty has value one, an addition sums its two inputs, and a repetition multiplies its input by a fresh variable $p+1$. Expanding this expression gives sums of products along paths, so each monomial uses each variable at most once. The normal form is independent of the particular values $p\ge2$. The bijection proves the formula including multiplicities. Although we identify polynomials under variable permutations for convenience, the solutions of each polynomial are ordered.

## Four letters

Each entry $P:c$ below contributes $c$ times the number of solutions of $P=N$. Run `python3 -B -m Transversals.shapes` to regenerate this table.

| Variables | Polynomials and multiplicities |
|---|---|
| 0 | $5:1,\ 6:6,\ 7:7,\ 8:8,\ 9:4,\ 10:6,\ 12:3,\ 16:1$ |
| 1 | $1+3a:6,\ 1+4a:8,\ 2+2a:9,\ 2+3a:10,\ 2+4a:10$ |
| 1 | $3+a:4,\ 3+2a:12,\ 3+3a:4,\ 4+a:3,\ 4+2a:6,\ 4+4a:6$ |
| 1 | $4a:2,\ 5a:6,\ 6a:6,\ 8a:4$ |
| 2 | $1+a+ab:10,\ 1+a+ab+b:4,\ 1+a+b:3,\ 1+2ab:7,\ 2+ab:3,\ 2+2ab:4$ |
| 2 | $a+ab+b:4,\ a+2ab:10,\ a+2b:5,\ 2a+ab:6,\ 2a+2ab:12,\ 2a+2b:2,\ 3ab:3,\ 4ab:6$ |
| 3 | $1+abc:2,\ a+abc:4,\ a+bc:2,\ ab+abc:6,\ ab+ac:2,\ 2abc:4$ |
| 4 | $abcd:1$ |

The [evaluator](shapes.py) uses divisor sums. For a bilinear equation $Eab+Aa+Bb+C=N$ with $E>0$, enumerate divisors of $E(N-C)+AB=(Ea+B)(Eb+A)$ and check the lower bounds and congruences. For $a+bc$ count the points under $bc\le N-3$ by splitting at the square root. For $ab+ac$ sum the number of compositions of $N/a$ over eligible divisors $a$. The other three- and four-variable terms use nested divisor counts. The resulting cost is $O_\epsilon(N^{1/2+\epsilon})$ arithmetic operations, using elementary trial enumeration of divisors through the square root and the [standard divisor estimate](counting.md#an-upper-bound-for-any-fixed-arrangement-of-rules).

```python
from Transversals.shapes import quaternary

assert quaternary(10) == 57
assert quaternary(100) == 1001
assert quaternary(10**9) == 42082105993
```

## Deriving the refinement

Constant and one-variable terms are bounded. Bilinear terms with nonzero product coefficient cost $O_\epsilon(N^\epsilon)$ solutions each by the displayed identity. The same bound holds for $1+abc$, $a(1+bc)$, $ab(1+c)$, $2abc$ and $abcd$ by successively choosing divisors.

The remaining contributions, including multiplicity, are as follows.

* The linear two-variable terms contribute $(3+5/2)N+N[2\mid N]+O(1)$.
* The two copies of $a+bc$ give $2D(N)-6N+O_\epsilon(N^\epsilon)$. Moving from $N$ to $N-3$ removes only three divisor counts. Excluding either coordinate one or two removes $3N+O(1)$ ordered pairs per copy.
* The two copies of $ab+ac$ give twice $\sum_{a\mid N,\ a\ge3}\max(0,N/a-5)$. This equals $2\sigma(N)-2N-N[2\mid N]+O(\tau(N))$ by restoring divisors one and two.

The parity contributions cancel. Summing proves the stated refinement.

The checker compares independently generated word sets with the shape counts through six letters and the quaternary arithmetic evaluator with direct parameter enumeration through length 500. The table is a finite computation, and the bijection and estimates are hand proofs. [Priority and limitations](../research/log/2026-12-30.md).
