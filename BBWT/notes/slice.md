# Bounded paths from a single run of the least letter

31 December 2026 · Research draft · [Two moves](descent.md) · [General logical result](presburger.md) · [Tests of the row and chain formulas](../../Audit2026/gap_rank_check.py)

Let $a$ be a least letter and let $z$ have $q\ge4$ letters strictly above $a$, possibly repeated. Use ordered letter ranks. Between any two consecutive transforms, before the first and after the last, rotations are free. Write $B$ for forward BBWT and $I$ for its inverse.

**Theorem.** Fix $k$. Prescribe any sequence of at most $k$ transforms of the following form, read in chronological order.

$$
I^\epsilon B^i I^j B^\eta,\qquad
\epsilon,\eta\in\{0,1\},\quad i,j\ge0.
$$

In time polynomial in $q$, one can list **all** suffixes $t$ for which $a^m t$ can be reached from $a^m z$ for some $m\ge1$, together with the exact set of such multiplicities for each $t$. Each set is a union of polynomially many singletons and arithmetic progressions with polynomially bounded starts and steps. The bounds depend on $k$.

This includes every forward-only budget up to any fixed $k$ and **every two-way budget through three**. Take a union over permitted sequences, including the empty one. Strict descent is obtained by keeping $t<z$, since a smaller word with the same counts must begin with the entire run $a^m$. For a given binary-encoded $m$, the resulting tests take polynomial time in $q+\log(2m)$. The bound on individual steps gives no polynomial bound on their least common multiple. The exponents below are large.

## 1. One forward transform on gaps

Cut a circular input at a gap, allowing a split into two nonnegative pieces. Its linear form is
$$
a^{g_1}x_1\cdots a^{g_q}x_q a^u.
$$
Replace each block ending in a high letter by the token $(-g_r,x_r)$ in lexicographic order. Take the nonincreasing Lyndon factorization of the token sequence, expand the tokens and append $u$ copies of the singleton factor $a$.

This gives the ordinary factorization. The token spellings form an order-preserving prefix code. A factor smaller than every nonempty proper token suffix therefore beats each suffix starting at a later token. A suffix starting inside a block shortens its leading run, increasing the key compared with starting at the full block, also for the first block. The expanded factors remain nonincreasing and all exceed the singleton $a$. Uniqueness proves the claim.

In each factor cycle let $P_r$ be the high letter immediately preceding block $r$, skipping its leading $a$'s. Let $C_r$ be the periodic continuation starting at $x_r$, breaking ties by $r$. For comparison, read $x_r$ first and then the cyclic tokens starting with the next token. At most $q^2$ token comparisons suffice by the common period. Thus just the high letters and all pairwise comparisons of input gaps, including equality, determine these orders, the factor boundaries and all $P_r$.

Block $r$ supplies one row per starting run length $0,\ldots,g_r$. Only its full row emits a high letter, namely $P_r$. Its zero-based rank is
$$
R_r=u+\sum_s\max(0,g_s-g_r)
+\#\{s:g_s\ge g_r,\ C_s<C_r\}.
$$
Indeed, the singleton rows come first. Longer runs beat the full row, and rows with equal run length compare by continuation. Any ties represent equal periodic rows and emit the same predecessor. Write $P_r$ at $R_r$ and $a$ elsewhere. In the fixed order of the full rows by decreasing gap and then $C_r$, consecutive rank differences minus one give the new gaps. Add $m+q$ at wraparound.

Consequently on each fixed comparison branch all new gaps are **integer affine** functions of the incoming gaps and the split parameter. Repeated high letters cause no extra numeric predicates. This extends the high-letter rank calculation beyond the distinct-letter setting of the [gap code](exception-code.md).

## 2. A small number of parameters

For a fixed pair $z,t$ grow paths from both ends. From $z$ take the optional inverse and $i$ forward steps. From $t$ take the optional inverse and $j$ forward steps. The original path exists exactly when the two results agree under some cyclic alignment.

Handle $m<q+2$ directly. Above this range the optional **first** inverse has the [D and Q descriptions](descent.md#proof-of-periodicity), allowing $d=1$ in D. Choose a cut type and residue discretely. In D impose $m=dh+s$, $0\le s<d$, and get gaps $h$ or $h+1$ on $d$ heads and zero elsewhere. In Q impose $\ell=m-qh-s\ge0$, with $0\le s<q$. The gaps are $h$ plus prescribed bits and the extra $\ell$ on one head. These descriptions use a single integer $h$ per inverse, including when $h=0$ in Q. The order and bits can be obtained by following the $q$ heads. With zero-based heads $r<d$ the terminal high rank is $(r-s)\bmod d$, and the other heads have their own rank. The next head is the original zero-based position **stored at** that rank in the stably sorted list of positions of the high portion $DC$, or $z$ for Q with $d=q$. Read cycles from their minima in decreasing order of minima.

Each subsequent forward step chooses a gap and a single split variable between zero and that gap. Fix every trichotomy of the resulting linear gaps, and finally choose a cyclic alignment of the two high sequences. Require matching letters and equal aligned gaps. All constraints are affine equalities or inequalities, with strict integer comparisons written as differences at least one. There are at most $k+1$ variables, including $m$. Explicitly impose $0\le v\le m$ on every auxiliary variable $v$.

## 3. Uniform bounds without enumerating the branches

Homogenize the constants by a nonnegative coordinate $\tau$. The original integer solutions are at $\tau=1$. Put
$$
D=k+2,\qquad L=(100(q+2))^{k+2},\qquad H=D!\,L^D,\qquad M=(D+H)H.
$$
Dimension is at most $D$, and all matrix coefficients are bounded in magnitude by $L$. In detail, start with affine coefficient bound $q+2$ including constants. Splitting uses a fresh variable. With current bound $N$, ranks have bound $3qN$ by the formula in §1, and rank differences including the wrap have bound $8qN$. Comparisons need at most $2N+1$ including the unit margin. These estimates give the stated loose bound.

The resulting cone lies in the nonnegative orthant. Every point is a nonnegative real combination of at most $D$ integral ray vectors with coordinates at most $H$. To see this, intersect with the hyperplane of coordinate sum one. The section, if nonempty, is a bounded polytope. At each vertex choose a full-rank system of tight rows including the sum row. Cramer's rule and the determinant expansion give an integer representative along the ray with entries bounded by $H$. Every point of the section is a convex combination of vertices, using at most $D$ by removing affine dependencies. Rescale back.

Take an integer solution at $\tau=1$. Coefficients of rays with positive integral $\tau$ are at most one. From every other coefficient subtract its integer part, recording the removed ray copies. This leaves an integral point at $\tau=1$ with $m\le DH$. If no copies were removed we are done. Otherwise choose a removed ray with $m$-coordinate $h$. Then $1\le h\le H$, since $v\le m$ rules out nonzero rays with $m=\tau=0$.

Reduce the list of removed copies until fewer than $h$ remain, preserving its sum of $m$-coordinates modulo $h$. Among any $h+1$ consecutive partial sums two coincide modulo $h$, so delete the intervening nonempty block. Add back the remaining copies to the bounded point. Its new $m_0$ is at most $M$. Adding the chosen ray any number of times proves feasibility throughout $m_0+h\mathbb N$, which includes the original $m$. This argument concerns projection onto $m$ only. The other coordinates may change.

## 4. Finding the sets

For each $1\le m\le M$ enumerate actual paths from the source with all cuts. This costs polynomial time for fixed $k$, since even the expanded length is polynomial and there are at most $(m+q)^k$ cut sequences. Record each reachable suffix following all $m$ copies of $a$, including runs crossing the last cut. The fixed-pair argument guarantees **every** reachable suffix appears here.

For each recorded suffix, keep all verified small successes. For $q+2\le m\le M$ enumerate all successful split descriptions in §2 for this pair, including all choices of heads, residues, cuts and alignments. Keep the actual trichotomies on each such run. There are polynomially many trials since each move chooses from polynomially many indices and numeric values. No enumeration of arbitrary weak orders is needed. For each successful description test all integral directions at $\tau=0$ with $1\le m\le H$ and $0\le v\le m$ against its homogenized inequalities. Output the progression from that success for every passing direction.

Addition in a cone proves soundness. The bounded point constructed in §3 still satisfies exactly the chosen comparisons, so its branch and the needed direction are found. This proves completeness and the time bound. The general [Presburger argument](presburger.md) also handles other fixed direction patterns for fixed $q$. It does not supply these bounds as $q$ varies. A [later argument](branch.md) handles $BIBI$ and 14 other patterns of length four. The [Lean projection lemma](Projection.lean) covers the stride reduction given the base and directions. The row and chain computations have independent finite checks. The integer-cone argument is a hand proof.
