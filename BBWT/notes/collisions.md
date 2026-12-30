# Four exceptions can force five forward BBWT calls

30 December 2026 · [Lean proof for the witness](Five.lean) · [Independent check](four_cross.py) · [Full enumeration](four_distinct.cpp) · [Arithmetic lemmas](Collisions.lean) · [Paired cuts](collisions.py)

A move applies the bijective Burrows–Wheeler transform $B$ once. Arbitrary cyclic rotations are free, including before the first and after the last call. Let $d$ be the directed distance between rotation classes. All results below use forward calls.

## A five-call witness

Take $a<b<c<d<e$. The two words

$$S=ab^{12}debcb^{10},\qquad T=abebdb^3cb^{18}$$

have length 27, with 23 copies of $b$. **Their forward distance from $S$ to $T$ is exactly five.**

For the upper bound apply the following five pairs of left shifts. In each pair shift by the first number, apply $B$, then shift by the second number.

$$(0,11),\ (2,1),\ (7,24),\ (12,10),\ (19,18).$$

For the lower bound, take the closed two-call ball from $S$ and the closed two-call ball into $T$. To extend the first ball, apply $B$ to every rotation. To extend the second, apply $B^{-1}$ to every rotation. This enumerates all possible final forward moves by bijectivity. Keep the representative beginning at the unique $a$. The two sets are disjoint.

| Calls allowed | From $S$ | Into $T$ |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 28 | 24 |
| 2 | 742 | 630 |

Any path of at most four calls can be split after the first two, or at its end if shorter. Its intermediate class would be in both sets. This contradiction proves the claim.

[Five.lean](Five.lean) formalizes the lower and upper bounds. The two transform constructors of `Path bbwt bbwt` both apply the forward map. The code proves the split and reversal rules and uses the [cycle verifier](Descent.lean) to check candidate images and preimages against [the inversion theorem](../Inversion.lean). It allows rotations even at the split. The finite checks use Lean's native evaluator, with `Lean.ofReduceBool` in the axiom reports. The separate [Python verification](four_cross.py) uses the direct periodic-row definition and checks every inverse by a forward call.

## A nonmonotone diameter

Consider four **distinct** exceptional letters, one copy each, and $k$ copies of another letter $p$. Let $r$ be the number of exceptions smaller than $p$. Over **all** $1\le k\le35$ and $0\le r\le4$ the directed diameter is

| Case | Diameter |
| --- | ---: |
| $k=1$ | 3 |
| $k=23$, $r=1$ | 5 |
| All other tested cases | 4 |

For the five-call content exactly **one** ordered pair misses the four-call bound. In particular at rank one the diameter increases at 23 and drops again at 24. This table is a finite computational result. The Lean proof covers the individual witness.

**Verification.** Begin at the least exceptional letter, permute the other three and distribute $k$ into the four following gaps. This gives $(k+1)(k+2)(k+3)$ different representatives, each uniquely anchored. For every target, decode every rotation by the stable-sort inverse and rotate to the anchor. Include the target itself in this predecessor list. Start each vertex with its own source bit. Replacing each bit set by the union of its predecessors' previous sets gives reachability within one more move. [The C++ program](four_distinct.cpp) uses batches of 1,024 sources to limit memory.

The enumeration covers 175 cases and 74,247,977,520 ordered pairs counted across the cases. At radius three it misses 22,614,606,656 pairs in total, with at least one miss in each case with $k>1$. At radius four it misses only the pair above, settled by the explicit path. The direct forward implementation independently checks through $k=11$, including the two-call misses at $k=1$.

## A general lower bound from paired cuts

Here is a separate hand proof valid for arbitrarily many exceptions. It gives a lower bound of four for the largest bulk letter for all $k\ge20$, independently of the finite computation.

**Theorem.** Take $q\ge3$ distinct exceptional letters, each once, and $k\ge3$ copies of a letter $p$ **larger than all of them**. Put $n=k+q$. There is an explicit source from which the number of classes reachable in at most $q-1$ forward calls is at most

$$
\left(n^2-\binom{k-1}{2}\right)n^{q-3}+\sum_{j=0}^{q-2}n^j.
$$

Consequently the directed diameter is at least $q$ whenever $k\ge q^2+4$. For each fixed $q$ at most a fraction $1/2+O_q(1/k)$ of all targets can be reached from this source in $q-1$ calls or fewer. Counting $n$ choices per call without identifying collisions would give a leading fraction of one.

### Choose the first image

Write the exceptional letters in increasing order as $a,b,x_3,\ldots,x_q$. Let $D=x_3\cdots x_q$ and $U=D^R a$. Choose $X=B^{-1}(bU)$ and use source $Xp^k$. For example, for four exceptions $a,b,c,d$ we have $X=cadb$.

The stable-sort inverse applied to $bU$ has a cycle of row indices $1,q,2$ starting at the minimum. Its Lyndon word is $a x_q b$. This is the final factor of $X$, all earlier factors use only letters greater than $a$. Equivalently, the unique $a$ starts the last Lyndon factor and the first output letter $b$ ends that factor. Appending $p^t$ preserves its Lyndon property by the unique minimum, and preserves the factor order.

For $1\le t\le k$ cut to $p^{k-t}Xp^t$. The initial copies of $p$ are singleton factors. Among rows beginning with exceptions only the output of the $a$-row changes, to $p$. The other rows beginning with $p$ sort by increasing run length before $a$, ahead of the singletons. Hence

$$B(p^{k-t}Xp^t)=p U p^{t-1}b p^{k-t}.$$

Rotate the output once to the left, obtaining $U p^{t-1}b p^{k-t+1}$.

### Two distinct schedules per positive composition

For every $i,h,g\ge1$ with $i+h+g=k$, take the following two schedules.

| Schedule | First parameter $t$ | Second cut word |
| --- | ---: | --- |
| A | $i+g+1$ | $p^g b p^h U p^i$ |
| B | $i+1$ | $p^{g-1} U p^i b p^{h+1}$ |

These are valid rotations of the indicated first images. In the displayed first-image coordinates A cuts at offset $q-1+i$ and B at $q+i+h+1$, with $n$ denoting offset zero. In A the cut is before the isolated $b$, and in B it is after it. Given the first parameter and the cut, the positive composition and the schedule are recovered uniquely. In particular the schedule pairs are disjoint even if more than two schedules lead to the same target.

In A, after the leading singletons, the Lyndon factors are $b p^h D^R$ and $a p^i$. In B they are the descending singleton letters of $D^R$ followed by $a p^i b p^{h+1}$. These factorizations follow from their unique minima and decreasing order. Thus the first $q$ row outputs are $pDp$ and $ppD$ respectively.

For the remaining rows, number positions starting at one **after** the first $q$ outputs. Within each finite run preceding a lower letter there is one row of each initial run length. Shorter lengths come first, ties are broken by the following lower letter, and singleton $p$ factors come last. Only the longest row of each finite run outputs a lower letter. Counting gives

| Letter | A | B |
| --- | ---: | ---: |
| $a$ | $i+\min(i-1,h)$ | $i+\min(i,h+1)$ |
| $b$ | $h+\min(h,i)$ | $h+1+\min(h,i)$ |

Both positions increase by one. A ends in $p$ since $g\ge1$. Together with the initial $q$ outputs this shows that B's output is A's output shifted right by one. Thus $\binom{k-1}{2}$ disjoint pairs of two-call schedules collide up to rotation. [Lean checks](Collisions.lean) the arithmetic of the ranks, cut codes and threshold. The factor and row arguments are hand proofs.

### Count the ball

After two calls at most $n^2-\binom{k-1}{2}$ different classes remain. Each further call has at most $n$ choices. Allow all shorter schedules separately to obtain the displayed bound.

There are $\prod_{j=1}^{q-1}(n-j)$ classes by anchoring at $a$. Dividing by $n^{q-1}$, the product of the factors $1-j/n$ is at least $1-q(q-1)/(2n)$. Also $\sum_{j=0}^{q-2} n^j < (n+2)n^{q-3}$. Thus it suffices that

$$(k-1)(k-2)\ \ge\ (q(q-1)+2)n+4.$$

For $k=q^2+4+d$ the left side minus the right side is $2q-6+(q^2+q+3)d+d^2$, nonnegative for $q\ge3$ and $d\ge0$. This gives the diameter claim. The fixed-$q$ fraction follows by taking the leading terms in the unreduced counting bound.

## Extension including the boundary cuts

Added 31 December 2026. Keep $q\ge3$, $p$ largest and the same $X,U,D$. For **every** $k\ge1$ the same ball estimate holds with $\binom{k+1}{2}$ in place of $\binom{k-1}{2}$. In particular the directed diameter is at least $q$ when $k\ge q^2+1$.

All $U p^r b p^{k-r}$ for $0\le r\le k$ are first images up to rotation. Use $t=r+1$ for $r<k$ and $t=0$ for $r=k$, since $B(p^kX)=bUp^k$. For $r\ge0$, $s\ge1$, $z=k-r-s\ge0$ use second inputs

$$V=p^z U p^r b p^s,\qquad W=p^{z+1}b p^{s-1} U p^r.$$

These rotate the images indexed by $r$ and $k-s+1$ respectively. The first non-$p$ letter distinguishes the two types and their runs recover every parameter, so no schedule repeats.

Let $I(A,C)$ interleave two words starting with $A$, appending any remaining tail. For $V$ the factors after leading singletons are the descending singleton letters of $D^R$ and $a p^r b p^s$. For $W$ they are $b p^{s-1}D^R$ and $a p^r$. Their minima and order are valid even at $r=0$ and $s=1$. Reading the depth-zero rows and then the positive depths, with ties by following letter, gives

* $B(V)$ from $I(p^s b,p^r a)$ by inserting $D$ after two symbols and appending $p^z$,
* $B(W)$ from $I(p^r a,p^{s-1} b)$ by inserting $D$ after one symbol and appending $p^{z+1}$.

Indeed in $V$ the two streams lead into $a,b$. In $W$ they lead into $a,x_q$, with $D$ contributed by the intervening rows starting at $b,x_3,\ldots,x_{q-1}$. Removing the first $p$ of the first interleaving gives the second. Thus the outputs differ by one shift. This accounts for $\sum_{s=1}^k(k-s+1)=\binom{k+1}{2}$ disjoint pairs. For $k=q^2+1+d$ the sufficient margin becomes

$$k(k+1)-(q(q-1)+2)n-4=q^2-q-4+(q^2+q+1)d+d^2>0.$$

The [independent oracle](../../Audit2026/four_pairs.py) tests the new schedules. [Literal shift injectivity](../../Audit2026/RawCuts.lean) is formalized for the original positive compositions only.

## Reproduction and scope

From the repository root run `sh check.sh` for the Lean certificates and small tests. For the larger runs use

~~~sh
python3 -B BBWT/notes/collisions.py --extended
python3 -B BBWT/notes/four_cross.py --through 11
c++ -O3 -std=c++17 BBWT/notes/four_distinct.cpp -o .lake/build/four-distinct
.lake/build/four-distinct $(seq 1 35)
~~~

The C++ columns are multiplicity, rank, vertex count and the two missing-pair counts after three and four calls. Its diagnostic uses `x` for the bulk letter and `a,b,c,d` for the exceptions in increasing order. The definition and inverse follow the [BBWT survey](https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.Manzini.2). See [the dated search and verification log](../../research/log/2026-12-30.md#1846-utc05--five-forward-calls-and-paired-cuts) for provenance. A [uniform upper bound](maximum.md) now also covers the largest bulk letter. The smallest bulk letter and whether infinitely many multiplicities force five remain open here.
