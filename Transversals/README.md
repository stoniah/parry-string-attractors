# The maximum number of attractors with one mark per letter

30 December 2026 · [All choices criterion](recognition.md) · [Minimal failures](basis.md) · [CDAWG test](rare.md) · [Enumeration by alphabet size](counting.md) · [Code](transversals.py) · [Tests](check.py) · [Lean lemmas](Coverage.lean) · [Formal bridge criterion](Bridge.lean) · [Counting maximizers and second proof](maximizers.md)

Second distinct counts are studied [on two letters](runner.md) and [on three letters with equal multiplicities](ternary.md).

For compressed inputs see [shortest certificates over all choices](compact.md), [all minimal failures](containment.md) and [verification of arbitrary marks](marked.md).

A string attractor is a set of positions meeting some occurrence of every nonempty substring. Write $M_k(n)$ for the maximum number of size-$k$ attractors in a word of length $n$ using exactly $k$ distinct letters. Each such attractor is minimum. A word requiring more than $k$ marks contributes zero. The [earlier result](../Sturmian/extrema.md) covers two residues of $n$ modulo $k$.

**Theorem.** Write $n=km+r$ with $0\le r<k$ and $m\ge1$. Then

$$
\boxed{M_k(n)=(m+1)^r m^{k-r}-
\begin{cases}
2^r m^{k-r-2},&m\ge2,\quad r\le k-2,\\
0,&\text{otherwise}.
\end{cases}}
$$

A prefix of the periodic repetition of a permutation of the alphabet always attains the maximum. For example $M_3(3m+1)=(m+1)m^2-2$ for $m\ge2$. For `abcabca` only two of the twelve choices fail, both missing `cab`.

**All maximizers.** Up to bijective renaming, the periodic prefix is the unique maximizer for $n\ge2k$ except at the following three parameter pairs. Each row lists the additional maximizers.

| $k$ | $n$ | Other words |
|---|---|---|
| 2 | 4 | `0001`, `0011`, `0111` |
| 3 | 6 | `000122`, `001222`, `010102`, `012121` |
| 4 | 8 | `00123232`, `01010233` |

For $k\le n<2k$, each letter must occur once or twice, and every adjacent pair of **distinct** doubled letters that occurs must occur twice. These conditions suffice. In particular the theorem classifies every length, including the unary case.

Further results give [binary second-place counts](runner.md), [linear recognition and certificates](linear.md), a [run-length criterion](runs.md) and [exact enumeration by canonical shapes](shapes.md).

## 1. Counting the periodic prefix

Call a choice of one occurrence per letter a transversal. Every size-$k$ attractor is a transversal by the singleton tests. Write a permutation as $AB$ with $|A|=r$, and use $W=(AB)^m A$. Its number of transversals is $P=(m+1)^r m^{k-r}$.

A pattern that touches no $B$ block fits in every copy of $A$. A pattern touching a single $B$ block can use the mark of any letter of $B$ that it contains, since the partial surroundings fit at every such block.

When $m\ge2$, write $z$ for the last letter of $B$ and $y$ for its first. Every pattern touching two or more $B$ blocks includes the bridge $zAy$. If such a pattern spans $h$ bridges, it fits at every group of $h$ consecutive bridges. The starting and ending fragments fit even at the outside blocks. Every particular bridge belongs to a feasible group by [the interval lemma](Coverage.lean). Hence hitting the single test $zAy$ is necessary and sufficient.

For $|B|=1$ the copies of the bridge cover all occurrences of its endpoint letter. For $|B|\ge2$ they miss just the final $z$, the initial $y$, and the two outside copies of each letter of $A$, among letters of this pattern. The other $|B|-2$ letters are unrestricted. Exactly $2^r m^{k-r-2}$ transversals fail. For $m=1$ no bridges are needed.

## 2. A gap in the success probability

The following stability estimate works for arbitrary multiplicities. Choose a uniformly random transversal by marking each letter independently and uniformly. Let $u$ and $v$ be the minimum and maximum frequencies, with $u\ge2$. Unless the word is a permutation prefix as above, the probability of success is at most

$$
\frac{v}{2u}\quad(k\ge3),\qquad
\max\left(\frac{v}{2u},\frac{2u-1}{u^2}\right)\quad(k=2).
$$

For equal frequencies this gives at most one half for $k\ge3$.

**Two different successors.** Suppose some letter $x$ of frequency $f$ has distinct successors $y,z$, both different from $x$. Let $xy$ occur $a$ times, $xz$ occur $b$ times and put $s=f-a-b$. When the selected $x$ is followed by $y$, the $xz$ test requires one of $b$ particular positions of $z$. Similarly for $z$. In the remaining $s$ cases both tests require the other marks. The success probability is therefore at most

$$
\frac{2ab+s\min(a,b)}{fu}\le\frac{f}{2u}.
$$

Use $4ab\le(a+b)^2$ and $2\min(a,b)\le a+b$. Reflect for two predecessors.

**Runs.** Otherwise collapse each maximal constant run to a single letter. The resulting transitions have at most one successor and one predecessor per letter. If some letter $x$ with both neighbors in this transition graph has a nonsingleton run, let $f$ be its frequency, $s$ its number of singleton runs and $t$ its total number of runs. The test $xx$ forbids marking a singleton. A mark in a longer run cannot hit both an incoming and an outgoing transition of $x$. For at least one of those two tests a different letter must therefore be marked in one of at most $t$ locations. Even when the two neighbors are equal this conditioning is valid. The probability is at most

$$
\frac{(f-s)t}{fu}\le\frac{f}{2u}
$$

because $2t\le f+s$. Both numerical inequalities are [checked in Lean](Coverage.lean).

A connected directed walk with these degree bounds follows a cycle or visits each vertex once along a path. In the cycle case, if all runs have length one, the word is a permutation prefix. In the path case all letters have just one run, necessarily nonsingleton. For $k\ge3$ use an interior letter. The remaining binary path has just one transition, hit with probability at most $1-(1-1/u)^2$. This proves the estimate.

## 3. Comparing multiplicity products

At fixed length the number of transversals is maximized at frequencies $m,m+1$ by balancing. For these frequencies and $m\ge2$, every nonperiodic competitor in Section 2 succeeds with probability at most $3/4$. For $r>0$ the periodic prefix succeeds with probability at least $1-2/(m^2(m+1))\ge5/6$. For $r=0$ it succeeds with probability $1-1/m^2$ when $k\ge2$, strictly better than the stability estimate except at $k=m=2$. There the other equal-frequency maximizer is `0011` up to renaming by direct inspection.

For unequal frequencies outside the balanced class, consider the final unit transfer in a sequence of strict balancing steps. Its output replaces $a-1,b+1$ by $a,b$ with $a\le b$ in $\{m,m+1\}$. Compared with $P$ the relative loss at the preceding step was $(b+1-a)/(ab)$. Any earlier step only increases the loss.

* If the periodic prefix loses nothing, smaller products cannot tie.
* At $r=0$ a tie requires precisely one $m-1$, one $m+1$ and all other entries $m$, with every transversal successful.
* At $r=1$ the pair $a=b=m+1$ is unavailable. The loss is at least $1/m^2$, strictly larger than the periodic loss $2/(m^2(m+1))$.
* For $2\le r\le k-2$ the loss is at least $1/(m+1)^2$. The periodic loss $2^r/(m^2(m+1)^r)$ is no greater, with equality only at $m=r=2$. This tie would require one frequency four and all others two, and every transversal successful.

By the [least-frequency theorem](recognition.md), if every transversal works and the minimum frequency is $s\ge2$, all other frequencies must be divisible by $s+1$. This excludes the last tie and the $r=0$ tie for $m\ge3$. The only remaining unequal tie has $r=0,m=2$.

## 4. The small exceptions

At $n=2k$ the remaining multiplicities are a singleton $x$, a triple $y$ and $k-2$ doubled letters. Split at $x$. The two sides cannot be identical since the total count of $y$ is odd. Discard empty sides. If there is a doubled letter $z$, the [distinct-block reduction](recognition.md) forces its entire block to have form $U z U z U$. Thus $U$ is empty or a single $y$, exhausting respectively the copies of $z$ alone or of both $y,z$. Apply the same reasoning to a remaining block with a doubled letter. If only $y$ remains, it must be a single block `yyy`, since two unequal nonempty unary blocks fail the longest factor test. Consequently each nonempty side is a disjoint block of form $zz$, $yyy$ or $yzyzy$, with just one block using $y$. These possibilities give exactly the unequal-frequency entries of the table and all work by the reduction.

For $m=1$, balancing is necessary. Ignore factors containing singleton letters since those marks are forced. Any transition between two distinct doubled letters has to occur twice or the two other positions miss it. Conversely such transitions force both copies of each participating letter into identical chains. The directed graph of these transitions has degree at most one in each direction and no cycle, since following a cycle would never reach the end of the finite word. Each nontrivial chain therefore occurs twice in full. An adjacent equal pair of a doubled letter can have no other doubled neighbor and covers both positions. These cases account for every factor avoiding singletons. This proves the classification.

## Checks and scope

```python
from Transversals.transversals import maximum, is_maximizer, all_work
assert maximum(7, 3) == 10
assert is_maximizer("abcabca")
assert all_work("00100100")
```

Run `python3 -B Transversals/check.py --extended` and `lean -t0 -DwarningAsError=true Transversals/Coverage.lean`. The [checker](check.py) compares the formula, **all** equality cases, the success bound and the all-choices criterion with direct enumeration on 127,156 words up to renaming. These cover every length from $k$ through 15, 11, 10 and 9 respectively for $k=2,3,4,5$. Lean checks local implications and inequalities. The structural proofs are by hand. See the [priority search](../research/log/2026-12-30.md) for limitations and related work.
