# Shortest factors missed by a choice of one mark per letter

30 December 2026 · [Algorithm](basis.py) · [Sharp examples](basis_extrema.py) · [Rare word test](rare.md) · [Append updates](online.md) · [Checks](basis_check.py) · [Lean lemmas](Basis.lean)

Fix a finite word $w$ of length $n$ on $k$ distinct letters. A **transversal** chooses one occurrence of each letter. Call a nonempty factor **bad** if *some* transversal misses *all* its occurrences. Write $B(w)$ for the distinct bad factors that contain no shorter bad factor. All tests, even those for subfactors, use occurrences in the whole word.

**Theorem 1.** There is a deterministic $O(n)$ time and space algorithm on integer letters in $[0,n)$ that lists $B(w)$, grouped with every occurrence of each member. It also gives a shortest bad factor and a transversal missing it, if one exists. On hashable letters the same bounds hold in expectation under constant expected dictionary costs.

**Theorem 2.** An ordered pair of endpoint letters identifies at most one member of $B(w)$. Occurrences of *different* members overlap in at most one position. If $k\ge2$ and $n\ge k+2$, the maximum possible length of a member, and even the maximum length of a **shortest** bad factor among words admitting one, are both

$$
\left\lfloor\frac{n-k+2}{2}\right\rfloor.
$$

Otherwise $B(w)$ is empty. In particular checking all choices on factors through that length suffices to decide whether every transversal is an attractor.

**Theorem 3.** For $k\ge2$ put $s=n-k$ and $m=\min(k,s)$. The exact maximum number of distinct members is

$$
\boxed{\max_{w}|B(w)|=\max\{0,\min(s+m-1,\ m^2-\max(0,2m-s))\}.}
$$

For example, when $k\ge3$ and $n\ge2k$ this simplifies to $\min(n-1,k^2)$. There are at most $n-1$ occurrence intervals in total for $n>0$.

## What the list tells us

```python
from Transversals.basis import basis, shortest
assert basis("axbaxcxb") == [((0, 3),), ((2, 4),)]
assert basis("aaabaaaa") == [((4, 8),)]
proof = shortest("axbaxcxb")
assert (proof.start, proof.stop, proof.marks) == (2, 4, (0, 6, 7, 5))
```

Intervals are zero-based, with exclusive stops. Each tuple lists all occurrences of one factor. The first example has two minimal failures, `axb` and `ba`. Marks at 0, 6, 7 and 5 miss `ba`. In a tie the algorithm takes the leftmost shortest occurrence. The empty list certifies that every choice works.

Minimality here is under **substring containment**. It differs from minimizing the sets of positions covered by factors. For instance $B(010001)=\{10,00\}$. Marks at 1 and 2 meet both words but miss `001`. So the list does not in general verify a *given* transversal. Also a good factor can contain a bad one, as the whole word does whenever the list is nonempty.

## Finding a linear set of candidates

Write $f(x)$ for frequency. A factor is good precisely when the union of its occurrence intervals contains every occurrence of some letter. Otherwise choose one uncovered position per letter. This is the [coverage test](Coverage.lean) used in the [earlier yes/no algorithm](linear.md).

Rank the letters by increasing frequency, breaking ties in a fixed order. At each position of $x$ read a right row starting there, stopping just before the next letter of rank at most that of $x$, or at the boundary. Define left rows by reflection. For $x$ let $r$ and $\ell$ be the respective lengths of the common prefixes over **all** its right and left rows. Both include $x$.

### First differences

Emit the prefix of length $r+1$ of each right row long enough. Do the same on the left with $\ell+1$, translating intervals back to the original orientation.

Every emitted word is bad. Indeed a rightward candidate starts with $x$ and all subsequent letters have higher rank, so every occurrence is a row prefix. For this particular candidate at least one row fails to match. The rows for $x$ are disjoint, leaving an uncovered occurrence of every common-prefix letter in the failing row. A new letter can be covered only at the last cells of successful prefixes, fewer than $f(x)$ cells. Its frequency is at least $f(x)$. The reflected proof is identical.

Let $t\in B(w)$ and take its least-ranked letter $x$. If it occurs only once in $t$, each side including $x$ is a row prefix. If both sides fit within the common parts, the word occurs around every $x$ and is good. Otherwise it contains an emitted factor, so minimality forces equality.

### Repeated least letter

Suppose $t$ contains at least two copies of $x$. Consider consecutive copies bounding $xUx$ inside $t$ and put $d=|U|+1$. The row starting at the first copy has length exactly $d$ and the left row starting at the second has the same length. If $r<d$ or $\ell<d$, one of the first differences is a **proper** subfactor of $t$. Thus $r=\ell=d$. Every such gap is identical. Every $x$ in $w$ has $U$ on both sides, and no two copies are closer than $d$.

The flanks in $t$ before its first and after its last $x$ have length less than $d$, again by the first-difference test. Consequently *every* occurrence of the middle word from first to last $x$ extends by those flanks. If that middle word were good, so would be $t$. Minimality forces empty flanks.

For each letter with $r=\ell=d$, split its sorted positions into maximal chains of consecutive distances $d$, counting isolated positions as chains of size one. Let $c$ be the smallest chain size. Emit every window of $c+1$ vertices of one chain, including the intervening letters, from its first vertex through its last. If no such window exists there is nothing to emit.

To check this rule, a window of $h\ge2$ vertices spells $x(Ux)^{h-1}$, with $U$ the common intervening word whenever a step exists. Every occurrence is such a window. For $h\le c$ every $x$ belongs to some window and the factor is good. For $h>c$ a shortest chain contributes no covered $x$. The first $d$ cells of the right row at any of its vertices are completely uncovered. Indeed a window reaching those cells from the left would cover the vertex, and none can start strictly inside the following $U$. These cells contain every letter of the window, proving badness. Larger windows contain one of size $c+1$. This proves completeness and soundness of the candidate list.

## Why the endpoints suffice

A repeated least letter gives the equal endpoints $x,x$ and at most one word for that letter. All interior letters other than $x$ have strictly larger frequency, since the $x$ rows each contain the intervening word $U$ and there is also a copy of $U$ before the first $x$. In the single-occurrence case the rarer endpoint in rank and its side determine the common prefix. The other endpoint fixes the last cell. This proves injectivity for ordered pairs.

We need a stronger fact for distinct endpoints. Orient the word so the least letter comes first and write $t=xUy$. Every $x$ starts $xU$, but at some $x$ that prefix fails to extend to $xUy$. In this failing copy mark the **first** position of each letter $z$ of $U$. No occurrence of $Uy$ can cover that position.

* Starting at or before the failing $x$ would include $x$, absent from $Uy$.
* Starting just after $x$ is the failed extension.
* Starting later puts $z$ at an offset earlier than its first appearance in $Uy$.

The proper suffix $Uy$ is good. Its only possible fully covered letter is therefore $y$, and $y$ is absent from $U$. Every $y$ ends a copy of $Uy$. Those copies are disjoint. Each letter of $U$ occurs in all $f(y)$ copies and also at the uncovered position above. Its frequency is strictly greater than both endpoint frequencies. [Lean](Basis.lean) proves the failed-position and endpoint implications.

Two distinct minimal factors cannot have nested occurrence intervals. If they overlap by at least two cells, each has an endpoint strictly inside the other. The frequency comparisons force equality throughout, possible only for two equal-endpoint words with the same repeated letter. Injectivity excludes this. In particular the sum of lengths of the distinct factors is at most $n-1+|B(w)|$ for nonempty $w$, by charging the adjacent pairs of one occurrence each. Copies of the *same* word can overlap heavily.

## Sharp length

For distinct endpoints select two disjoint copies of $Uy$ and two positions of $x$ outside them. Both endpoint frequencies are at least two, since a singleton in a factor makes it good. This uses $2|t|$ cells. Each other letter has an additional position, by the failed-copy argument for letters in $U$ and by absence otherwise.

For equal endpoints there are at least $2c+1$ vertices, counting a shortest chain and a longer one. Their disjoint length-$d$ row prefixes use at most $d$ distinct letters. Thus

$$
n\ge(2c+1)d+k-d=2cd+k=2|t|+k-2.
$$

This proves the bound in both cases. A unary word always works. For $h=\lfloor(n-k+2)/2\rfloor\ge2$ and $k\ge2$, take two runs of $a$, of lengths $h+((n-k)\bmod 2)$ and $h-1$, separated by the other $k-1$ letters once each. The sole minimal failure is $a^h$.

## Sharp number of distinct words

Let $q$ letters occur at least twice. There are $s+q$ cells belonging to them. All minimal failures lie entirely in these cells, have length at least two, and have different starts even when counting all occurrence intervals. Thus there are at most $\max(0,s+q-1)$ intervals. At least $\max(0,2q-s)$ of the $q$ letters occur just twice. None can supply a diagonal pair, since a factor containing both its copies is good. The ordered pair bound becomes $q^2-\max(0,2q-s)$. Both bounds are nondecreasing for integers $0\le q\le m$, proving the upper estimate.

Here are [matching constructions](basis_extrema.py). Use $m$ repeated letters, then append the remaining $k-m$ singletons. They leave the status of factors over the original letters unchanged. The target length on the repeated letters is $N=s+m$.

* For $m\le1$ the maximum is zero. For $m=2$, use `0110` at $N=4$, `01100` at $N=5$, and `001101` followed by $N-6$ zeros thereafter. These realize two, three and four bad bigrams respectively.
* For $m\ge3$ start with the cycle $0,1,\ldots,m-1,0$ followed by its reverse, sharing the joining zero. Omit the very last zero for even target lengths up to $m(m-1)+1$. Each letter occurs at least twice. Every non-neighbor unordered pair on the cycle permits a two-edge excursion $x,y,x$ inserted at $x$. Insert as many of these distinct excursions as needed. This realizes every length from $2m$ to $m(m-1)+1$ with distinct directed bigrams and no loops.
* After all loopless edges, add one loop at each letter, using zero last at the final position. A doubled letter then occurs at least three times. Up to length $m^2+1$ every adjacent pair is still unique and bad. For still longer words keep extending the final zero run. A zero outside the run stays isolated, and each other bigram stays bad.

In each case the number of distinct bad bigrams attains the upper estimate. All are minimal since single letters are good.

## Implementation and verification

A monotone stack finds each row length. For a common prefix take the minimum of the shortest row and the common prefix length of the untruncated suffixes at the letter's positions. Those suffixes are consecutive in suffix order, so the minimum adjacent LCP within that group suffices. For a singleton use its row length directly. Repeat on the reversal. The implementation uses [DC3](https://www.cs.helsinki.fi/u/tpkarkka/publications/jacm05-revised.pdf) and the [Kasai scan](https://users.ime.usp.br/~cris/aulas/19_1_6957/KasaiLAAP2001-LCP.pdf). Both are standard linear-time algorithms.

There are at most $3n$ emitted intervals. Keep the smallest exclusive end per start, then sweep starts right to left, retaining a candidate only if its end is strictly smaller than every end seen at a later start. This removes exactly the intervals properly containing another candidate. Every bad subfactor contains a minimal bad factor and the list contains **all** occurrences of every minimal one. Thus the survivors are exactly the desired intervals. Two stable bucket passes group them by endpoints. A difference array over a shortest group finds uncovered positions even when its copies overlap. Choosing one such position per letter supplies the certificate.

Run `python3 -B Transversals/basis_check.py --extended` from the repository root. [The tests](basis_check.py) form literal coverage masks for every substring, independently enumerate marks on short inputs and check both sharp bounds. The [Lean file](Basis.lean) verifies local lemmas, including two arithmetic steps. The classification and algorithm are hand proofs. See the [dated log](../research/log/2026-12-30.md#1644-utc05--minimal-missed-factors) for prior work and scope.
