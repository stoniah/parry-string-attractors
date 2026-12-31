# Counting attracting pairs from the gaps

31 December 2026 · [Algorithm](pair_cells.py) · [Literal checks](pair_check.py) · [Lean reduction](PairCells.lean) · [Three-mark theorem](factors.md)

A pair of positions attracts a word if every distinct nonempty substring has some occurrence containing one of the positions. Let $p>q\ge1$ be integers. In a word with $m$ ones put $a,b\in[0,p]$ zeros at its ends. The $m-1$ internal zero runs are specified by a binary code $c$, a 0 giving length $p$ and a 1 length $q$. We require at least one internal short run and at least one full long run, possibly exterior. Write $W=0^a1\varphi_{p,q}(c)0^b$ with $\varphi_{p,q}(0)=0^p1,\ \varphi_{p,q}(1)=0^q1$. We allow adjacent short runs.

**Theorem 1.** From this description one can count all unordered attracting pairs and find an example if one exists in deterministic $O(m^2)$ time and $O(m\log(2m))$ space in words. The algorithm uses arithmetic and comparison on indices and counts of $O(\log(2mp))$ bits. It works without expanding the long runs. For each fixed code, partitioning the four parameters by a constant number of affine comparisons makes the count affine on each part. In particular existence is constant on each part.

For a promised [Parry factor](factors.md), this resolves whether three marks are necessary even beyond the [shortest examples](delayed.md). Parse its runs. With both complete lengths present, zero returned pairs means exactly three marks. Otherwise there is always a solution of size at most two. A word with one one needs only that one and a mark on a longest run. With at least three ones and equal gaps the periodic case applies since no two short gaps can be consecutive. For two ones, let the gap length be $g$. If $a,b\le g$, mark the second one and the first gap zero. Single-one patterns at the first one with positive right padding meet that zero, and the rest fit at the second. Otherwise reflect to put the longest exterior run on the right. Mark its first zero and the second one if $a\le g$, the first one if $a>g$. In the first case every first-only pattern fits at the second one. In the second case a second-only pattern with no right padding fits at the first one. Unary cases are immediate. Reading an explicit word costs an additional linear scan. The theorem does not count triples.

## From arbitrary lengths to a bounded list of tests

Any attracting pair contains a one and a zero by the singleton tests. The zero must lie in a full long run by testing $0^p$. It then covers all pure zero substrings. Any substring containing ones has an internal code of $k$ complete gaps, including the empty code, with $l,r$ zeros beyond the first and last one. Every occurrence has exactly that code, with enough zeros before and after it.

It suffices to take

$$
l\in\{0,q+1,a+1\}\cap[0,p],\qquad
r\in\{0,q+1,b+1\}\cap[0,p].
$$

Round each padding down to the largest listed value at most itself. This preserves the set of possible starting **one indices** since the capacities on the left are $p,q,a$ and on the right $p,q,b$. Any hit in the smaller span is still a hit after restoring its paddings. [Lean](PairCells.lean) proves this equivalence for all gap arrays under these capacity hypotheses, with the hit predicate in gap coordinates. It takes the translation between words and those coordinates as given.

Number the zeros in a full long run from 1 to $p$. A suffix of length $l$ contains zero $t$ if $t>p-l$ and a prefix of length $r$ contains it if $t\le r$. Cut each such run after the distinct indices in $\{p-l\}\cup\{r\}$ over the lists. These include 0 and $p$. Each nonempty cell consists of indistinguishable mark positions. Each one forms its own cell. The global list has size $O(m)$.

Fixing the weak orders of the listed paddings against the capacities on their own side, of the cuts against each other, and of $a,b$ against $p$ determines exactly the same cell pairs for any fixed code. Only positive cell sizes enter. They are differences of two affine expressions. Each admissible pair contributes the size of its zero cell since its other mark is a particular one. This proves the parameter assertion, including ties.

## Counting without a cubic scan

First reject if there are more than $2(k+1)$ distinct codes of length $k$ for any $k$. Each unpadded code between $k+1$ ones must have a hit. For any mark at most $k+1$ starting ones give such a hit. Test this by refining start lists one symbol at a time, dropping exhausted starts and splitting on long versus short. The total size of lists at each depth is at most $m$. This costs $O(m^2)$.

Fix one of the at most nine padding choices. Start again with just the one indices admitting $l$, in text order. At depth $k$ in each class retain as active the starts also admitting $r$ at their new end. If nonempty they give one substring test, whose support is the union of the corresponding closed cell intervals. These endpoints are available in constant time by the fixed cuts. Merge in start order and record the complementary intervals in the cell list.

One omission is essential for the time bound. Along a chain of identical nonempty start lists, a test with every start active is needed only the first time this happens. Each later full test contains the earlier union. A proper nonempty active subset is possible only at the last node of that chain. Otherwise every start extends by the same next gap and hence has the same right capacity. The code passes a Boolean along an unchanged list and resets it at any split or loss. All lists used for this refinement keep the starts that fail the right test.

For $K\le k<2K$ with $K$ a power of two, there are $O(K)$ retained tests. To see this, truncate the trie of starts at depth $2K$, including a separate terminal at every shorter suffix. There are at most $2(2K+1)$ different length-$2K$ codes by the rejection test, and at most $2K$ shorter suffixes. The left filter only removes starts. After contracting chains of unchanged lists, a tree with that many leaves has $O(K)$ nodes. Each list gives at most two retained tests. This also covers $2K\ge m$. Depth zero has one class.

Every nonempty component of the union contains at least $k+1$ one cells. Thus each complement has $O(m/K)$ intervals in this band. An ordered pair fails the test exactly on the Cartesian square of this complement. Sweep the first coordinate, opening and closing an event for each complementary interval. An event refers to the same stored list of second-coordinate intervals and adds or subtracts one over each via a difference array. Scan the array at each zero cell and add its weight once for every one cell with zero failures. The example uses the first position of a successful zero cell.

The band stores $O(m)$ intervals and events, and performs $O(K(m/K)^2)$ constant-time range operations. Summing over dyadic $K$ costs $O(m^2)$ operations and $O(m\log(2m))$ words, including the depth-zero cost and the row scans. The code refines lists directly, without storing an uncompressed trie. The small dictionary keys in the layout belong to tables of bounded size.

## Three regimes for tight images

For a mixed binary word $v$ take $1\varphi_{p,q}(v)$, deleting the initial delimiter if $v$ starts with 0 and the final delimiter if it ends with 0. Call this $T_{p,q}(v)$. Each deleted delimiter leaves a full outer long run. Every short label gives an internal short gap.

**Theorem 2.** On each of the following three regions the number of attracting pairs of $T_{p,q}(v)$ is affine in $p,q$. Pair existence can only decrease from left to right.

$$
p=q+1,\qquad q+2\le p\le2q+1,\qquad p\ge2q+2.
$$

Here is the complete count rule. Use the same one and long gap throughout a comparison. The only possible positive test paddings are 1 and $q+1$. Whether a test occurs at a given one index is independent of the region. Classify zero offsets by which of these paddings reach them from the two sides. Within a class either all offsets work or none do.

* For $p=q+1$ the two extremes see both large paddings, plus their own small padding. The $p-2$ interior offsets see just both large paddings.
* For $p\ge q+2$ each extreme sees only its own small and large padding. Among interior offsets, $\max(0,2q+2-p)$ see both large paddings, $\min(q,p-q-2)$ on each side see just its large padding, and $\max(0,p-2q-2)$ see neither.

All multiplicities are affine on the given regions. For existence in the last region, either extreme dominates every interior offset on its side. In the middle region add one offset seeing both large paddings. In the first region the two extremes suffice and dominate all these choices. This proves monotonicity of existence, including cases with a missing small test. It does not imply monotonicity of the count. For instance $T_{p,q}(01)=0^p10^q1$ has $p$ pairs.

All four possible existence profiles occur. The entries below are counts for $q=1$ and $p=2,3,4$ respectively, found by [literal enumeration](pair_check.py). In particular $p=3,q=1$ is in the middle region.

| Parent | Unit difference | Middle | Wide |
|---|---:|---:|---:|
| `01` | 2 | 3 | 4 |
| `1001` | 4 | 0 | 0 |
| `00110` | 4 | 2 | 0 |
| `001011` | 0 | 0 | 0 |

The last two examples contain `11` and illustrate the general theorem. The parent `10000101001` also gives $(4,2,0)$ without adjacent ones, but its three different gap lengths preclude a Parry occurrence. The function `signature` interpolates each formula from two points on the first line and three affinely independent points in each remaining region. Thus eight small-parameter computations per parent suffice for constant-operation count queries at arbitrary parameters.

## A count monotonicity theorem with fixed ends

**Theorem 3.** Fix $a,b,q$ and a code containing **both** symbols. For $p\ge\max(a,b,q+1)$ the number of attracting pairs is nonincreasing with $p$. It is constant once $p\ge q+2+\max(q,a,b)$.

The marked one must touch a short internal run, by the test $10^q1$. If there is such a run on its right, the test $10^{q+1}$ exists by the complete long gap and cannot use this one. Thus the zero mark lies within the first $q+1$ positions of its run. Record its offset from the left. Otherwise use $0^{q+1}1$ and record the offset from the right. When both sides are short, always take the first convention.

Map a solution at $p+1$ to the same one, same long run and same oriented offset at $p$. The marked run is internal since $a,b\le p$. Every target code with its prescribed paddings at $p$ also occurs at $p+1$. Every occurrence there maps back with the same paddings since these are at most $p$. Internal hits persist. The preserved offset keeps hits from that end and the opposite offset only decreases. The zero still covers $0^p$. The three recorded data recover the original pair, giving an injection.

Above the stated threshold both ends are partial and all the reduced tests have padded lengths at most $D=1+\max(q,a,b)$. A marked zero within $q+1$ positions of its prescribed end lies beyond distance $D$ from the other, since $p-q>D$. The available starts and every hit predicate on these oriented candidates are now fixed. This proves stabilization.

The threshold is sometimes best possible. Take $c=01$, $a=0$, $b=q+1$. It becomes $2q+3$, exactly the point of loss in the [shortest obstruction](shortest.md#lower-bounds). At $p=2q+2$ the third one and zero number $q+2$ in the long gap work. Patterns with only one one and right padding at most $q+1$ fit at the last one if left padding is at most $q$. Larger left padding reaches the marked zero before the second one. Right padding above $q+1$ forces the first one and reaches the marked zero. Multi-one patterns meet the last one or contain the long gap.

## Tests and priority

Run `python3 -B Parry/pair_check.py --extended` and `lean -DwarningAsError=true Parry/PairCells.lean`. The [audit](../Audit2026/parry.md) distinguishes literal tests from the complexity proof.

The [suffix-tree marking equivalence, Lemma 11, p. 5](https://arxiv.org/pdf/1803.01695#page=5) already reduces checks to a shortest representative per edge. The complexity rejection uses the same sliding argument as the substring-complexity bound for [string attractors](https://arxiv.org/abs/1709.05314). The contribution proposed here is the compressed padding reduction, dyadic bound on complement rectangles for counting all pairs, and the parameter laws. The [earlier iterated count](../Sturmian/tight.md) already gives the unit-difference count for parents avoiding `11`, including at depth one. It also handles multiple levels, which are outside the three-region assertion. The previous [one-map criterion](delayed.md#5-an-exact-test-for-one-map) concerns existence for unit differences without adjacent short labels. Searches on 31 December 2026 for minimum pair enumeration, run-length encoded attractors, letter expansion, morphisms and size-two attractors found no exact match. The similarly named [2-attractor problem](https://doi.org/10.4230/LIPIcs.STACS.2024.35) restricts substring length. Priority and optimality of the time bound are open.
