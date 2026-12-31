# Two largest rows and a short path to exposure

31 December 2026 · [Graph and notation](exposure.md#the-graph) · [Lean](Tail.lean) · [Independent replay](../../Audit2026/routes_tail.py)

In [Zheng's auxiliary graph, equations (2)–(4) and §7](https://doi.org/10.5281/zenodo.25117531), a vertex is a **linear** arrangement $z$ of a multiset with minimum $b$ and some letter above $b$. Write $k$ for the number of copies of $b$, $h$ for the number of larger occurrences and $p<b$ for the extra marker. Let $\delta$ be undirected distance to a vertex whose first or last symbol exceeds $b$. Let $B$ be the BBWT, $I$ its inverse, $R$ right shift by one. For a marked word $U$, split $I(RU)=DpC$ and set $S(U)=CD$.

**Theorem.** For a nonexposed word the following two tests suffice.

1. If $B(z)$ ends above $b$, then $\delta\le1$.
2. If $B(pz)$ ends in $b$, then $\delta\le4$. When $h$ is even this improves to $\delta\le2$.

In particular **at most three copies of the minimum suffice for a four-edge bound**, with no restriction on the other letters. The same bound holds for arbitrary multiplicities unless the largest suffix of a block above $b$ occurs both as an entire block and as a proper suffix of another block. Both conclusions improve to two edges for even $h$. With four minima and at most two copies of the maximum the bounds are five and three respectively.

The [subsequent block analysis](blocks.md) improves the four-minimum guarantee and extends it through six. These are sufficient distances. A failure of both tests says nothing about the absence of an exposing edge. Neither the general constant-distance problem nor a forward-only diameter bound follows.

## Path and parity

The first test is the [empty cut](exposure.md#three-useful-routes). The marked word $B(z)p$ projects to $z$. Its forward transform projects to $J(B^2(z))$, exposed since $B^2(z)$ starts high and $J$ preserves exposure.

For the second test, the path starts with
$$
z \longrightarrow J(z)=S(pz) \longrightarrow S(B(pz)).
$$
The equality is Zheng's Lemma 4. In detail, for $z=bVb$ we have $J(z)=bI(V)b$. Cutting this after its first $b$ gives $B(I(V)bpb)=bpbV$. The $p,bp$ rows come first and an extra singleton $b$ comes before all rows of $I(V)$ up to identical ties. Moving the first letter to the end now gives exactly $pz$. The next edge uses the reverse orientation of (4). In particular we do not take the full cut of $z$.

If $z$ already starts or ends with $bb$, use [the one- or two-edge fallback](exposure.md#three-useful-routes). Otherwise write $z=bVb$ with $V$ starting and ending above $b$. The marked word $pz$ is one Lyndon word. In $B(pz)$ the first two entries are $b$ and $x$, the last letter of $V$, from the $p$ and $bp$ rows. At least one other row starts with $b$. The earliest such row begins at a full run of $b$'s, since extending a proper part of such a run to the left gives a smaller row. Its predecessor $y$ therefore differs from $b$ and may be $p$. Under test 2 the rotated last column is
$$
L=R B(pz)=bbxy\cdots,\qquad x>b,\quad y\ne b.
$$

With one-based row numbers, stable LF maps the first two rows to 2 and 3. Every other occurrence of $b$ in $L$ has at least two non-$b$ symbols before it and hence maps strictly to the left. Thus no $b$ is fixed. If there are multiple cycles, the final factor before the marker factor in $I(L)$ ends above $b$. Indeed it cannot be a singleton $b$, and a nonsingleton Lyndon word ends above its first letter. Hence $S(B(pz))$ ends high. If there is one cycle, it reads from $p$ and ends in $bb$ by the two LF steps. The projected word therefore ends in $bb$ too. Two further edges suffice. [Tail.lean](Tail.lean) proves this decoding dichotomy directly from the column shape.

For the parity refinement, the sign of the stable LF permutation is $(-1)^{\text{number of strict inversions of the column}}$. Moving the last $b$ across all earlier letters changes the sign by $(-1)^{h+1}$ because precisely the marker and the $h$ larger letters are unequal to $b$. The original LF is a single cycle. If the new one has $c$ cycles, its sign relative to the original is $(-1)^{1-c}$. Thus $c\equiv h\bmod 2$. Even $h$ forces at least two cycles. For odd $h$ the fallback really can occur on this path. With $p=a$, $z=$ `bcbccb` gives $S(B(pz))=$ `bcccbb`.

## Which words can escape both tests?

Take all nonempty suffixes of maximal contiguous blocks of symbols above $b$. Let $T$ be their lexicographic maximum, with a proper prefix smaller. All factors of $z$ begin with $b$ by nonincreasing factor order, so no high block splits. The greatest periodic row of either transform starts with $T$. After a block the next symbol is $b$ in the unmarked cycles. In $pz$ it is also $b$ since $z$ ends in $b$. This makes the initial comparison exactly finite suffix comparison up to ties. A whole-block occurrence contributes $b$ to the last column, a proper occurrence contributes a high predecessor. Hence the only obstruction is a tie in which the winning unmarked row uses a whole block and the winning marked row uses a proper suffix. In particular a unique longest run of the maximum suffices, even if other runs occur.

Here is the exact small-$k$ obstruction. Exclude the two doubled ends first. Write
$$
z=bA_1 b A_2 \cdots b A_{k-1}b,
$$
where the end blocks are nonempty and internal blocks can be empty. For the unmarked comparison factor the list $A_1,\ldots,A_{k-1}$ in nonincreasing Lyndon order over the alphabet of finite blocks. Expanding each block $U$ to $bU$ gives the factors before the final singleton $b$. At a first unequal block, a proper prefix loses because the next separator is smaller than every high symbol, or the shorter word ends. A suffix starting inside a block starts high. This proves the claimed factorization and allows comparison of tied $T$ rows by the periodic block sequences **after** their blocks. In the marked comparison the following sequences are finite, with exhaustion smaller since the terminal $b$ is followed by $p$.

* For $k=2$ there is one block. For $k=3$ a mixed tie needs $T$ and $XT$ with $X$ nonempty and $XT<T$. If $T$ comes first it wins the marked comparison. Otherwise the two blocks form one Lyndon factor and the proper occurrence wins the unmarked comparison since $T>XT$. Either way a test applies.
* For $k=4$ abbreviate the blocks by $A,D,C$. **Both tests fail exactly when**
  $$
  A=T,\qquad D=XT,\quad X\ne\epsilon,\qquad D<C\le T .
  $$
  If $A=T$, the first block is a singleton in block factorization and its periodic continuation is $T^\omega$, unbeatable. Equal continuations cannot come from a proper occurrence. In marked order the last block cannot beat the first. Only the middle block can win properly, and its continuation $C$ beats $D,C$ precisely for $C>D$.

  If $A<T$ and $D=T$, the first two blocks must share a factor. When $C=T$, the list $A,T,T$ is Lyndon and the first occurrence, if proper, wins cyclically by the two following $T$'s. When $C<T$, a proper occurrence in $C$ alone cannot win the marked comparison against $D$. A proper occurrence in $A$ sees $T$ next cyclically while $D$ sees $A$ or $C$, so it wins over $D$.

  Finally suppose $A,D<T$ and $C=T$. If $D$ ends in $T$, it sees $T$ next cyclically, while $C$ wraps to a smaller block. Otherwise a mixed tie needs $A$ ending in $T$. When $A>D$ the factors are $A$ and $(D,C)$, and $A$ beats $C$ since $A>D$. When $A<D$ there is one factor, and $A$ beats $C$ since $D>A$. Equality would make $D$ end in $T$ as well. This exhausts the cases.

Let $d$ be the maximum. In the displayed obstruction both $A$ and $D$ contain $d$. If $C$ ends below $d$, take the edge $J(bVb)=bI(V)b$. Its interior cannot start with $d$ because $B(dU)=B(U)d$ and $V$ ends below $d$. Thus either a doubled end appears or the new first block cannot be $T$ for the new word, whose greatest block suffix still starts with $d$. This proves the extra one-edge cost for four minima with at most two maxima. Three maxima already permit consecutive failures. For $V=$ `edbcccedbe` both $bVb$ and $bB(V)b$ fail both tests, with $B(V)=$ `edbccedbce`. The latter maps to the former by $J$.

**Cost.** A constant number of transformations and scans constructs these witnesses, without enumerating cuts or computing $T$. Explicit rotations, periodic keys truncated to twice the word length, repeated minimum-suffix factorization and stable inversion give conservative $O(|z|^3)$ character work and $O(|z|^2)$ space. See the [audit](../../Audit2026/tail.md) for reproduction, prior work and scope.
