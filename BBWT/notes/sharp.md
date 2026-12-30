# The sharp forward BBWT bound for three exceptional letters

Research draft, 30 December 2026. [Symbolic checker](sharp.py) · [Finite enumeration](sharp_finite.py) · [Second lower-bound check](obstruction_smt.py) · [Log and priority](../../research/log/2026-12-30.md)

Count forward applications of the bijective Burrows–Wheeler transform on words over a totally ordered alphabet. Allow cyclic rotations for free at any stage. For each fixed content, take the maximum shortest distance over **ordered pairs** of its rotation classes.

**Theorem.** Choose $k\ge1$ copies of one letter $p$ and three exceptional letters different from $p$, allowing repetitions among the exceptions. Four calls always suffice. More precisely, the maximum $M(k)$ of these diameters over all twelve order types (equivalently over a fixed alphabet of at least four letters) is

$$
M(k)=\begin{cases}
2 & k=1,\\
3 & 2\le k\le20\ \text{or}\ k\in\{23,24\},\\
4 & k\in\{21,22\}\ \text{or}\ k\ge25.
\end{cases}
$$

The content $a b^k c d$ with $a<b<c<d$ attains this maximum for **every** $k$. The diameter can drop as the repeated letter becomes more frequent. This is a worst-case formula. Individual contents can have smaller diameters, even zero.

**31 December update.** [Audit and priority](../../Audit2026/sparse.md) · [Parity law](parity.md). A direct calculation now gives an infinite family with exact distance alternating between three and four, including a positive fraction at four. The all-pairs upper bound below still uses symbolic verification.

## Proof structure

Relabel the letters by their ranks. There are twelve types, since the sorted exceptions have multiplicity patterns $3$, $2+1$, $1+2$ or $1+1+1$, with respectively two, three, three and four possible positions for $p$.

The [previous proof](four-steps.md) gives four calls for nine types and the exact formula above for the single type $p=b$ with exceptions $acd$. This gives the lower bound for $M(k)$. We prove four for the last three types below. For $1\le k\le24$, [direct enumeration](sharp_finite.py) checks all twelve types, giving the stated smaller maxima where applicable. These arguments together cover every positive multiplicity.

The finite computation chooses all permutations of the three exceptional letters and all weak compositions of $k$ into their three following gaps. It rotates the **whole word** to its least conjugate and removes duplicates, including periodic words. For each class it applies the [reference transform](../verify.py) at every cut. Starting with singleton sets, each round replaces the reachable set of each vertex by the union of the previous sets of itself and its successors. The first round in which all sets are full gives the diameter. This checks 13,169,952 ordered pairs across the 288 type and multiplicity combinations.

## The remaining three types

Use the [affine gap lemma](three-exceptions.md#1-why-finitely-many-samples-describe-every-length) and its exact relation $R$ for a single forward call, including all cuts. A state is a cyclic exceptional order and three nonnegative gaps **after** its letters, of sum $k$. In the three types considered here, choosing the lexicographically least rotation of the exceptional order fixes the gap coordinates uniquely. Write $F(X)=X\cup R(X)$ and $P(X)=X\cup R^{-1}(X)$. Preimages describe sources that can reach a set by forward moves. No inverse moves are used in paths.

Each center is specified by an exceptional order with two fixed gaps. The remaining gap is determined by $k$. For instance `abb*01` represents order $abb$ with gaps $(k-1,0,1)$ for bulk $c$. The [lists of centers](sharp.py) use only fixed gaps in $\{0,1,2\}$. From now on both endpoints have $k\ge15$, so all these centers exist.

| Bulk | Exceptions | Centers | Groups checked |
|---|---|---:|---:|
| c | abb | 5 | 3 |
| a | bcd | 17 | 26 |
| d | abc | 12 | 14 |

### Grouping centers by the targets they miss

For each center family $H_i$, let $B_i$ be the set of targets of total at least 15 left over after removing $F^2(H_i)$. A superset of this remainder also works. In particular, if $y\notin B_i$ and its total is at least 15, the center of that total reaches $y$ in at most two moves.

Take the inclusion-maximal sets of indices $I$ for which $\bigcap_{i\in I} B_i$ is nonempty in the target universe. For every such $I$, form the **group** $G$ of all centers with indices outside $I$. For any target $y$, its set of missed indices $\{i:y\in B_i\}$ lies in some maximal $I$. Thus **every center in the corresponding group reaches $y$** at that total. The group may depend on the target.

The checker builds these maximal sets by intersecting the $B_i$ within each target order. It branches on including or omitting the next index. If the intersection is empty the inclusion branch is impossible. If the current region lies in $B_i$, adding $i$ cannot shrink it, so omitting $i$ is unnecessary for maximality. A branch whose entire possible index set lies in an already realized set can be discarded. Maximality is taken over both orders where there are two.

### Reaching a group from every source

For each group $G$ the checker verifies the integer-set inclusion

$$
\{x:\text{sum of gaps of }x\ge15\}
\ \subseteq\ P^2\!\left(\bigcup_{i\in G} H_i\right)
$$

within the legal state space. It first forms the union and takes one preimage with the option to stay. For the second step it takes preimages of individual pieces of this intermediate set and subtracts them from the source universe in batches. It checks that no source of total at least 15 remains. Omitting expensive pieces in a coverage test only enlarges the remainder, so this optimization preserves the implication.

Now take any source $x$ and target $y$ of equal total. Choose a group for $y$. In two or fewer calls $x$ reaches some member of this group. The relation preserves the total, so this is precisely the rotation class of that center at the required multiplicity. Two more calls suffice to reach $y$. Together with the finite check this proves the theorem.

## Cross-checks and limitations

Both variants of the symbolic verifier use [isl](https://libisl.sourceforge.io/user.html). One generates the affine coefficients with Duval factorization and comparisons of concatenations. The other uses successive least suffixes and periodic prefixes. For the new types the finite cross-check also compares the symbolic one-step relation against all literal cuts, then computes graph distances separately.

[An extra check](obstruction_smt.py) addresses the unbounded **lower** bound without importing isl or the earlier relation builder. It independently generates $6\cdot149$ cut descriptions for bulk $b$ with $acd$, using the same mathematical gap lemma. The solver gets three successive choices of a cut description or an identity move with fresh nonnegative spacing variables. For $k=3m+r$, $0\le r\le2$, it asks for a path from

$$
(acd,(m-3,m,m+3+r))\quad\text{to}\quad(adc,(4,0,k-4)).
$$

Z3 finds a path for $k=41$ and certifies unsatisfiability for $m\ge14$. This confirms the infinite obstruction for $k\ge42$. The [earlier direct calculation](four-steps.md#the-first-obstruction) handles the remaining lower bounds.

These proofs are computer-assisted. The Lean developments in this repository do not certify the affine gap lemma, the set operations or the solver answers. A small independently checkable proof certificate for the upper bound remains desirable.

## Reproduction

Run from the repository root with Python assertions enabled. The first two commands need only the standard library. The second runs the earlier exact-diameter calculation. The next group verifies all the upper bounds and the original infinite obstruction. The final two commands run the optional alternative check.

~~~sh
python3 -B BBWT/notes/sharp_finite.py
python3 -B BBWT/notes/four_finite.py

python3 -m pip install islpy==2026.2.2
python3 -B BBWT/notes/four_steps.py
python3 -B BBWT/notes/sharp.py --check 23
python3 -B BBWT/notes/four_steps.py --reference
python3 -B BBWT/notes/sharp.py --reference

python3 -m pip install z3-solver==4.15.4.0
python3 -B BBWT/notes/obstruction_smt.py
~~~

The earlier checker retains its original five-call estimates for the three rows improved here. The new checker defaults to a finite comparison through 14. Its symbolic part always covers the entire range starting at 15.

The [reachability conjecture](https://link.springer.com/article/10.1007/s00224-025-10235-w) concerns existence of paths. [Zheng's question](https://doi.org/10.5281/zenodo.25117531) asks about polynomial forward length. The present theorem gives a sharp answer in one sparse family. See the [dated search](../../research/log/2026-12-30.md) for neighboring results and uncertainty about priority.
