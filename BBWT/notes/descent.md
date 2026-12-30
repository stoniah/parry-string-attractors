# Two transforms do not always give lexicographic descent

Research draft, 30 December 2026. See the [priority review](../../research/log/2026-12-30.md). This addresses [Erjun Shen, Conjecture 3](https://github.com/huberyshen1/bbwt-reachability/blob/1ce64b75276779de5cc824f6cdb5d9a98160c55e/en/manuscript.md#L379-L383) in the 26 November draft. We use its [Corollary 1](https://github.com/huberyshen1/bbwt-reachability/blob/1ce64b75276779de5cc824f6cdb5d9a98160c55e/en/manuscript.md#L98-L112) and its cost convention for this conjecture. This is separate from the unrestricted reachability theorem. Priority is subject to correction.

**31 December update.** [Audit](../../Audit2026/descent.md) · [Forward cost eleven versus one inverse](strict.md) · [Polynomial bounds for fixed patterns](slice.md). The last two results are separate from the original conjecture.

## The finite counterexample

Take $a<b<c$ and write $z=\mathtt{bbbcbccccbcb}$. For $m\ge1$ put $x_m=a^m z$. There is just one rotation with all $m$ copies of $a$ at the beginning, so this is the least rotation. It has the required obstruction form $a^m b^3 c\,w\, b$ with $w=\mathtt{bccccbc}$. The first mismatch against sorted order follows the third $b$, and the word ends in $b$.

**Claim.** For $m=14$, the minimum cost of reaching a lexicographically smaller rotation class is exactly three. This holds even if we restrict moves to forward transforms.

For the lower bound allow both $B$ and $I=B^{-1}$ and free rotations. Starting with the least representative, take all 26 cuts and both transforms at each of two levels. Reduce each answer to its least rotation. This is exhaustive because an arbitrary sequence of rotations is a single rotation, and the next step ranges over all representatives again.

| Number of transforms used | Distinct classes at this level | Least representative |
| --- | ---: | --- |
| 0 | 1 | $x_{14}$ |
| 1 | 52 | $a^{14}\mathtt{bbccbccccbbb}$ |
| 2 | 2,629 | $x_{14}$ |

The least *different* class within two transforms is $a^{14}\mathtt{bbbccbbcbccc}$, which exceeds $x_{14}$. Level two includes returns to the start. We make no minimal-length claim for this counterexample.

For the upper bound, rotate the initial $a^m$ to the end and apply $B$. Each of the trailing copies of $a$ supplies a singleton factor and its row precedes every other row, giving $B(u a^m)=a^m B(u)$ whenever all letters of $u$ exceed $a$. This identity is [Shen, Theorem 2(2)](https://github.com/huberyshen1/bbwt-reachability/blob/1ce64b75276779de5cc824f6cdb5d9a98160c55e/en/manuscript.md#L112-L126). Part (1) also gives the uncut least-run case of F below. The three successive suffixes are

$$
\mathtt{bbbcbccccbcb}
\to \mathtt{bcbcbcbcbccb}
\to \mathtt{bccccccbbbbb}
\to \mathtt{bbbbbccccccb}.
$$

The result starts with five copies of $b$ after the $a$-run. This path works for every $m\ge1$.

## An infinite extension

**Theorem.** For fixed words $z,t$ of length $q\ge4$ over letters greater than $a$, whether $a^m z$ and $a^m t$ are at two-way distance at most two is periodic in $m$ from $m=q+2$ on. A period is $\operatorname{lcm}(1,2,\ldots,q)$. The same holds for the existence of strict two-step descent from $a^m z$.

**Corollary.** For the $z$ above, all $m=14+27720j$, $j\ge0$, require exactly three transforms. The 26-letter example alone and the periodicity proof imply this. A separate finite calculation below gives a smaller period of 3,960 and more such families.

### Proof of periodicity

Distances are between rotation classes. Two classes are at distance at most two exactly when their **closed** one-step neighborhoods meet, since both directions of every edge are allowed. A member of either neighborhood is specified by a circular order of its $q$ high letters (the letters greater than $a$) together with the $q$ gaps immediately **before** them, containing in total $m$ copies of $a$. Equality is tested by considering every cyclic alignment of the high letters, including all alignments if there are repeats.

Assume $m\ge q+2$ throughout the descriptions and comparison. Here is a complete description of each closed neighborhood. Each choice below gives a fixed high order and a family of permitted gap vectors. Write $e_i$ for the unit vector at coordinate $i$ and $\mathbf1$ for the all-ones vector.

**F.** The input itself, forward cuts, and one inverse cut are covered by flexible vectors

$$
v + \sum_{i\in A} n_i e_i,\qquad
v\in\{0,1\}^q,\quad \sum v_i\le1,\quad 1\le |A|\le2,
\quad n_i\ge0,\quad\sum n_i=m-\sum v_i .
$$

For each choice the set $A$ and the vector $v$ are fixed. Every allocation of the indicated total occurs.

* For a cut $D a^m C$ with $z=CD$ and $C$ nonempty, append the Lyndon factor $a^m C$ to the nonincreasing factorization of $D$. The rows starting in $a$ output the last letter of $C$ followed by $a^{m-1}$. The high rows have exactly one output $a$, from the first high letter of $C$. Their relative order is independent of $m$. Two distinct suffixes of $C$ either mismatch among the high letters or one reaches $a$ first. Comparing with a row of $D$ also resolves by the first $a$ at the latest. Thus one gap receives $m-1$ and one receives 1, possibly in the same gap. For $C$ empty, the $a$'s are singleton factors.
* For a cut $a^r z a^{m-r}$ with $1\le r\le m$, the singleton rows come first. The output begins with $a^{m-r}$, the last letter of $z$, and $a^{r-1}$. The high rows are independent of $r$ and have one output $a$. The two variable amounts exhaust all allocations of $m-1$ across the two sides of the indicated high letter.
* The input itself has a single gap of size $m$. The inverse cut with $d=1$ below has this form too.

**D.** For each inverse input $L=D a^m C$ with $z=CD$ and $2\le d=|D|<q$, there are exactly $d$ positive gaps, each $\lfloor m/d\rfloor$ or $\lceil m/d\rceil$. Their locations, choice of rounding, and high order depend only on $m\bmod d$.

Indeed, use one-based inverse LF on $L$. Rows $i=1,\ldots,m$ map to $i+d$. The first $d$ rows therefore head chains that end at the first $d$ high rows. Counting $a$-rows in each chain gives the rounded lengths. The assignment of chain heads to the terminal high rows depends only on the residue. The remaining $q-d$ high rows are chains by themselves. Each high row points to a chain head by stable matching with $D$ and $C$, independently of $m$ when high rows are indexed relative to $m$. A cycle begins at its least row, hence at a chain head. The order of the heads is fixed, so the order of the cycles by decreasing minimum is fixed as well. In the decoded text each chain ends with one high letter. This proves the description, also giving the single-gap case $d=1$.

**Q.** The remaining inverse inputs are $L=a^\ell z a^r$, $\ell+r=m$, including both endpoints. For each fixed residue $s=r\bmod q$, their vectors are exactly

$$
h\mathbf1+v+\ell e_i,\qquad
r=qh+s,\quad 0\le s<q,\quad
v\in\{0,1\}^q,\quad \sum v_j=s,\quad h,\ell\ge0 .
$$

The high order, $v$ and $i$ depend only on $z,s$. To see this, the first $\ell$ rows are singleton cycles, so $I(L)=I(z a^r)a^\ell$. On the remaining rows inverse LF maps $j$ to $j+q$ for $1\le j\le r$. The chains now start at $1,\ldots,q$, even when $r<q$. Each ends at a high row and has $h$ or $h+1$ low letters. A high row maps to its matched position in $z$. The same chain-head argument determines the reading order from $s$ alone. The extra $\ell$ letters go in the gap before the first high letter of this reading, upon joining the ends.

### Comparing the vectors

Fix a cyclic alignment with matching high letters. The following cases show that feasibility of equality from $m\ge q+2$ depends on at most one modulus at a time.

* **F against F.** Some gap must be at least two, hence variable on both sides. Check the prescribed coordinates and lower bounds. If they agree wherever required, set other common variable gaps to their minimal allowed values and put the rest in one common variable gap. Each minimal or prescribed value is at most one. This works at every such $m$.
* **D against D.** Equal support size forces the same $d$. For a fixed residue, changing $m$ by $d$ adds one to every positive gap in each vector, preserving equality and inequality.
* **F against D.** A D vector has at least $\min(d,m-d)$ entries greater than one. Since $m\ge q+2$ and $d\le q-1$, only $d=2$ can fit the two variable gaps. Both large entries must use those gaps. Feasibility is preserved when changing $m$ by two, since both entries remain at least two, and the others stay zero.
* **Q against F.** F has support at most three. Hence $h=0$ in Q, since $q\ge4$. For fixed $s$ this leaves one variable gap of size $m-s+v_i$ and other prescribed bits. The large gap must be variable in F. Feasibility is now independent of $m$.
* **Q against D.** The missing gap of D forces $h=0$. Now Q has only one entry greater than one, whereas D has at least two.
* **Q against Q.** Write the second parameters as $h',v',\ell',i',s'$. If $i=i'$, equality away from $i$ forces $|h-h'|\le1$. Reduce both by their minimum. When the two remaining heights are 0 and 1, the height-1 vector has zero bits everywhere outside $i$, so its residue is at most 1. Thus both reduced choices satisfy $qh+s\le q+1$ and $qh'+s'\le q+1$. The common distinguished gap then agrees automatically by total size, for every $m\ge q+2$. If $i\ne i'$, a third coordinate still forces $|h-h'|\le1$. Looking at $i$ and $i'$ gives $\ell,\ell'\le2$. Holding these two extras fixed, increasing or decreasing $m$ by $q$ adds or subtracts one from both heights, preserving equality. The heights stay nonnegative throughout the stated range since $m-\ell,m-\ell'\ge q$.

Taking the union over cuts and alignments proves the pairwise assertion. Any smaller representative with the same counts must begin with all $m$ copies of $a$, since stopping earlier gives a larger word. It therefore has the form $a^m t$ with $t<z$. The finite union over these $t$ proves the descent assertion. $\square$

## Residue calculation for this suffix

There are 47 earlier suffixes $t$ with six copies each of $b,c$. The comparison proof allows checking all success residues by taking $14\le m\le25$, since this hits each residue for every possible individual modulus. [period.py](period.py) forms the neighborhoods by the actual transforms. It tags each intersection by the modulus justified above, using 1 for the constant cases and 12 for all Q versus Q pairs. An entry in **any** row suffices for descent within two steps.

| Modulus | Successful residues of $m$ |
| ---: | --- |
| 6 | 4 |
| 8 | 0, 1, 2, 3, 4 |
| 9 | 0, 3, 4, 7, 8 |
| 10 | 0, 6, 8 |
| 11 | 2, 5, 6, 9 |
| 12 | 0, 3, 5, 7 |

All other rows are empty. This leaves 182 residue classes modulo 3,960 requiring three transforms. The first failures starting at $m=14$ are $14,23,37,47,69,95,109$. These also agree with independent direct path enumeration at every $14\le m\le150$.

### Two sharpness checks added 31 December

**Least eventual period.** For the two-way predicate that the minimum cost of descent is three, 3,960 is minimal. For primes $p=2,3,5,11$ respectively, take failures $m=14,37,14,23$. Adding $3960/p$ gives successes $1994,1357,806,383$ by rows 8, 9, 10, 11 respectively. Each difference persists arbitrarily far by periodicity. Any other eventual period induces a translation preserving the residue set modulo 3,960. If its gcd with 3,960 were proper, the subgroup it generates would contain $3960/p$ for some such prime. The four tests exclude this.

**Uniform threshold.** The onset $q+2$ cannot be replaced by $q+1$ for every $q\ge4$ in the pairwise theorem. With $a<b<c<d<e$, take $q=4$, $z=\mathtt{dbec}$, $t=\mathtt{dcbe}$. At $m=5$ the images $B(\mathtt{aaadbecaa})=\mathtt{aacaadeab}$ and $I(\mathtt{cbeaaaaad})=\mathtt{aadeabaac}$ are rotations. At $m=17$ the two closed one-step neighborhoods are disjoint by [exhaustion](../../Audit2026/descent_check.py). The difference is $\operatorname{lcm}(1,2,3,4)=12$. This sharpness example concerns pairs, without implying sharpness for descent or for larger $q$.

## Verification and limits

From the repository root, with the Lean toolchain in the project and Python 3.10 or later, run

```sh
lake build BBWT
lake env lean -t0 -DwarningAsError=true BBWT/notes/Descent.lean
python3 -B BBWT/notes/descent.py
python3 -B BBWT/notes/period.py --direct 150
python3 -B BBWT/notes/check_period.py
```

[descent.py](descent.py) checks the finite example without the repository's transform module. It computes the forward transform by sorting periodic rotations and checks every proposed inverse by applying the forward transform. [Descent.lean](Descent.lean) separately covers arbitrary paths with rotations before, between and after transforms. The checker validates each candidate in either direction by checking its LF cycles against the formal inversion theorem. Its soundness does not depend on the algorithms used to propose candidates.

For $m=14$, Lean proves the obstruction form, the three-forward-step witness and the impossibility of descent at cost at most two. The last statement uses `native_decide` for the finite Boolean computation, so its axiom report includes `Lean.ofReduceBool`. The checker soundness theorem, obstruction form and three-step witness use only standard Lean foundations. The periodicity theorem and residue table are separate hand and computational arguments. They are outside the Lean proof.

[check_period.py](check_period.py) predicts the output for each cut from a shorter run using the F, D and Q formulas. It agreed with direct computation on 34,616 directed cuts across 547 words, including all binary suffixes of lengths 4 through 7 at sampled run lengths, larger alphabets, and the seven listed failure lengths.
