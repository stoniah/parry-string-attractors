# How many smallest attractors can a period-doubling factor have?

30 December 2026 · [Finite proof and checks](triple_counts.py) · [Earlier size classification](factors.md) · [Discovery experiment](triples.py) · [Research log](../research/log/2026-12-30.md)

Write $D=0100010101000100\cdots$ for the fixed point of $0\mapsto01,\ 1\mapsto00$, indexed from one. A string attractor marks positions so that every distinct nonempty substring has at least one occurrence meeting a mark. Write $N(w)$ for the number of distinct **minimum-cardinality** attractors of $w$. We count unordered sets.

**Theorem.** For $h=2^k$, $k\ge0$, the maximum of $N(w)$ over all factors $w$ of $D$ with $16h\le |w|<32h$ is

$$
\boxed{h(12k^2+78k+106)+\frac{14(-2)^k+7}{3}.}
$$

There is a unique maximizing word. It has length $28h-3$ and occurs at position $42h+2$. Its minimum attractors have size three. For example, at $h=4$ the maximum is 1,261, attained by $D[170..278]$. Thus the largest count for lengths **up to** $n$ has order $\Theta(n\log^2 n)$. The upper bound follows by dyadic blocks and the lower bound by taking the last complete block.

The proof below uses finite computations over small words and 364 states. It also proves the [first-row conjecture](https://github.com/stoniah/parry-string-attractors/blob/9b0eff4778b278b2ce9a724c0d8ee7b595095eeb/PeriodDoubling/triples.py).

## Four families

By [the classification](factors.md), the words in the block that require three marks are obtained as follows. Pick a row with seed $s=D[p..p+c-1]$, take the **core** $D[ph..(p+c-1)h]$ and add $x$ letters on the left and $y$ on the right, where $0\le x,y\le2h-2$. Denote the longest word in each family, with $x=y=2h-2$, by $W_i(h)$.

| $i$ | $p$ | $c$ | $s$ | $N(W_i(h))$ |
|---|---:|---:|---|---|
| 1 | 48 | 17 | `00100010101000100` | $h(6k^2+36k+44)+2$ |
| 2 | 8 | 17 | `10100010001000101` | $h(12k^2+64k+60)+(8(-2)^k+19)/3$ |
| 3 | 6 | 21 | `101010001000100010101` | $h(12k^2+70k+76)+(2(-2)^k+22)/3$ |
| 4 | 44 | 25 | `0010001000101010001000100` | $h(12k^2+78k+106)+(14(-2)^k+7)/3$ |

We prove three assertions.

1. Within each family **every** attractor is preserved in absolute positions under extensions of either flank up to the allowed maximum.
2. The table gives the exact counts at maximal flanks.
3. Shortening either maximal flank loses at least one triple.

Row 4 then wins by direct subtraction, even bounding the oscillating terms by their absolute values. All other words in the block have at most 44 minimum pairs by the classification, and there are no unary words of these lengths.

## 1. Substrings at dyadic scales

We use $D[2i-1]=0$, $D[2i]=1-D[i]$, or equivalently $D[i]=v_2(i)\bmod 2$. There is no `11`. Every `000` starts odd, since an even start would project to `11`. Every `00` lies in a triple of zeros in $D$, since its even position is flanked by zeros. There is no `0000`.

A test asks for a mark in the union of the occurrence intervals of a particular substring. The following is an exact list of tests in any interval under consideration. Only test words that occur there.

* At scale one test `0`, `00` and `000`.
* At each scale $d=2,4,\ldots,h$ take a parent word $v=D[u..z]$ and paddings $0\le a,b<d$. The occurrence interval of its lift is
  $[du-a,dz+b]$.
  For $d<h$ take $v$ in `0`, `00`, `000`. At $d=h$ take **all** $v$ containing a zero. At any $d\ge4$ with parent `0` require $\max(a,b)\ge d/2$.

For $h=1$ we simply enumerate the four words. Assume $h\ge2$ in what follows. In each lifted test, use **all** occurrences of the same $v$ with the specified padding that fit inside the interval.

**Why the list works.** Any substring containing a one has forced parity alignment because every one occurs at an even position. Read its even positions and complement them. This gives a parent containing zero, together with two bits specifying the outer zeros. Repeat while the parent contains one and the scale is below $h$. The padding bits accumulate to $a,b$, with the first projection contributing their least significant bits. Each projection is lossless with the bits recorded. If the last parent is a single zero and $d\ge4$, its first expansion must include a zero besides the central one, giving the half-scale restriction. Conversely, for any listed lift the first expansion contains a one, and when another expansion is needed it also contains a zero. Subsequent expansions of a mixed word remain mixed. Thus each stage forces alignment. This proves that the lifted intervals describe exactly all occurrences of the test word.

### Extension inside one family

The [independent repeat argument](../Audit2026/triples.md#an-alternative-proof-of-extension) gives a shorter proof of this step for arbitrary sets of marked positions. It includes a [Lean implication](Peak.lean).

It suffices to show that in a larger interval every test contains, as a subset of its union of positions, the union for some test word occurring in the core. An attractor for the smaller interval already meets that latter union in the larger interval, using an occurrence in the smaller one.

At every scale below $h$, all the listed words with any padding occur in the core. Indeed `000` has a center at each index $4\bmod 8$, and the core spans at least 32 grid spacings at those scales. At the top scale a singleton parent zero can likewise be placed strictly inside the seed.

For the other top tests we give the complete finite reduction. Number the seed positions $0,\ldots,c-1$. The surrounding letters at $-1,c$ are both zero. Without left padding the first available parent index is $l=\lceil-x/h\rceil\in\{-1,0\}$. With a given positive padding $a$ it becomes $l'=\lceil(a-x)/h\rceil\in\{l,l+1\}$. Define $r,r'$ the same way on the right, counting backwards from $c-1$. Thus there are only four possible pairs per end.

For each of the $4\cdot4\cdot4=64$ choices of seed and pairs, `core_lemma` does the following.

* Use flags $e,f$ indicating whether we keep the given positive padding on each side or drop it. Within the corresponding parent bounds, list every occurrence $[i,j]$ of each word of length at least two containing zero. Group by word and flags.
* A group has a representative in the core if some interval has $i\ge e$ and $j\le c-1-f$.
* For every group without such a representative, find a group with one, using flags no larger on either side, such that **each** of its intervals lies in **some** interval of the original group.

All cases pass. Containment persists after lifting since the paddings have only decreased. A zero original padding just uses flag zero. This proves assertion 1. Allowing a padding to be dropped matters. Requiring identical flags in this test fails.

## 2. Counting triples at maximal flanks

### The top scale

Assume $h\ge4$. For $W_i(h)$ the first available parent index relative to the seed is $-1$ until $a=h-1$, when it becomes zero. The same holds on the right. When the parent bounds stay fixed, larger paddings give larger supports. Thus it suffices to use $a,b\in\{0,h/2,h-1\}$, retaining the singleton restriction.

For a mark $m$, record $q=\lfloor m/h\rfloor$ and the class of its fractional part in $m/h$.

| Class $t$ | Fraction |
|---:|---|
| 0 | zero |
| 1 | strictly between zero and one half |
| 2 | one half |
| 3 | strictly above one half |

For integer marks each top test is constant on each such cell. In particular a padding $h-1$ covers every interior point of the adjacent gap. We may therefore run the top test once at $h=4$ using $4q+t$ as the representative. To avoid any endpoint assumption we include **all** classes for $p-2\le q\le p+c$, allowing repetitions. `top_cells` forms the support of each test and checks every nondecreasing triple. All successful triples consist of three different cells contained in the core. Their counts in row order are 891, 1,504, 1,667 and 1,902. No realizable triple is lost by including the extra cells.

### Smaller scales

For $d<h$ the marks are now known to be at least $2h-2\ge4d-2$ letters from either end. The local tests below completely describe what is needed.

* At every scale require a mark in an unpadded `000` lift. This also covers a suitable `00` since two adjacent subintervals cover the triple. Paddings do not add obligations. Even the padded triple through that mark fits, since it extends at most $3d-1$ letters on either side.
* At scale 1 this suffices. At scale 2 additionally require a mark exactly on a sampled zero of the parent. At larger scales require hits for a singleton zero with half a spacing of left padding, and separately with half a spacing of right padding. The marks for these two tests can differ. These are precisely the smallest allowed paddings for the singleton.

At scale $d$ recompute $q,t$ from $m/d$. A mark has one of twelve types $(t,u)$. At a point ($t=0$), $u=0,1,2$ respectively mean a zero belonging to a zero triple, an isolated zero, or a one. In a gap, $u=0,1,2$ encode the respective neighboring letter pairs `00`, `01`, `10`.

Thus the triple-zero test asks for some $u=0$. A point with $u<2$ handles the singleton tests. Otherwise at $d\ge4$ a gap mark with $t\ge2,u\ne1$ can hit a left-padded zero, and one with $t\in\{1,2\},u\ne2$ can hit a right-padded zero.

### Refining a mark

Halve the spacing. The following rule is immediate by inserting zeros and complementing the old samples. Brackets denote truth values in $\{0,1\}$.

| Old class | New class | New $u$ |
|---|---|---|
| 0 | 0 | $2[u\ne2]$ |
| 1 | 1, 2 or 3 | $2[u\ne2]$ |
| 2 | 0 | $[u=0]$ |
| 3 | 1, 2 or 3 | $[u\ne1]$ |

Each refinement splits a cell into disjoint subcells, with one choice per subcell. At spacing 2 only classes 0 and 2 can occur, and at spacing 1 only class 0. A path ending at spacing 1 picks exactly one integer position. Since the three starting cells are distinct and ordered, no division by a permutation count is needed.

A state is a sorted triple of types, giving $\binom{14}{3}=364$ possibilities. For each state, refine the three marks independently and sort the resulting types. **Keep multiplicities** when different choices sort to the same state. Sorting works because future tests are symmetric and only depend on types.

Write $T$ for the matrix of these counts after discarding children that fail the local tests at a spacing of at least four. Let $E$ count completions from spacing 4 through 2 and 1 with their respective tests. For example, an open half-gap at spacing 4 has only its midpoint available at spacing 2. For the row vector $A_i$ counting top triples by state, this proves

$$
N(W_i(2^k))=A_i T^{k-2} E,\qquad k\ge2.
$$

### An exact identity and a smaller recurrence

The finite calculation `columns` verifies the vector identity

$$
T(T-I)(T+2I)(T-2I)^3 E=0
$$

in **every** coordinate using integer addition. Multiplying by $A_i T^j$ for any $j\ge0$ proves a monic recurrence of order six. The four formulas in the table satisfy it since each is a sum of $2^k$ times a quadratic, a multiple of $(-2)^k$, and a constant. The following initial values, obtained by enumerating the actual words for $k=0,1$ and by the transfer rule thereafter, suffice. The code also checks $k=8$.

| Row | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 46 | 174 | 562 | 1,650 | 4,546 | 11,970 | 30,466 | 75,522 |
| 2 | 69 | 273 | 961 | 2,865 | 8,177 | 21,681 | 56,241 | 139,953 |
| 3 | 84 | 322 | 1,066 | 3,154 | 8,786 | 23,218 | 59,442 | 147,634 |
| 4 | 113 | 385 | 1,261 | 3,549 | 9,837 | 25,325 | 64,685 | 158,125 |

Here is another way to reproduce the counts with just five changing numbers. Start $(U,V,W,X,Y)=(1,0,1,1,0)$ and apply the following simultaneous update $k-2$ times.

$$
\begin{aligned}
U'&=1+2U,& V'&=2+W,\\
W'&=1+4U+4V,& X'&=1+3U+2V,\\
Y'&=4+4W+4X+2Y.
\end{aligned}
$$

Take the dot product of $(1,U,V,W,X,Y)$ with row $i$ below.

| Row | 1 | $U$ | $V$ | $W$ | $X$ | $Y$ |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 254 | 244 | 88 | 48 | 16 | 8 |
| 2 | 433 | 400 | 144 | 96 | 32 | 16 |
| 3 | 482 | 456 | 168 | 96 | 32 | 16 |
| 4 | 585 | 528 | 160 | 116 | 32 | 16 |

To check this reduction, label a state by the pair of its entries in $E,TE$. Use the following assignments.

| Pair | (0,0) | (1,1) | (1,3) | (0,3) | (0,6) | (1,5) | (1,4) | (0,12) |
|---|---|---|---|---|---|---|---|---|
| Expression | 0 | 1 | $U$ | $V$ | $2V$ | $W$ | $X$ | $Y$ |

These labels cover 340 states. `reduced_basis` checks that all starting states occur here, every accepted child stays here, each initial expression equals the terminal count, and the sum of child expressions agrees coefficient by coefficient with the indicated update. Hence this reduction is exact by induction. It shares the geometric part of the proof with the larger calculation.

## 3. Strictness of the maximum

For $h\ge2$ use relative coordinates starting at zero at the first core position $ph$. The following three marks work on the longest word but fail after deletion of the leftmost letter.

$$
0,\quad Ah,\quad Bh+1.
$$

| Row | $A$ | $B$ | Parent of missed substring |
|---|---:|---:|---|
| 1 | 6 | 10 | `000` |
| 2 | 4 | 12 | `01` |
| 3 | 6 | 14 | `01` |
| 4 | 10 | 14 | `000` |

For $h=2$ this is checked directly. For $h\ge4$ these marks pass the finite top tests. At each smaller scale the first two are even grid indices whose letters are opposite, since $D[p]\ne D[p+A]$ and both are complemented the same number of times. The sampled zero lies between two zeros and passes all local tests.

After deletion take the indicated parent with left padding $h-2$ and no right padding. The allowed parent range in seed coordinates is now $[0,c]$, spelling $s0$. Check the four rows directly. In each, the parent occurs, and every occurrence $[i,j]$ has $i\ge1$, excludes $A$ and does not satisfy $i\le B<j$. Its lift starts at $(i-1)h+2$ and ends at $jh$, so it misses all three marks.

The longest word is a palindrome. Each seed and its two flanking zeros are symmetric and positions off the sampling grid match by the valuation formula. Reflection gives the corresponding loss at the right boundary. By assertion 1, shortening further cannot recover the lost triple. For $h=1$ the flanks are empty. This completes the proof.

## Reproduction and limits

Run from the repository root with Python 3.11 or later and assertions enabled.

```sh
python3 -B PeriodDoubling/triple_counts.py --extended --large
python3 -B PeriodDoubling/triples.py --max-k 7
```

The first command verifies the finite proof and compares triple sets under all one-letter extensions of the four families through $h=8$, covering 1,136 distinct factors. For $h=4,8$ it reconstructs the refinement path of every optimal triple in each longest word. It also checks the four maxima directly through $h=128$ and uses an independent union of position signatures on all partial flanks through $h=4$. The second command reproduces the first-row experiment.

The direct checker groups equal substrings of length $j$ by the label of their length-$(j-1)$ prefix and their final letter. It needs labels for only two consecutive lengths. If the occurrence count equals that of the prefix or suffix, every occurrence of the shorter word extends, so hitting the shorter word already hits the longer one. For the other words we compute full supports, keeping only inclusion-minimal sets. The checker compares these against plain exhaustive enumeration for every binary word through length 10 and every period-doubling factor through length 64.

The recurrence and extremal result are computer-assisted proofs. The [Lean development](Factors.lean) proves the earlier sharp size bound. It does not formalize this counting argument.

[Schaeffer and Shallit](https://arxiv.org/abs/2012.06840) give automatic methods for attractors of prefixes. [Banbara et al., Appendix A](https://arxiv.org/abs/2602.16152v3) study all smallest attractors of complete period-doubling iterates and give automata for prefix pairs. The [Thue–Morse coverage paper](https://arxiv.org/abs/2610.10950) also uses occurrence supports to reduce the tests for optimal sets. Here the subject is arbitrary period-doubling factors, including ones whose minimum is three. The new claims concern extension, exact triple counts and their sharp maximum. No earlier matching result was found in the [priority search](../research/log/2026-12-30.md). Priority remains provisional. The [follow-up on arbitrary flanks](flanks.md) gives an exact counting algorithm, the four lower extrema and a uniform asymptotic estimate.
