# A conditional separation between end edits and internal edits for BBWT

30 December 2026 · [Encoding](switch.py) · [Matrix tests](switch_check.py) · [Cut tests](cut_check.py) · [Lean lemmas](Switch.lean) · [Log](../../research/log/2026-12-30.md#2217-utc05--internal-bbwt-edits-and-online-matrix-products)

Research draft. The reductions are unconditional. The dynamic time lower bounds assume the online Boolean matrix-vector multiplication conjecture (OMv). The full proofs are by hand and the priority review is provisional.

**31 December review.** [The extension](probes.md) strengthens the whole-output result below to $u\ge1/3$ or $u+q\ge1$, and adds windows, LF, $\Psi$ and both stable slot maps. The original table records what the single-row method proves. The review also clarifies which arguments are fixed and the scope of sharpness in Section 6.

## 1. Proposed results

The [deque index](deque-index.md) supports end edits and BBWT access in polylogarithmic time. What changes if we allow substitutions in the interior? Consider an index on a **binary word of fixed length** $n$. After each update we may query the BBWT of the entire current word. Allow polynomial preprocessing of the initial word, and let the amortized update and query bounds be $O(n^u)$ and $O(n^q)$ for constant $u,q\ge0$.

Under OMv we obtain the following necessary conditions.

| Single query supported | Condition |
| --- | --- |
| Access one output bit | $u+2q\ge1$ |
| Rank of 1 in an output prefix, or select a 1 | $u+2q\ge1$ |
| Strict periodic rank of a source row | $u+2q\ge1$ |
| Number of runs in the **entire** output | $\max(u,q)\ge1/3$ |

In particular both operations cannot take $O(n^{1/3-\epsilon})$ time for any fixed $\epsilon>0$. For access, even the set of edit locations and the list of query positions can be fixed during preprocessing. These claims apply to deterministic exact algorithms and to algorithms with a suitable overall error guarantee as specified in Section 5. They do not require a conjecture restricted to combinatorial algorithms. The [cut index](cut-index.md) proposes a matching exponent for the first three lines when substitutions take polylogarithmic time. The [tradeoff draft](tradeoff.md) extends this to all update exponents between zero and one.

We also give a separate unconditional [order comparison](#6-how-many-factor-blocks-can-cross-one-order-cut). At one lexicographic threshold, the difference between ordinary suffix order and BBWT order has a description using at most $O(\sqrt{n/(1+\log_\sigma n)})$ blocks of equal Lyndon factors. This order of magnitude for the number of contributing blocks is sharp.

## 2. A switch for each column

Use the nonincreasing Chen–Fox–Lyndon factorization. Each position contributes its infinite cyclic reading within its own factor, labelled by the predecessor inside that cycle. BBWT sorts these rows and concatenates the labels. Runs are linear, without joining the ends. Equal keys have equal labels, seen one letter before a common period boundary.

Let $A$ be a bit matrix with $k$ rows and $h$ columns, both positive. Indices start at zero. Preprocess $A$ into a word. When vector $v$ arrives, set $h$ switches to its bits, each by at most one substitution. We will recover either the integers

$$
d_i=\sum_{j=0}^{h-1} A_{ij}v_j
$$

or just their positivity, giving the Boolean product. Let $s_i=\sum_j A_{ij}$.

Here is the complete code. Juxtaposition means concatenation. Let $E_w(x)$ write exactly $w$ binary digits, most significant first, each digit followed by 1. Use widths $a,b,c$ equal to the respective bit lengths of $h,2k,k$. Put

$$
H=00000101,\qquad P_i=00011\,E_c(i)\,01.
$$

There are two kinds of cells:

$$
C(g,e,t)=H\,01\,E_a(g)\,e1\,E_b(t),\qquad
D(i,f)=H\,1\,f\,P_i\,1,
$$

where $e,f$ are bits. At aligned starts the first kind orders by the tuple $(g,e,t)$ and precedes every cell of the second kind. For column $j$ put $g=h-j$ and define

$$
S_j=C(g,1-v_j,0),\quad
R_{ij}=C(g,0,2(k-i)),\quad
T_{ij}=C(g,0,2(k-i)-1).
$$

Write $W_{ij}=T_{i0}\cdots T_{i,j-1}$, empty at $j=0$. Column $j$ consists of $S_j$ followed by $F_{0j},\ldots,F_{k-1,j}$ in that order, where

$$
F_{ij}=\begin{cases}
R_{ij}D(i,0)W_{ij} & A_{ij}=1,\\
R_{ij} & A_{ij}=0.
\end{cases}
$$

After all columns in increasing order append the query factors $Q_i=C(0,0,0)D(i,1)W_{ih}$ in **decreasing** order of $i$. This is the basic text. Its length is $O(kh^2\log(2kh))$. Switching a coordinate changes just the bit $e$ in its designated cell and preserves length. Positions can be tabulated once.

**Factorization.** Every cell ends in 1. Only a cell start has five leading zeros. Each $F_{ij}$ is Lyndon because its first cell is smaller at a strict mismatch than every later cell in the factor. The threshold cells in its tail have strictly larger group numbers. The same argument applies to the query factors. A proper suffix not starting at a cell loses before the initial five zeros end.

An off switch ($v_j=0$) is larger than all the roots in its group. The switch is then a singleton **cell** factor and the $F_{ij}$ are separate factors in decreasing order. An on switch is smaller than every other cell in the column, so the **whole column** is one Lyndon factor. The groups decrease strictly across columns, and the query factors follow them in decreasing order. This proves the claimed factorization by uniqueness.

## 3. Fixed positions reveal the product

The prefix $00011$ occurs in cyclic rows exactly at the $P_i$ markers. A header's last three zeros are followed by $10$. All other zero runs apart from the markers and headers have length at most one. A data marker has a preceding 0 extending its zero run to four, and a query marker has a preceding 1. No new occurrence is created at a cyclic seam.

The rows with prefix $P_i$ form one interval, ordered by $i$ among marker intervals. Only its query row emits 1. A data row in column $j$ shares $P_i\,1\,W_{ij}$ with the query row. Next the query reads $T_{ij}$.

* With the switch off the data row wraps to $R_{ij}>T_{ij}$.
* With the switch on it reads $R_{i+1,j}<T_{ij}$, or wraps to the low switch if $i=k-1$.

Thus the interval is exactly

$$
0^{d_i}\,1\,0^{s_i-d_i}.
$$

Let $m$ be the number of cells and $z=\sum_i s_i$. Exactly $3m+z$ rows come before the marker intervals. Each header provides three starts, with five, four or three zeros, the last followed by $10$. Each data marker supplies one more with four zeros. Exactly $m+z$ of these rows emit 1, one at the first zero of each such run.

Set $p_i=3m+z+\sum_{a<i}(s_a+1)$ and $b_i=m+z+i$. Using zero-based positions, zero-based occurrences and half-open prefix rank:

* Access at $p_i$ gives 0 exactly when $d_i>0$.
* Rank of 1 before $p_i+1$ is $b_i+[d_i=0]$.
* Select occurrence $b_i$ of 1 to obtain $p_i+d_i$.
* The source start of the marker in $Q_i$ has strict periodic rank $p_i+d_i$. The comparisons with every data row are strict.

These query arguments and base offsets are independent of $v$. Returned ranks and select positions may vary with it. The binary complement in the first test is intentional.

## 4. A single whole-word run counter suffices

For this variant we additionally spend two substitutions per row. Extend the basic text once as follows.

Make $P'_i$ from $P_i$ by changing its final pair $01$ to $11$. Prepend the pairs $P'_i P'_i$ in decreasing order of $i$. Append one guard

$$
G=0000001\,\prod_{i=0}^{k-1}(0P_i^2).
$$

The product denotes concatenation in increasing order. The guard is Lyndon by its unique six-zero start. Its initial key is below every basic factor. The words $P_i,P'_i$ are Lyndon by their unique three-zero starts and are above all basic factors. Both versions for a larger $i$ exceed both for a smaller $i$. Consequently changing the second $P'_i$ to $P_i$ with one substitution leaves the displayed factor boundaries intact.

Let $r$ be the number of runs with all pairs in their initial state. For one $i$ make the change, obtain $r_i$, then restore the bit. We claim

$$
r_i-r=2[d_i>0].
$$

**Removing the spare copy.** Deleting one of two identical factors leaves the run count unchanged. For each of its keys another copy remains, and all equal keys emit the same symbol. It remains to insert the cycle $P=P_i$.

**Every noninitial rotation has an equal left neighbor.** For $0<d<|P|$ let $U=P[d:|P|]$. The inserted row has key $UP^\omega$. The start at offset $d$ inside the first guard copy of $P$ shares $UP$ with it. It is smaller because after the second copy the guard continues with at least four zeros, whereas $P$ starts with $0001$.

Every old row between this guard row and the new key would have to start with $UP$. There are only three types of location for that displayed $P$. A basic marker continues with 1 and would put the key above $UP^\omega$. The first guard copy has predecessor 0, whereas $U$ ends in 1. This leaves only the second guard copy, giving exactly the guard row already located. The enumeration is exhaustive because $00011$ occurs in the guard only at designated starts, including at the cyclic seam where the six-zero header is followed by $10$. Dummy markers have a different last pair. Other rotations of the inserted primitive word cannot share $UP$, since even one full period distinguishes them. The immediate left neighbor therefore emits $P[d-1]$, the same label as the new row. The insertion leaves the number of runs unchanged there.

**The initial rotation tests the product.** Among guard starts with prefix $P$, the first copy sorts last, because it agrees with $P^\omega$ longest before the smaller continuation. It emits 0. The inserted row is just after it, emits 1, and is followed by the first basic row with prefix $P$ since every such row continues with 1. That group is nonempty even for a zero matrix row. Its first label is 0 for $d_i>0$ and 1 otherwise. Inserting a 1 between two zeros adds two runs, while inserting it between 0 and 1 adds none. All other inserted rows can first be deleted without changing runs by the previous paragraph. This proves the claim without any assumption about the number or stability of runs elsewhere.

### Worked example

Take rows $101,010,110$ and vector $101$. The basic text has 792 bits. The three fixed marker intervals start at offsets 113, 116 and 118, and their outputs are $001$, $10$ and $010$. The positions of the ones within them give integer products $2,0,1$. In the 934-bit run variant the baseline count is 188. Changing each probe separately gives 190, 188 and 190. Both experiments give Boolean product $101$.

## 5. Conditional time bounds

Use the [OMv conjecture of Henzinger, Krinninger, Nanongkai and Saranurak](https://arxiv.org/abs/1511.06773). It rules out a truly subcubic algorithm for an $M\times M$ Boolean matrix and $M$ online vectors. Each result must be returned before the next vector arrives. We give the tiling argument to specify how much preprocessing is allowed. Compare [their Theorem 2.2](https://arxiv.org/pdf/1511.06773#page=12).

Suppose $u+2q<1$. Choose a constant $\gamma>0$ with

$$
(\gamma+2)u<\gamma,\qquad (\gamma+2)q<1 .
$$

Indeed the lower endpoint $2u/(1-u)$ is below $1/q-2$ when $q>0$, and there is no upper endpoint for $q=0$. Take $k=\lceil h^\gamma\rceil$. For the basic text the time per vector is bounded, up to logarithmic factors, by

$$
h+k+h\,h^{(\gamma+2)u}+k\,h^{(\gamma+2)q}
=O(kh/h^\eta)
$$

for some constant $\eta>0$. This includes generating the updates from the vector and reading every row. For whole-word run counts take $k=h$. The time per vector is bounded by $O(h+h\,n^u+h\,n^q)$, likewise polynomially below $h^2$ if both exponents are below $1/3$. For amortized guarantees use these estimates summed over vectors.

Set $h=\lceil M^\delta\rceil$ for a sufficiently small fixed $\delta>0$. Tile the square input into $k$ by $h$ rectangles and pad with zeros. There are $O(M^2/(kh))$ tiles since $\delta$ is small enough that both dimensions fit. Build an independent instance on each tile. Any fixed polynomial preprocessing per tile costs $O(M^{2+O(\delta)})$ in total, so choose $\delta$ to keep that truly subcubic. Feed each vector slice to every relevant tile and OR partial answers across column groups. The total online work is $O(M^3/h^\eta)$ up to polylogarithmic factors, a contradiction.

This applies directly to exact deterministic structures with polynomial preprocessing and the stated time bounds. It also applies with worst-case time bounds and per-answer error at most $1/3$ on fixed operation sequences. The operations for fixed OMv inputs are independent of the answers, so independent repetition and majority over $O(\log M)$ copies suffice for all answers together. No adaptive randomness guarantee is assumed.

## 6. How many factor blocks can cross one order cut?

Here is an unconditional companion observation. Fix any infinite key $Z$. Compare each ordinary **finite suffix** with the corresponding periodic factor row. A block means a maximal run of equal consecutive Lyndon factors in the factorization. Call it active if some suffix in it is strictly below $Z$ but its periodic row is at least $Z$. For alphabet size at most $\sigma\ge2$ the maximum number of active blocks over both the text and $Z$ is

$$
\Theta\!\left(\sqrt{\frac{n}{1+\log_\sigma n}}\right).
$$

For a factor $F$ let $V$ be its nonempty suffix of length $d$ at a chosen start, and $R$ the finite text after that occurrence of $F$. The finite suffix $VR$ is always below $VF^\omega$. Indeed $R<F^\omega$ by nonincreasing factor order, working from the empty word right to left. Use the usual agreement of Lyndon and periodic order and cancellation of common copies, as in the [sweep argument](bijective-sensitivity.md#1-sweeping-the-lyndon-factors). A crossing therefore requires

$$
Z[0:d]=V,\qquad R< Z[d:]\le F^\omega.
$$

In one block only one length $d$ can occur. Two lengths $d<d'$ would make $Z[d:]$ start with the length-$(d'-d)$ proper suffix of $F$, larger at a strict mismatch than $F$. For that single $d$ the contributing copies form a final segment of the block. The finite remainders grow strictly when a copy is prepended, since the text following the block is below $F^\omega$. Thus the positions contributed by a block form one arithmetic progression.

At most two blocks contribute the same $d$. For three in text order the remainder after a contributing copy of the first begins with a Lyndon factor strictly larger than the third factor $H$. This already exceeds $H^\omega$ at a finite mismatch. A larger Lyndon factor cannot be a prefix of $H^\omega$, as a prefix longer than $H$ has a border and a shorter one would be smaller. The two inequalities for $Z[d:]$ are incompatible. Two blocks really can coincide, for instance $F=bc$, $H=ac$ in $bcac$ at $Z=c(ac)^\omega$.

Let $d_1<\cdots<d_m$ be the distinct lengths. The strings $Z[d_i:d_{i+1}]$ are strictly decreasing in finite lexicographic order. Each is a proper suffix of the factor witnessing $d_{i+1}$ and exceeds $Z[d_{i+1}:]$ at a mismatch within that suffix. It also exceeds the next finite piece, which might end before this mismatch. The first $\lfloor m/2\rfloor$ gaps therefore have total length $\Omega(m(1+\log_\sigma m))$ for large $m$, by counting distinct short strings. Each of the last roughly half of the lengths costs at least that much in its own factor. Hence $n=\Omega(m^2(1+\log_\sigma m))$. If $m\ge n^{1/4}$ the logarithms are comparable, and otherwise the desired bound is immediate.

The upper bound holds for every $Z$. There is no matching lower bound for each fixed $Z$. For instance at $Z=0^\omega$ over a binary alphabet only an all-zero finite suffix is below the threshold, so only the terminal zero block can contribute.

For the converse take $h$ factors and virtual letters $X>A_1>B_1>A_2>B_2>\cdots>A_h>B_h$. Use

$$
F_j=A_j X B_1\cdots B_{j-1},\qquad Z=(X B_1\cdots B_h)^\omega.
$$

At each $X$ the ordinary continuation after the factor is below $B_j$ and the cyclic continuation starts with $A_j>B_j$. Encode the ordered letters by $0001$ followed by fixed-width base-$\sigma$ digits each followed by 1, using ranks from zero. Only cell starts have three leading zeros, so all displayed factors stay Lyndon and strictly decreasing. The word length is $O(h^2(1+\log_\sigma h))$. Choose $h$ a small constant times the claimed bound rounded down and pad at the left by singleton ones. This proves sharpness. The bound counts contributing factor blocks. One block alone can change a linear number of comparisons, for example on a unary text.

## 7. Reproduction and limitations

Run from the root with assertions enabled:

```sh
python3 -B BBWT/notes/switch_check.py --extended
python3 -B BBWT/notes/cut_check.py
lake env lean -DwarningAsError=true BBWT/notes/Switch.lean
```

[Lean](Switch.lean) checks the symbolic first mismatch, the order at the guard exit, the Boolean and integer count identities and local run changes. It assumes the row classification proved above. The complexity reduction, guard isolation, binary synchronization and cut theorem are hand proofs.

[Dynamic ordinary suffix arrays](https://arxiv.org/abs/2201.01285) already support polylogarithmic operations. **Literature addendum.** [Kempa and Kociumaka, Theorem 11.3](https://arxiv.org/pdf/2201.01285#page=76) also give an OMv lower bound for inverse suffix array queries with copy-paste updates. They copy selected matrix columns and read changes in cumulative symbol counts. Here the text has fixed length and binary substitutions change the periodic order. The model and exponent tradeoff differ. The cyclic order of Lyndon factors is crucial here. [Clifford et al.](https://arxiv.org/abs/1802.06545) give lower bounds for other dynamic string problems, and [Jeon and Köppl](https://www.mdpi.com/2227-7390/13/7/1070) study sensitivity to single edits. The [earlier substring reduction](run-product.md) uses static interval endpoints and a different conjecture. See the [dated search](../../research/log/2026-12-30.md#2217-utc05--internal-bbwt-edits-and-online-matrix-products) for priority coverage. These results have not undergone independent peer review.
