# BBWT gaps encode permutations

30 December 2026 · [Direct and inverse algorithms](exception_code.py) · [Tests](exception_check.py) · [Lean arithmetic](GapCode.lean) · [Integer-set calculation](isolated.py)

For a word with one repeated letter and otherwise distinct letters, BBWT has a direct description on the gaps between letters. The gap residues give two classical McMahon codes. An application gives a uniform **twelve forward calls** for four distinct exceptions when the repeated letter has letters on both sides. It also isolates the [five-call example](collisions.md) within an infinite family of pairs.

## Linear words and the code

Let $p$ occur $k$ times. The other $q$ letters each occur once. Call them exceptions, with $u$ low exceptions below $p$ and $v=q-u$ high exceptions above it. Use a linear permutation of the exceptions with $q+1$ nonnegative gaps counting copies of $p$, including both ends. Allow $k=0$ and empty sides. BBWT sorts the rotations of the nonincreasing Lyndon factors by infinite periodic order and emits the preceding letter in each row.

**Theorem 1.** On this representation both BBWT and its inverse take $O(1+q\log(q+1))$ operations and $O(1+q)$ words of storage, independently of $k$ under unit-cost arithmetic on the counts and indices. For fixed exception alphabet and varying $k$, the forward map splits into $q!\,u!\,v!$ disjoint affine parametrizations over $\mathbb N^{q+1}$. On each side the output gaps, read outward from the central gap, have the form

$$d_i = r_i + i h_i,\qquad 1\le i\le m,$$

where $m$ is the side size, $(r_i)$ is the McMahon code of its event order in the convention below and the $h_i$ are independent nonnegative integers. The central gap is the remaining free coordinate. The map acts on words with fixed counts, so the sum of all output gaps is $k$.

### Obtaining the factor cycles

Before the first low exception, group each high letter $x$ with its immediately preceding run as a token $p^g x$. Order high tokens by $(-g,x)$. Split at each new record minimum, including the first token. Any remaining copies of $p$ before the first low form singleton factors, say $s$ of them. With no low letters, these are the trailing copies. From the first low onward, split just before each new record minimum among the low letters, leaving preceding copies of $p$ in the preceding factor.

Indeed, the first token of each high-only block is strictly least. A suffix starting at another token is larger, and starting inside any token shortens its leading run and only increases its key. Each low-starting block begins with its unique least letter. Thus all blocks are Lyndon by comparison with their nonempty proper suffixes. The high factors decrease by their distinct first tokens, the singleton $p$ compares below any high token, and the low factors decrease by their first letters. This proves the claimed factorization.

Within each factor containing an exception, take the exceptions in cyclic order. Write $P(x)$ for the preceding exception, possibly $x$ itself, and $G_x$ for the intervening number of copies of $p$. High letters and nonrecord lows keep their preceding runs. Each record low takes the run at the **end** of its factor. In particular the run before the first low belongs to $s$, not to that low.

### Counting the rows

For each $x$ there are rows starting with $p^j x$, $0\le j\le G_x$. Only the full row $j=G_x$ emits $P(x)$. All shorter rows emit $p$. The low rows sort by increasing $(j,x)$, then come the $s$ singleton rows, then high rows by increasing $(-j,x)$. The first unequal letter resolves every comparison except identical singleton rows. Thus the gap after the first $u$ output exceptions is exactly $s$, including when it is an end gap. Reverse the low rows and reflect their label order so both sides use the high rule.

On one such side list the full rows by increasing $(-G_x,x)$ as $x_1,\ldots,x_m$. Put

$$L_i=G_{x_i},\qquad t_i=\#\{j<i:x_j>x_i\},\qquad L_{m+1}=t_{m+1}=0.$$

The zero-based position of full row $i$ within the side is

$$\sum_{j<i}(L_j-L_i)+i-1-t_i.$$

The sum counts rows longer in their initial run, and the last terms count smaller labels at exactly that length. The first position is zero when the side is nonempty. Successive differences minus one, including the terminal gap using the total row count $\sum_i(L_i+1)$, give

$$d_i=i(L_i-L_{i+1})+t_i-t_{i+1}.$$

For $i<m$, a descent $x_i>x_{i+1}$ is equivalent to $t_i<t_{i+1}$. In the descending case every earlier label greater than $x_i$ also beats $x_{i+1}$ and $x_i$ adds one. In the ascending case the earlier labels counted at the next step form a subset. Let $e_i$ indicate the descent and set $e_m=0$. Since ties in length require ascending order, precisely the differences $L_i-L_{i+1}=e_i+h_i$ with $h_i\ge0$ are possible. Then

$$r_i=t_i-t_{i+1}+i e_i=(t_i-t_{i+1})\bmod i,\qquad \sum_i r_i=\sum_i i e_i.$$

Here $0\le t_i<i$ and $t_1=0$ for a nonempty side. The last identity is the classical digit sum for the major index. The transform of the inversion sequence and its name are due to earlier permutation-code work, see [Vajnovszki, Proposition 2 and the preceding definition](https://arxiv.org/pdf/1203.3964#page=6). The observation here is how the residues appear in BBWT.

For example take $p=b$ and the single Lyndon factor $ab^3db^2ebc$. The high order is $d,e,c$, with lengths $(3,2,1)$ and inversion digits $(0,0,2)$. The right gaps are $(1,0,5)$, giving residues $(0,0,2)$ and major index two. The lone low emits $c$ and the high rows emit $a,d,e$ in that order. The transform is $cabdeb^5$. Even a gap of zero can hide a strict drop in length.

### Decoding and the affine parametrizations

Given only the output, split off the central gap and decode each side from $i=m$ down to 1 by Euclidean division

$$(L_i-L_{i+1},\,t_i)=\operatorname{divmod}(d_i+t_{i+1},i).$$

Select the $(i-1-t_i)$-th smallest remaining label, counting from zero. The remaining labels are exactly those for positions $1,\ldots,i$. A zero quotient forces $t_i\ge t_{i+1}$ and so an ascending tie. This reconstructs the side even for arbitrary supplied nonnegative gaps. Undo the reflection and reversal for the low side.

At each full row the output exception is $P(x)$. Its values are all distinct, so follow the cycles of $P^{-1}$. Order keys with all lows first in ordinary order and then highs by $(-G_x,x)$. Start each cycle at its least key and arrange the cycles in decreasing order of these minima. In a high-only cycle put each run before its letter. In a low-starting cycle move the run of its first letter to the end and put all other runs before their letters. Insert $s$ singleton copies of $p$ between the high-only and low-starting cycles. The record-minimum construction now splits exactly at these starts. This proves inversion in both directions. With no exceptions only the central gap remains.

Sorting and an order-statistic tree suffice. The implementation uses a Fenwick tree for ranks and selection. Input counts are already supplied in gap form. The operation bound assumes counts, products and indices fit in a constant number of machine words, including division. It does not bound bit complexity independently of $k$.

Finally fix the linear input order and both side orders. They determine every record, hence $P$, and dictate how to assign $s$ and the $G_x$ back to linear gaps. The lengths are suffix sums of $e_i+h_i$. Every choice of the free coordinates realizes those orders, including ties. Conversely the word fixes the orders and coordinates. This proves the affine partition and its count. The output order too is fixed on each part. For circular words the projected parts may overlap.

## Four exceptions and free rotations

**Theorem 2 (computer-assisted).** For four distinct exceptions and $u=1,2,3$, every ordered pair of words of the same content has forward BBWT distance at most **12**, for all $k\ge0$. Rotations are free before, between and after calls. The bound does not cover the two extreme bulk ranks or repeated exceptions.

Write the four exceptions in increasing order as $a,c,d,e$ regardless of the rank of $p$. Represent each rotation class starting at $a$ by its exception order and four gaps **after** the letters. Define $Z$ by requiring one zero gap and a different gap of size at most one. For $k\ge5$ choose a distinguished class $H_k$.

| $u$ | Order of $H_k$ | Gaps of $H_k$ | Allowed source orders in $Z$ |
| --- | --- | --- | --- |
| 1 | $aedc$ | $(1,1,3,k-5)$ | all six |
| 2 | $aedc$ | $(1,1,3,k-5)$ | all six |
| 3 | $acde$ | $(0,0,0,k)$ | $acde,adce$ |

**Isolation.** For $u=1$ the only source in $Z$ over **all** $k\ge5$ with distance to the corresponding $H_k$ exceeding four is $S=(adec,12,0,1,10)$. Its distance is five by the [prior witness and path](collisions.md). This rules out simply scaling that example within these slices. Other targets and sources outside $Z$ are unrestricted by this isolation statement.

**Proof and reproduction.** Use the [integer-set verifier](isolated.py). For each $u$ take the $24\,u!(4-u)!$ parametrizations of Theorem 1. On both ends merge the leading and trailing gaps and rotate to $a$. Taking the union over linear inputs implements every cut of a circle, including cuts inside a run. Conversely every parameter choice is a literal linear input, hence a legal edge. The script evaluates each affine part at zero and the five unit vectors to obtain the constant and columns exactly. This step uses the affine proof, not an extrapolation from small words.

For each pair of orders the resulting relation $R$ is a finite union of existential integer linear systems. All coordinates are nonnegative. Every edge preserves $k$, so multiple totals can be processed together with no possibility of paths changing totals. Write $F(X)=X\cup R(X)$ and $D(X)=X\cup R^{-1}(X)$. Reverse edges are used to find sources of forward paths only. Let $U$ be the full universe with $k\ge5$, $H$ the family of distinguished classes and $A$ the subset of $Z$ with the allowed source orders. Restrict all these statements to $U$. Let $E=\{S\}$ at rank one and $E=\varnothing$ otherwise. The exact set tests are

$$A\setminus D^4(H)=E,\qquad Z\setminus F^4(H)=\varnothing,$$
$$U\subseteq D^2(A\setminus E),\qquad U\subseteq F^2(Z).$$

For the first line the verifier represents $Z$ by 12 choices of positions for zero and one and six unordered choices for two zeros, per order. It builds the closed three-step sets, restricts the last image to each slice, and subtracts every covering piece and the three-step set until the remainder is empty or the list is exhausted. It checks equality with the expected remainder on every slice. For the second line it even requires a final edge after zero or one edges from the set in question. Small totals in intermediate calculations cannot enter $U$. No bound on a free gap or cutoff on the number of pieces is used.

Thus for the same $k$ every source reaches a member of $A\setminus E$ in at most two steps, then $H_k$ in at most four. From $H_k$ it takes at most four to reach a suitable member of $Z$ and at most two more to the target. For $k=0,1,2,3,4$ breadth-first search gives diameters $2,3,4,4,4$ at each interior rank. This proves the bound.

### Checks and limits

Run from the repository root with Python assertions enabled. Only the last check requires `islpy` (tested with 2026.2.2).

```sh
python3 -B BBWT/notes/exception_check.py --extended
lake env lean -t0 -DwarningAsError=true BBWT/notes/GapCode.lean
python3 -B BBWT/notes/isolated.py
```

The first compares forward and inverse against expanded algorithms and checks the major index and large counts. Lean verifies the local division, digit and tie arithmetic. The row argument, cycle reconstruction and affine theorem are hand proofs. The second theorem additionally trusts the Python translation and isl integer-set operations. As a separate check the last script compares **every** one-step edge through $k=7$ to sorting explicit periodic rows, including all cuts and every interior rank. The [Lean proof of distance five](Five.lean) concerns only the single ordered pair. For related work and priority limits see the [session log](../../research/log/2026-12-30.md#1911-utc05--gap-codes-and-interior-ranks).
