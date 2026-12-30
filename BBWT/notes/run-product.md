# Binary substring run counts encode matrix products

30 December 2026 · [Reduction](run_product.py) · [Tests](run_product_check.py) · [Lean core](RunProduct.lean) · [Upper bound](substring-runs.md) · [Research log](../../research/log/2026-12-30.md#2017-utc05--matrix-products-from-binary-run-counts)

**31 December follow-up.** The [one-query encoding](one-query.md) needs just one scalar count per entry. The [algebraic index](algebra-grid.md) reduces preprocessing while keeping the square-root query exponent.

The [dynamic lower bound](switch.md) treats arbitrary binary substitutions, including whole-word BBWT run counts, via the online matrix-vector multiplication conjecture.

**Question.** How much faster could we count the runs in the transform of a specified substring? The [previous index](https://github.com/stoniah/parry-string-attractors/commit/73e78e69cd92a13e37e8ed8e866f000d7598557b) has preprocessing exponent $3/2$ and query exponent $1/2$, ignoring logarithms. Improving *both* exponents by any fixed positive amount would have a consequence for Boolean matrix multiplication.

**Proposed reduction.** Let $A$ be a $k\times h$ bit matrix and $B$ an $h\times k$ bit matrix, $k\ge1$, $h\ge2$. The ordinary integer product $AB$ can be recovered from $2k^2$ nonadaptive run counts on **one binary text** of length $N=O(kh\log(2kh))$. Work outside the oracle takes $\widetilde O(kh+k^2)$ time. Every queried word is Lyndon. The same reduction works with any one fixed convention below.

* BBWT using the nonincreasing Lyndon factorization.
* Circular BWT sorting rotations of the word itself.
* BWT after appending a fresh least sentinel to the queried word.

Count maximal equal-letter runs in the linear output. Include the sentinel where present. Only one number is returned per interval. Taking the support of the integer product gives the Boolean product.

The reduction is unconditional. The **barrier** below assumes the conjecture that no deterministic combinatorial algorithm multiplies two $k\times k$ Boolean matrices in $O(k^{3-\epsilon})$ time for fixed $\epsilon>0$. As usual, the word “combinatorial” requires care. The direct implication is a time bound for matrix multiplication using the proposed run-count algorithm plus elementary string construction, comparisons and integer arithmetic. The conjecture applies when that composition qualifies as combinatorial. It places no such restriction on algebraic methods.

## 1. Put a dot product at the boundaries between rows

Use zero-based indices. Let $t=0,1$ label two encodings. Each contains $2k+4$ equal-length blocks in this physical order.

| Side | Vectors in physical order |
| --- | --- |
| 0 | Rows $A_0,\ldots,A_{k-1}$, then the all-zero and all-one vectors |
| 1 | The all-one and all-zero vectors, then columns $B_0,\ldots,B_{k-1}$ |

For $(i,j)$ take the interval from the beginning of $A_i$ through the end of $B_j$. It contains the four constant blocks. Concatenate the two encodings to use one input text and shift the second batch of endpoints accordingly.

We will see a contiguous group of output letters in which the order is by vector coordinate, then by side, then by **reverse physical order on each side**. An entry with original bit $x$ on side $s$ emits

$$y=x\mathbin{\mathrm{xor}}(s\mathbin{\mathrm{and}}t).$$

For one coordinate $a$, the resulting column of this group is

```text
1 0 A[k-1,a] ... A[i,a] | B[a,j] ... B[a,0] 0 1
```

where the entire right half is complemented in encoding 1. Let $C_t$ count unequal adjacent pairs **inside the concatenation of all these columns**. Complementing the right halves preserves all adjacencies internal to each half. At the middle of a column, the change in the count is $+1$ for equal selected bits, $-1$ otherwise. Between consecutive columns it is always $+1$. Thus if $E$ is the number of matching coordinates, $a_i$ and $b_j$ the two selected vector weights and $p=(AB)_{ij}$, then

$$C_1-C_0=(2E-h)+(h-1)=2E-1,\qquad E=h-a_i-b_j+2p.$$

This identity is [formalized in Lean](RunProduct.lean) for arbitrary nonempty lists of columns with arbitrary intervening bits. Repeating each coordinate $q$ times changes the right side to $2qE-1$. There are $d=qh$ columns. The exact compact version uses $q=1$.

## 2. Make the order binary

Encode a nonnegative integer by its fixed-width big-endian bit string, replacing each bit $b$ by $b1$. Write $e$ for this order-preserving code. Use width $\lceil\log_2(2k+4)\rceil$ for block identifiers and $\lceil\log_2 d\rceil$ for coordinate identifiers. The implementation uses $d\ge2$. The three fixed strings below separate the fields.

```text
header marker H = 000000001
left marker   L = 100001
anchor        G = 10000001
```

Block number $u$ starts with $H e(u)$. For each of the $d$ coordinates $z$ in order, place one record

$$L\,x\,s\,y\,G\,e(z)\,e(\rho(u)),\qquad
\rho(u)=\begin{cases} k+1-u & s=0,\\3k+5-u & s=1.\end{cases}$$

Here $x$ is the original entry at coordinate $\lfloor z/q\rfloor$. The ranks $\rho$ run down from $k+1$ to zero on side 0, and from $2k+3$ to $k+2$ on side 1.

Only the headers have eight consecutive zeros. Exactly the occurrences of $L$ and $G$ have respectively four and six zeros bounded by ones. The three data bits and the short zero runs inside codes cannot create another occurrence. All blocks end in one. Each queried word $W$ starts at its smallest header and is strictly smaller than every proper nonempty suffix. Indeed, later headers have larger complete identifiers and any other start has fewer leading zeros. Therefore $W$ is Lyndon.

For a Lyndon word, sorting its rotations gives the same order of starts as sorting its nonempty suffixes. At a proper-prefix tie, the shorter suffix wraps to the start, which is smaller than the remaining proper suffix of the longer one. This proves the claim also when comparisons require wrapping. BBWT has just one factor. For sentinel BWT the extra sentinel row is first and emits one, and the next row now emits the sentinel. In circular BWT the first two rows are headers, both emitting one. Thus the sentinel convention adds exactly two runs to either encoding, which cancels on subtraction.

The rows starting with $G$ have the desired order by their complete, unique coordinate and block codes. They emit $y$. This proves the description of $C_t$.

## 3. Bound the changes outside the anchor

For every record remove the row starting at $G$ and the eight rows starting one through eight positions before $G$. These are exactly the starts strictly after the beginning of $L$ through the beginning of $G$. They form **31 contiguous prefix groups**. The prefixes consist of the final $b$ bits of $Lxsy$ followed by $G$, for $0\le b\le8$.

* At $b=0$ there is the single anchor group.
* At $b=1$ there are two groups, one for each $y$. Within either group, each coordinate contributes a positive number of zeros followed by a positive number of ones, since the four constant blocks guarantee both sides. The emitted letter is $s$. Each group has $2d-1$ internal changes.
* For each $2\le b\le8$ the pair $(s,y)$ determines $x$ for fixed $t$. All four types occur. Every group is monochromatic because the preceding letter is determined.

These prefixes cannot nest. A second alignment would require an extra occurrence of $G$ in a tag ending at $G$. So all removed groups are disjoint. The total internal changes in the groups apart from the anchor are $4d-2$ in either encoding.

**Residual lemma.** After removal, both encodings give exactly the same ordered list of remaining source offsets and emitted letters.

To compare remaining suffixes, consider the first position of a difference in either encoding. It cannot involve a variable field $y$. Every remaining start that reaches such a field has already read its entire $Lxs$. Equality up to this point forces the other suffix to have read the same marker and the same two bits, so the two next letters agree for either choice of $t$. End-of-word comparisons are also invariant. The predecessor of a surviving start cannot be a variable field because the next start after that field is $G$. The first row emits the fixed final one. This proves the lemma.

Let $Z$ be the common nonempty residual output and $R_t$ the full circular run count. Insert the 31 groups into $Z$ in their final order. Inserting a nonempty block adds its internal changes, plus at most two new boundary changes and minus at most one old change. Hence

$$R_t=\operatorname{runs}(Z)+C_t+(4d-2)+F_t,\qquad -31\le F_t\le62.$$

In particular $|F_1-F_0|\le93$. One must account for these terms. For $A=((1,1,0),(1,0,1))$ and $B=((0,1),(0,1),(1,0))$, the compact encoding at $(0,1)$ has run counts 216 and 218, while the anchor has 15 and 20 runs. Ignoring the difference of the boundary terms gives an incorrect numerator.

## 4. Two ways to decode

### Repetition and rounding

Use $q=64$. Form the signed numerator

$$V=R_1-R_0+1-2q(h-a_i-b_j)=4qp+F_1-F_0.$$

Round $V/(4q)$ to the nearest integer. The error in the numerator is at most 93, strictly below $2q=128$. Even if each returned count is off by 17 in either direction, $93+34<128$. More generally a guarantee of absolute error $e$ per answer is enough whenever $93+2e<2q$. For arbitrary $q$ the length becomes $O(khq\log(2khq))$. This version needs no information about prefix groups during decoding. The code just constructs the text, obtains counts, and uses the vector weights.

### Exact boundary correction without repetition

Use $q=1$. The ordered list of removed groups leaves 32 gaps for residual rows, some possibly empty. In each gap we need only the first and last emitted bit. Compute $F_t$ by summing changes at boundaries of consecutive nonempty pieces (the gaps and groups), then subtracting changes at boundaries between consecutive nonempty gaps in the residual alone. Internal changes of gaps cancel. For each group the endpoints follow from the three cases above. In particular the anchor begins with one and ends with $1\mathbin{\mathrm{xor}}t$. Subtract $F_1-F_0$ from $V$ before dividing by four. In the implementation `offset` also includes the common $4d-2$ internal changes. These cancel in the difference.

Here is why these gap endpoints are cheap to compute for all intervals. Write $a$ for the header length including the block code, $b$ for the record length, and $D=a+2b$. Since $d\ge2$, a block has length at least $D$. Any suffix with at least $D$ characters contains a complete anchor followed by both identifying codes within its first $D$ characters. In the worst alignment the start has just missed an anchor and must pass the rest of that record and one header before the next record ends. The anchor and both codes occur together just once. Consequently prefixes truncated at $D$ distinguish all suffixes, including shorter suffixes, in their true lexicographic order.

For every block summarize the minimum and maximum such keys and their predecessor letters in each gap. Ignore keys starting with a removed prefix. At each block start the emitted bit is one, including at the first header of a query. Only the last block can have keys shortened by the right endpoint, so compute its summary separately with truncation. Precompute cumulative minima and maxima from the left endpoint choices to the end of the four constant blocks, and from there up to each right endpoint choice, using its truncated final block. Joining two summaries gives the wanted gap endpoints. Comparing $O(\log N)$-length keys costs at most $O(\log N)$ time each. This gives the claimed complexity.

The optional `band` method locates the anchor interval in the transform by counting finite suffixes below $G$ with the same last-block convention. All matching rows follow consecutively. Its size is $d$ times the number of included blocks. Sentinel mode shifts both endpoints by one. Thus counting runs **within an output interval** already suffices using just $C_1-C_0$.

## 5. Conditional tradeoff

Suppose preprocessing takes $\widetilde O(N^P)$ time, $P\ge1$, and each query takes $\widetilde O(N^\beta)$ time, $\beta\ge0$. The tilde hides polylogarithms. The statements also apply to a batch bound of preprocessing plus the number of queries times the stated cost. Time measured in the queried length instead of $N$ only strengthens the hypothesis.

For $h=k$ the product takes $\widetilde O(k^{2P}+k^{2+2\beta})$ time, including the reduction. In particular $P<3/2$ and $\beta<1/2$ together give a truly subcubic algorithm.

**Rectangular strengthening.** In fact the following two strict inequalities together suffice.

$$\boxed{\quad\beta<1/2,\qquad P+\beta<2.\quad}$$

Split the common dimension of a square product into pieces of width $h=\lceil k^\gamma\rceil$, padding the last with zeros, and sum the resulting integer products. Choose a constant $0<\gamma\le1$. The $O(k^{1-\gamma})$ batches cost

$$\widetilde O\left(k^{1-\gamma+(1+\gamma)P}+k^{3-\gamma+(1+\gamma)\beta}\right).$$

Set $u=\gamma/(1+\gamma)$. Both exponents are below three exactly when $\beta<u$ and $P<2-u$. Such a $u\in(0,1/2]$ exists under the two displayed inequalities. This argument also allows bit matrices padded to the prescribed dimensions.

**Additive error.** If the oracle returns integer estimates within $O(N^\delta)$ of the true counts, $0\le\delta<1$, the corresponding sufficient conditions for truly subcubic multiplication are

$$\beta<(1-\delta)/2,\qquad P+\beta<2(1-\delta).$$

Choose $u$ as above with $\beta/(1-\delta)<u<2-P/(1-\delta)$. Take $q=\lceil k^{(1+\gamma)\delta/(1-\delta)+\eta}\rceil$ for a sufficiently small fixed $\eta>0$. Then $N=\widetilde O(k^{(1+\gamma)/(1-\delta)+\eta})$ and $q/N^\delta$ tends to infinity, so rounding succeeds for all sufficiently large $k$. The two time exponents stay strictly below three by slack in the inequalities. Finite small orders can be handled directly. No distributional or probabilistic guarantee is presumed.

Under the stated conjecture, a combinatorial scheme with $P\le3/2$ therefore cannot have an exact query exponent strictly below $1/2$. This includes binary strings and even the promise that every queried substring is Lyndon. The argument leaves open faster preprocessing at the same query exponent, improvements in logarithms, and algebraic algorithms.

## 6. Reproduction and scope

From `BBWT/notes` the following example uses the [previous index](substring_runs.py) as the oracle.

```python
from run_product import product
from substring_runs import batch

a = [[1, 1, 0], [1, 0, 1]]
b = [[0, 1], [0, 1], [1, 0]]
for mode in ('bbwt', 'circular', 'sentinel'):
    answer = product(a, b, lambda text, intervals: batch(text, intervals, mode))
    assert answer == [[0, 2], [1, 1]]
```

Run from the root with Python 3 and Lean 4.19.

```sh
python3 -B BBWT/notes/run_product_check.py --extended
lake env lean -t0 -DwarningAsError=true BBWT/notes/RunProduct.lean
```

The [extended checks](run_product_check.py) compare direct rotations, BBWT and sentinel output, examine the removed groups and ordered residual positions, and compare the decoded answers with integer multiplication. They also test the repeated construction with errors of opposite signs. [Lean](RunProduct.lean) checks the change identity for the anchor, bounds on insertion effects, cancellation under the common-residual hypotheses and the 64-copy rounding step. The synchronization, interval layout, endpoint algorithm and complexity reduction are hand proofs.

### Related work

* [Chan et al., §7](https://tmc.web.engr.illinois.edu/mode_stacs.pdf#page=8) reduce Boolean matrix multiplication to range mode. This is a precedent for the two endpoints choosing a row and a column. Here their entries meet inside a transform of a binary interval.
* [De and Kempa](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2026.143) give matrix multiplication implications for rank and symbol occurrence on compressed inputs. Our input is an explicit binary text and the statistic is on a freshly transformed substring.
* [Babenko et al., §§3.5.2–3.5.3](https://arxiv.org/pdf/1408.6182#page=25) give output-sensitive substring RLBWT reporting. A count alone can be much smaller than the reported encoding.
* [Cui, Liu and Woodruff](https://arxiv.org/abs/2611.06717) give combinatorial Boolean matrix multiplication in $k^3/2^{\Omega(\sqrt{\log k})}$ time. This saves a subpolynomial factor. The conditional statement here concerns a fixed exponent saving.

The [search record](../../research/log/2026-12-30.md#2017-utc05--matrix-products-from-binary-run-counts) documents the priority check. No priority claim or independent peer review is implied.
