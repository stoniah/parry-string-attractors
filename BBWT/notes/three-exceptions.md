# Three exceptional letters need at most six forward BBWT calls

Research draft, 30 December 2026. A computer-assisted upper bound and a hand lower bound. [Symbolic verifier](three.py) · [Lower-bound checks](three_lower.py) · [Research log and priority](../../research/log/2026-12-30.md)

> **Follow-up.** The [four-call obstruction](four-steps.md) and [sharp bound](sharp.md) establish the exact worst-case diameter for every multiplicity. Both proofs use the gap lemma below.

Let $B$ be the bijective Burrows–Wheeler transform on a finite ordered alphabet. Count each call to $B$ as one move and allow arbitrary cyclic rotations for free. No inverse moves are permitted.

**Theorem.** Fix $k\ge1$ copies of a letter $p$ and three further letters different from $p$, possibly equal to one another. Every ordered pair of words of this content is connected by at most **six** moves. For $a<b<c<d$ and content $a b^k c d$, the directed diameter is at least **three** for every $k\ge2$.

Thus the bound is independent of the length. The first argument here gave six. The [later result](sharp.md) determines the exact worst-case constant. The proof uses the usual [BBWT definition and inversion rule](https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.Manzini.2). This treats a special case of the forward question in [Zheng, Section 7](https://doi.org/10.5281/zenodo.25117531). See also the [two-exception case](two-exceptions.md).

## 1. Why finitely many samples describe every length

Here is a general observation for **any fixed number** of exceptional letters. Consider a cut word

$$
p^{g_0} x_1 p^{g_1} x_2 \cdots x_q p^{g_q}
$$

with $q\ge1$ and each $x_i\ne p$. Fix the exceptional sequence and the weak order of all the lengths $g_i$ together with zero, including every equality. A level $\lambda_i=0$ indicates a zero length. Let $1,\ldots,t$ denote the distinct positive levels, in increasing order. Write

$$
g_i=\lambda_i+\sum_{j=1}^{\lambda_i}h_j,\qquad h_1,\ldots,h_t\ge0.
$$

These independent integer spacings describe exactly the prescribed order.

**Affine gap lemma.** Within this order, the exceptional letters in $B(w)$ occur in a fixed order. Their positions and the circular gaps after them are affine functions of the $h_j$.

**Proof.** The run property used first is due to Ghuman, Giaquinta and Tarhio, [PSC 2014, Lemma 10 and Corollary 11](https://www.stringology.org/cgi-bin/getfile.cgi?c=-&n=16&t=pdf&y=2014#page=7), [2019 journal version, §5, Lemma 9 and Corollary 1](https://doi.org/10.3390/a12060124). We recall the argument before deriving the affine ranks.

Split the word into its nonincreasing Lyndon factors. A nontrivial Lyndon word ends in a strictly larger letter than its first. If a positive run of $p$ is split at a factor boundary, the factor ending at that boundary must be a singleton. Otherwise it starts below $p$, contradicting the nonincreasing order since the next factor starts in $p$. That next factor must itself be a singleton, since a longer word starting with $p$ exceeds the one-letter word. Applying this across the run shows that either the whole run consists of singleton factors or it stays intact in a factor containing an exception.

Change the spacings while retaining the factor boundaries, adjusting the number of singleton copies as needed. Lexicographic comparisons at whole runs are preserved. When unequal runs are compared, the first non-$p$ letter after the shorter run, or the end of the word, decides the comparison. Singleton $p$ factors compare with other factors by their first letter and the proper-prefix rule. For a suffix starting strictly inside a positive run, a factor starting below $p$ wins immediately. In a nontrivial factor starting at $p$, all exceptional letters are greater than $p$ and the factor ends above $p$. Starting later inside a run gives a larger suffix than starting at the run's beginning. Thus checking suffixes at exceptional letters and whole-run starts suffices. Every factor remains Lyndon and the factors remain nonincreasing. By uniqueness this is still the factorization.

In each factor containing exceptions, read cyclically. The two ends cannot both be $p$, so this does not merge positive runs. Every exceptional occurrence $e$ has a preceding run of length $G_e$, possibly zero. The rows associated with $e$ start with

$$
p^r e,\qquad 0\le r\le G_e.
$$

Here $e$ also denotes its letter. The row with $r=G_e$ outputs the preceding **exceptional** letter, including when $G_e=0$. Every other row in this group outputs $p$.

Compare the full-run row for $e$ with rows $p^s f$ from another group, or its own. For $s<G_e$ the order depends on $f$ versus $p$. For $s>G_e$ it depends on $e$ versus $p$. For equality, compare the two periodic tails starting at the exceptional letters. They compare by whole runs, so the sign, including a tie, is fixed. Ties may be broken by group index because tied periodic rows have equal last letters. The counts for $s<G_e$, $s=G_e$ and $s>G_e$ are

$$
\min(G_f+1,G_e),\qquad [G_f\ge G_e],\qquad \max(G_f-G_e,0).
$$

Each is affine on this order. The singleton rows $p^\omega$ lie on a fixed side and contribute a sum of entire run lengths. Summing gives an affine rank. The relative order of the full-run rows is fixed by the same comparisons. Taking differences of consecutive ranks, adding the length for wraparound and subtracting one proves the lemma. $\square$

It follows that the output at $h=0$ and at each of the $t$ unit vectors determines the exact formulas. Finite sampling alone would not justify extrapolation. For three exceptions the largest base or unit sample has length at most $3+1+2+3+4+4=17$.

## 2. Symbolic proof of the upper bound

Represent a rotation class by a triple of exceptional letters and the three nonnegative gaps **after** them. Rotate the exceptional triple to its lexicographically least cyclic order. If all three letters coincide, retain all cyclically equivalent gap representations. The domain for each order is

$$
U=\{(i,j,l)\in\mathbb N^3:i+j+l>0\}.
$$

Let $E\subset U$ be the boundary where at least one gap is zero. Every cut occurs among the permutations of the exceptional letters and the 149 nonzero weak orders of four lengths relative to zero. To see the count, first choose the nonempty subset of positive coordinates and then an ordered partition of that subset into levels. This gives $4+6\cdot3+4\cdot13+75=149$.

For each cut, the source gaps are $(g_1,g_2,g_3+g_0)$ before canonical rotation. The affine gap lemma gives the destination gaps. Existentially eliminate the nonnegative spacings from these six linear equations. Taking the union over cuts gives a one-call relation $R$ between triples, indexed also by the exceptional orders. It preserves the sum of the gaps. The verifier checks this explicitly, so a path cannot jump between lengths.

Choose a center consisting of the exceptional letters in sorted order with all $k$ copies of $p$ in one gap. The center is a family with exactly one class per $k$. The table lists every check. Letters are ranks, and the gap number is one-based in the sorted triple.

| $p$ | Sorted exceptions | Center gap | To center | From center |
| --- | --- | ---: | ---: | ---: |
| a | bbb | 3 | 4 | 2 |
| b | aaa | 3 | 4 | 2 |
| a | bbc | 3 | 4 | 2 |
| b | aac | 1 | 4 | 2 |
| c | aab | 3 | 4 | 2 |
| a | bcc | 3 | 4 | 2 |
| b | acc | 1 | 4 | 2 |
| c | abb | 1 | 4 | 2 |
| a | bcd | 3 | 4 | 2 |
| b | acd | 3 | 4 | 2 |
| c | abd | 3 | 3 | 3 |
| d | abc | 3 | 4 | 2 |

For a set $S$, write $F(S)=S\cup R(S)$ and $P(S)=S\cup R^{-1}(S)$, including all equivalent gap representations. The preimage operation $P$ collects sources that can reach $S$ **by a forward call**. Write $H$ for the center. For the rows marked $4+2$ the verifier checks

$$
U\subseteq P(E),\qquad E\subseteq P^3(H),\qquad U\subseteq F^2(H).
$$

For the row marked $3+3$ it checks $U\subseteq P^3(H)$ and $U\subseteq F^3(H)$. Each statement is checked for each exceptional order. The center at a given length is unique up to rotation, so concatenating the two forward paths proves the bound.

The program uses [isl](https://libisl.sourceforge.io/user.html) via islpy for exact sets and relations of integer points. It checks an inclusion by subtracting covering pieces from the target and requiring an empty remainder. At radius three it applies the relation to individual pieces of the radius-two set, starting with simpler pieces. For a boundary target it restricts the last preimage to that boundary. Skipping a complicated piece can only leave more points uncovered. The script never treats a timeout or nonempty remainder as success. The computer-assisted proof depends on the code and integer-set library. It is not a Lean formalization.

## 3. A lower bound with explicit endpoints

Suppose $k\ge3$. Take $w=ab^kdc$ and $z=ab^kcd$. Represent every class by its rotation starting with the unique $a$. The closed one-step forward neighborhood of $w$ is

$$
\{ w,\ ab^{k-1}dbc,\ ab^{k-1}cbd\}
\ \cup\ \{acb^idb^{k-i}:0\le i<k\}.
$$

Indeed $w$ is Lyndon and $B(w)=cab^{k-1}db$. Cutting at $c$ gives the factors $c,ab^kd$ and output $dab^{k-1}cb$. For the cuts $b^tdcab^{k-t}$ the last factor is $ab^{k-t}$. Its rows precede all other rows, contributing $b^{k-t}a$. For $t>0$ the other factor $b^tdc$ contributes $cb^{t-1}db$, and at $t=0$ the two singleton factors contribute $cd$.

The closed one-step **incoming** neighborhood of $z$ is

$$
\{z,adcb^k\}
\ \cup\ \{ab^vdb^vcb^{k-2v}:0\le 2v\le k\}
\ \cup\ \{ab^vcb^{k-v}d:0\le 2v+1\le k\}.
$$

To verify it, invert all cuts of $z$. The cut $ab^kcd$ yields $dcb^ka$ and the cut $dab^kc$ gives a single cycle spelling $z$. For $L=b^tcdab^s$ with $s+t=k$, the one-based inverse-LF permutation sends row 1 to $t+3$, rows $2$ through $t+1$ to their predecessors, rows $t+2$ through $k+1$ ahead by two, and rows $k+2,k+3$ to $t+1,t+2$ respectively. For $s=2v$ the cycle starting at 1 reads $ab^vdb^vcb^t$. For $s=2v+1$ the row-1 cycle reads $ab^vcb^t$ and the other cycle reads $b^{v+1}d$. Rotating their concatenation gives the last set.

The neighborhoods are disjoint. The incoming classes with a positive initial $b$-gap, except $z$, have at most $\lfloor k/2\rfloor<k-1$ initial copies. Among those with zero initial gap, the only one starting $ac$ has all $k$ copies between $c$ and $d$. Thus two steps cannot suffice. For $k=2$ the pair `abbdc` and `abcdb` is checked by direct enumeration in [three_lower.py](three_lower.py).

An independent counting argument works for $k\ge11$. From $ab^{k-4}cb^4d$ take the eight cuts $b^tcb^4dab^{k-4-t}$ for $0\le t\le7$. The last factor contributes $b^{k-4-t}a$ first. The [two-exception rank table](two-exceptions.md#both-letters-above-the-repeated-letter) for the other factors gives the canonical output $adb^hcb^{k-h}$ with $h=3-t$ for $t<4$ and $h=t-4$ otherwise. Four pairs coincide, so there are at most $k-1$ distinct one-call outputs. The two-step ball has at most $1+(k-1)(k+4)<(k+1)(k+2)$ classes. The right side counts all classes by fixing the unique $a$ and placing $c,d$.

## 4. Reproduction

Use Python 3.11 in an isolated environment, from the repository root.

```sh
python3 -m pip install islpy==2026.2.2
python3 -B BBWT/notes/three.py --check 14
python3 -B BBWT/notes/three.py --reference
python3 -B BBWT/notes/three_lower.py
python3 -B BBWT/notes/check_affine.py
```

The first symbolic run used Duval factorization and concatenation comparisons. The second rebuilt every symbolic relation with least-suffix factorization and periodic-prefix comparisons. Both passed. They share the integer-set code. The additional finite test checked the entire bounded relation against literal rotations and an independent transform on 146,832 labelled cuts, then searched 1,157,656 ordered pairs for $1\le k\le14$. The largest observed distance was three. The lower-bound script checked the two neighborhood formulas through $k=100$, direct paths for $2\le k\le10$, and 720 instances of the collision formula. The [affine stress test](check_affine.py) predicted the exceptional order and absolute output positions in 5,400 seeded examples with one through nine exceptional letters. None of the finite distance experiments establishes that three always suffices.
