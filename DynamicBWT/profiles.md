# Counting distinct subword complexity sequences of finite words

31 December 2026 · Research draft · [Binary construction](tiles.py) · [Verification](tiles_check.py) · [Audit and priority](../Audit2026/profiles.md) · [Prescribing maximizing sets](gaps.md) · [Fixed weight and periodic profiles](weight.md)

Let $a_k(n)$ count distinct vectors $(d_1,\ldots,d_n)$ on words of length $n$ over an alphabet of size $k$, where $d_j$ counts distinct contiguous factors of length $j$. Letters may go unused. No sentinel is counted.

**Theorem.** Uniformly for $k\ge2$,

$$
\log a_k(n)=\Theta(\sqrt{n\log n}).
$$

This contradicts both exponential asymptotics in [Hannah Vogel, §7, Definition 7.1 and Conjectures 7.1 and 7.2, p. 26](https://arxiv.org/pdf/1309.3441#page=26), the first attributed there to Enayati and Green. It does not address the intended range in Conjecture 7.3. The upper bound is also a short consequence of known PLCP results. The main construction gives the matching lower bound over two letters.

## Upper bound by two partitions

We give a self-contained version. Put $N=n+1$ and append a unique sentinel. Consider all $N$ cyclic starts. At depth $h$, group by the next $h$ letters and try to predict the predecessor. Let $E_h$ be the number of incorrect predictions using a most frequent predecessor per group. Over depths $0,\ldots,N-1$,

$$
\sum_h E_h\le N\lfloor\log_2 N\rfloor.
$$

Indeed, grow a context backwards from each fixed right end. On a mistake the multiplicity after prepending the actual predecessor is at most half the old one. At any depth varying the end visits each start once.

Sort the rotations. Form two multisets $B,G$ of positive parts, each part equal to one plus the common prefix length of a pair of rows. Use adjacent rows with different predecessors for $B$. Use successive occurrences of each predecessor separated by at least one intervening row for $G$.

Within a depth-$h$ group with $r$ runs and $a$ distinct predecessors there are $r-1$ such boundaries and $r-a$ such gaps. Every boundary touches a nonmodal occurrence, so at most $2E_h$ boundaries lie within groups. These internal pairs are precisely those with part greater than $h$. Each partition therefore has total weight at most $2\sum_h E_h$.

Write $C_h$ for the number of distinct cyclic prefixes of length $h$. The group's $a$ left extensions imply $C_{h+1}-C_h=\sum(a-1)$ over groups. This is the difference of the two tail counts. Since $C_0=1$ and $C_j=d_j+j$ for $1\le j\le n$ by the sentinel,

$$
d_j=1-j+\sum_{v\in B}\min(j,v)-\sum_{v\in G}\min(j,v).
$$

No ordering of the parts or pairing between partitions is needed. There are $\exp(O(\sqrt W))$ partitions of weight at most $W\ge1$. Indeed, at $x=e^{-1/\sqrt W}$ the logarithm of the partition product is $\sum_{h\ge1}1/(h(e^{h/\sqrt W}-1))\le\sqrt W\sum h^{-2}$. Multiply the product by $x^{-W}$ to bound the count. Apply this twice with $W=2N\lfloor\log_2 N\rfloor$.

## Lower bound by cyclic columns

Fix an even $t\ge4$ and $M=2^t$. A token is a column $i\in\{0,\ldots,t-1\}$ carrying a bit. The columns advance by one cyclically. A state $(i,u)$ represents $t$ consecutive tokens starting in column $i$, with vector $u$ indexed by column.

A transition discards the first token and appends a new bit in that same column. For each overlap of $t-1$ tokens, specified by the missing column $i$ and the other bits, choose one of two tables on the discarded and appended bits.

* Full. Use each ordered pair once.
* Diagonal. Use each equal pair twice.

View the overlap as an edge of the $t$-cube joining vectors differing at $i$. Keep every odd-column table full. Also keep full the edges of the spanning tree obtained by clearing the highest set bit of each nonzero vector. All remaining tables are independently selectable. There are at least $tM/4-(M-1)=\Omega(tM)$ choices of **sites** for large even $t$.

Each state has indegree and outdegree two counting multiplicities. One can advance without changing the vector, and wait for the column of any desired tree flip. Hence the directed graph is strongly connected. Spell an Euler circuit cyclically by emitting the first token of each visited state, once per departure. Overlap ensures every length-$t$ token word occurs exactly twice and every table is realized with the prescribed multiplicities.

## Binary spelling

Use the following length for a token in column $i$ with bit $b$.

$$
\lambda_i(b)=8M+i+t2^i b.
$$

Its binary tile starts with $b$, followed by `011110` and a fixed-width binary encoding of $2i+b$ with a zero after every bit. Fill with zeros up to the final letter, which is $b$. There is ample space. The marker occurs exactly once per tile since other runs of ones have length at most two, including between tiles.

For an overlap $U$ of $t-1$ tokens let $m(U)$ be its binary length. These lengths are all different. Modulo $t$ the length determines the omitted column by subtraction from the fixed sum of all column contributions. Subtract the known constant terms and divide by $t$ to recover the remaining bits in binary.

Every target length $m(U)$ is at least $8(t-1)M$, greater than twice the maximum tile length $8M+t-1+tM/2$. Any binary factor at least this long contains a full tile. Its marker and header anchor all occurrences at the same relative position and identify the same tile. From a known tile boundary, the next column is known and the next bit identifies the entire next tile. The same holds backwards using final bits. Thus matching copies agree on the identities of even partially covered end tiles. If the factor starts or ends strictly inside a tile, its external letter on that side is forced. Consequently every factor of at least this length with two extensions on **both** sides is made of whole tiles, with exactly the occurrences of its token word.

## Recovering the choices

Let $P_j$ count binary length-$j$ factors on the circle. For each factor of length $m$, let $L,R,E$ be its sets of left letters, right letters and ordered extension pairs. Counting extensions gives

$$
P_{m+2}-2P_{m+1}+P_m=\sum (|E|-|L|-|R|+1).
$$

Only factors branching on both sides contribute. At each target length the synchronization argument lets us count these in tokens. Neighboring columns are fixed, and their bits are exactly the adjacent binary letters.

* Up to $t-2$ tokens all four extension pairs occur since every state occurs. These contributions do not depend on the tables.
* At $t-1$ tokens a full table contributes $+1$, a diagonal table $-1$.
* A $t$-token state occurs twice. It contributes $-1$ if both incident tables are full, since the two occurrences then differ on both sides. Otherwise at least one side is forced and it contributes zero.
* A repeated $t+1$-token word must come from a diagonal table. Both neighboring tables are full by parity, so its two occurrences differ on each side and it contributes $-1$. There are two such words per diagonal table. No $t+2$-token word can repeat, since its two successive transitions include a full one.

Relative to all tables full, switching $U$ to diagonal changes the second difference at $m=m(U)$ by $-2$. For each bit $b$ it adds $2$ at $m+\lambda_i(b)$ and subtracts $1$ at $m+2\lambda_i(b)$, within the range of lengths under consideration. The two incident states for that bit are distinct by phase. No state is incident to two switched tables by parity. Changes thus add, even when lengths coincide. Equivalently compare two choices at their **shortest differing** overlap. Longer overlaps cannot affect that coefficient, and shorter ones agree. The second differences differ by two there.

Finally the circle length $C$ is independent of all choices. Each phase emits $M$ tiles of each bit. Thus $C=M\sum_i(\lambda_i(0)+\lambda_i(1))=\Theta(t4^t)$. If $J$ is the greatest target length, any length-$n$ prefix of the infinitely repeated circle with $n\ge C+J+1$ contains every circular factor through length $J+2$ and no other factors at those lengths. This supplies at least $2^{\Omega(t2^t)}$ distinct **linear binary** profiles. Choose the largest fitting even $t$. Consecutive thresholds have bounded ratio, so $n=\Theta(t4^t)$ and $t=\Theta(\log n)$. The bounds match.

## Independent recovery by counting repetitions

One can dispense with second differences in the lower bound. At length $L=m(U)+2$, begin with $C$ circular starts and subtract the excess copies of each distinct factor. Synchronization identifies the full sequence of touched tokens, including the two partial tokens if present, and their fragment lengths. An occurrence of the token sequence with the given fragments is equivalent to an occurrence of that binary factor.

* For $h\le t$ touched tokens every legal token word occurs $2\cdot 2^{t-h}$ times by completion to a state. This part of the excess is fixed.
* For $h\ge t+2$ at least one transition is full, so there is no excess.
* For $h=t+1$ only a diagonal table at an overlap $V$ contributes excess. For each bit $b$ count one for each pair of fragment lengths $1\le x,y\le\lambda_i(b)$ with $x+y=L-m(V)$, where $i$ is the missing column of $V$.

At the shortest differing overlap $U$, longer overlaps contribute zero, shorter ones agree and the diagonal choice at $U$ adds exactly two excess copies. Thus the raw counts differ already at $m(U)+2$.
