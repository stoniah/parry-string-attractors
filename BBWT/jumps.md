# Sorting BBWT paths faster when one letter dominates

31 December 2026 · [Exact path bound in Lean](Jump.lean) · [Path constructor](jumps.py) · [Tests](../Audit2026/jump_check.py) · [Audit and priority](../Audit2026/diameter.md)

Research draft. Let $B$ be the bijective Burrows–Wheeler transform and $I$ its inverse. Each costs one. Cyclic rotations are free. The earlier [descending suffix construction](README.md) sorts in at most $2(n-k)$ calls, with $k$ the frequency of the **minimum**. Here several equal letters can be placed in the same round. This gives a sublinear bound whenever all but a vanishing fraction of the letters are equal, at **any rank**.

## 1. Quantitative result

Let the nonempty input have length $n$, minimum $a$ and counts $c_x$. Write $m_x=\sum_{y<x}c_y$. Define $h_m(r)$ for $m\ge1$ as the number of iterations needed to reach zero by

$$
r\gets r-\lceil r/m\rceil .
$$

Write $H=\sum_{x>a} h_{m_x}(c_x)$. Sorting takes at most $2H$ calls. The two-way diameter on the content class is at most $4H$. In particular, if $q=n-\max_x c_x>0$, the diameter is

$$
O\!\left(q\left(1+\log(n/q)\right)\right).
$$

For $q=0$ the cost is zero. Always $H\le n-c_a$. These bounds count actual transforms of the full word. Replacing inverses by forward powers gives reachability, without a comparable length guarantee.

## 2. A forced block in the inverse

Start with $a$ at the front. Maintain $avS$ where $S$ is a suffix of the nondecreasing target. Stop when the word is sorted. Otherwise let $x=\max(v)>a$, $r$ its multiplicity in $v$, and $m=m_x$. The sorted first column is $F=A x^r S$ with $|A|=m$ and all of $A$ strictly below $x$.

Rotate once left to get the last column $L=vSa$. Number rows from one. The inverse LF permutation $\psi$ carries the $i$-th copy of each symbol in $F$ to its $i$-th copy in $L$. Cycles are read along $\psi$ from their least row, spelling the symbols of $F$. The factor containing the least row overall comes last.

The occurrence of $a$ matching $L[n]$ leads to row $n$. Throughout the final $|S|$ rows $\psi$ decreases the index by one. This follows by stable matching even where $S$ begins with more copies of $x$. We thus read $a\,\mathrm{rev}(S)$ and reach row $m+r$. Now for $1\le i\le r$,

$$
\psi(m+i)=i+b_i,\qquad 0\le b_i\le m-1,
$$

where $b_i$ counts smaller letters before the $i$-th occurrence of $x$ in $v$. One smaller letter, the final $a$, is still missing. Thus the index goes down by **at least one and at most $m$** while in these $r$ rows. Starting at the largest of them forces at least $j=\lceil r/m\rceil$ visits before exit. None of the high rows can be the least of this cycle, since the cycle also contains the earlier $a$ row. Consequently

$$
I(L)=P\,a\,\mathrm{rev}(S)x^j Q
$$

as a literal factorization. The lower bound on visits is attained locally for $v=x^r a^{m-1}$, since every jump then has size $m$.

Rotate to $\mathrm{rev}(S)x^j QPa$. The initial descending block consists of singleton Lyndon factors above or tied with every remaining letter. Their rows are last up to harmless equalities. Applying $B$ gives $B(QPa)x^j S$, starting with $a$ by the first-letter rule. This finishes a two-call round. Any occurrence of the **whole** longer block suffices. Choosing the first occurrence of just $a\,\mathrm{rev}(S)x$ may miss the longer run.

Process letters in decreasing order. The number of smaller symbols stays fixed throughout each phase. Using exactly $j$ gives the recurrence in Section 1. Using every additional $x$ immediately available after that block only helps because $r-\lceil r/m\rceil$ is nondecreasing in $r$. Reverse the second sorting path to join two anagrams. Every paid pair still consists of $I$, a rotation, and $B$.

## 3. Estimating the number of rounds

Charge $1/\lceil i/m\rceil$ to each discarded counter value $i$ from the new value plus one through the old value. Each round earns at least one. Therefore

$$
h_m(c)\le\sum_{i=1}^{c}\frac{1}{\lceil i/m\rceil}
\le \begin{cases}
c & c\le m,\\
m+m\ln(c/m) & c>m .
\end{cases}
$$

The second case uses a harmonic tail bounded by an integral. Choose any most frequent letter. All the other contributions total at most $q$. If the chosen letter is the minimum its contribution vanishes. Otherwise at most $q$ letters lie below it. Increasing $m$ to $q$ only increases the estimate. This proves the claimed order uniformly.

## 4. A limitation of the algorithm

The order above is sometimes necessary **for this construction**, even when a shortest path costs one. Take $a<b<c$, $m\ge2$ and

$$
w=a c^R b^{m-1}.
$$

There is only one possible initial minimum. During the phase placing $c$ the current word has form $avc^t$. Suppose $v$ begins with $D$ copies of $c$ and put $d=\lfloor D/m\rfloor$. Assume $d\ge1$. The word cannot yet be circularly sorted because its only $a$ is followed by $c$ while some $b$ remains.

In the inverse of $vc^ta$ every row for a smaller symbol maps beyond position $D$. Each subsequent $c$ row decreases by at most $m$, so the next $d$ symbols after each smaller symbol are $c$. No cycle can consist entirely of $c$ rows because those indices strictly decrease. Canonical cycle cuts preserve the claimed runs. Rotate at the occurrence spelling row $n$ and use the full run following $a$, as in the executable. This gives $c^{t'}Wa$ with $W$ beginning in $b$ and each of its $m-1$ letters $b$ followed by at least $d$ copies of $c$.

Every Lyndon factor of $W$ begins in $b$, since an initial singleton $c$ would have to precede the first $b$ in $W$. Every factor ends with at least $d$ copies of $c$ since a cut can occur only before a $b$. The first $(m-1)d$ periodic rows are exactly those beginning $c^j b$ with $0\le j<d$. All emit $c$. Thus $B(W)$ begins with at least $(m-1)d$ copies of $c$. The next word is $a B(W)c^{t'}$ by the singleton rules. We have proved

$$
d_{\rm next}\ge\lfloor(m-1)d/m\rfloor=d-\lceil d/m\rceil.
$$

Consequently the algorithm needs at least $h_m(\lfloor R/m\rfloor)$ rounds. For $R=m^4$ the initial $d$ is $m^3$. After $s$ rounds the lower bound is $(1-1/m)^s(m^3+m)-m$, by dropping less than one per rounding. For $s\le(m/4)\ln(R/m)$ this stays at least $m^{3/2}-m$, using $\ln(1-1/m)\ge-2/m$. This forces $\Omega(q\log(n/q))$ rounds as $m=q$ grows.

Yet rotating $w$ once left gives a nonincreasing word. Its singleton factors sort in **one forward call**. Zero calls cannot suffice. The example establishes an unbounded approximation ratio, and leaves open whether every content class has two-way diameter $O(q)$.

## 5. Formal and algorithmic scope

[Jump.lean](Jump.lean) imports the original concrete transform. `rankJump` proves the stable rank displacement, `growMany` iterates actual decoding adjacencies, and `jumpSorting` and `jumpDiameter` give paths of cost exactly twice and four times `rounds` respectively. This function reads the reversed sorted target. When $x$ is at its head, the tail contains $r-1$ more copies and $m$ smaller symbols, so it removes the head and $(r-1)\mathbin{/}m$ further copies using integer division. This is the schedule with exactly the guaranteed batch size. The estimates, greedy variant, runtime and example in Sections 3–4 are informal.

With dense ranks, linear inverse LF, and a [linear BBWT algorithm](https://doi.org/10.4230/LIPIcs.CPM.2021.7), time is $O(n(1+H))$ including rotation offsets and explicit transforms. The [executable](jumps.py) records row $n$ while decoding, takes the maximal available batch and uses cyclic prefix doubling in each factor for $O(n(1+H)\log(2n))$ time and $O(n)$ working words. A depth of at least $n$ suffices since rows belong to one factor or two whose periods sum to at most $n$. The optional `bound` routine uses Python counters. Run `python3 -B BBWT/jumps.py acccccccbb` to see the greedy path.

This improves the previous guarantee for a dominant nonminimum symbol. For small fixed numbers of exceptions special cases can already have constant forward distance. See [the audit](../Audit2026/diameter.md) for prior work including Zheng's fully sorted block and the related direct-growth lemmas. Priority is provisional.
