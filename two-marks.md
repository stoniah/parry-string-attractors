# Two marks suffice for every prefix of a binary non-simple Parry sequence

*Research note · 30 December 2026 · [Formal proof in Lean 4.19](TwoMarks.lean) · [Verification and literature review](README.md)*

For integers $p>q\ge 1$, start at $0$ and iterate

$$
\varphi(0)=0^p1,\qquad \varphi(1)=0^q1.
$$

Let $x$ be the resulting infinite word. A **string attractor** of a finite word is a set of positions such that each distinct nonempty contiguous substring (factor) has at least one occurrence containing a marked position. Write $\gamma$ for its minimum possible size. We use **one-based inclusive** positions.

**Theorem.** For every positive integer $m$,

$$
\gamma(x[1..m]) =
\begin{cases}
1 & 1\le m\le p,\\
2 & m\ge p+1.
\end{cases}
$$

The lower bound follows from the one-letter factors. The proof gives the positions explicitly and extends to varying substitutions.

### What was already known

Dvořáková and Moravcová, [*Attractors of sequences coding β-integers*](https://doi.org/10.46298/dmtcs.16852), *Discrete Mathematics & Theoretical Computer Science* 28(3), article 20 (2026), Definition 37 and Theorem 42, give a minimum pair for each complete block $\varphi^n(0)$ with $n\ge1$. Their [Section 6](https://dmtcs.episciences.org/en/articles/16852/download#page=28) discusses the remaining problem for arbitrary prefixes of non-simple Parry sequences. They also note that the case $p=q+1$ is Sturmian and its prefix sizes were already known.

The first pair below is theirs on complete blocks, with indices shifted to start at one. As the [31 December comparison](Audit2026/pa-priority.md) explains, their result also gives the first range for constant parameters by a short overlap argument. The new proof obligation for all lengths includes the second pair at the switch. The extension gives two overlapping ranges covering **every** length in the binary case, with a matching obstruction for each of the two indicated pairs. The proof is self-contained and makes no claim about non-simple Parry sequences on larger alphabets.

## 1. Construction and example

Allow integers $p_n>q_n\ge1$ at each level $n\ge1$. Define

$$
X_0=0,\quad Y_0=1,\qquad
X_n=X_{n-1}^{p_n}Y_{n-1},\qquad Y_n=X_{n-1}^{q_n}Y_{n-1}.
$$

Let $L_n=|X_n|$, $M_n=|Y_n|$. The $X_n$ are nested prefixes of an infinite word $x$. Constant parameters give the original fixed point. With varying parameters this is the specified recursion, or equivalently $\varphi_1\circ\cdots\circ\varphi_n(0)$ with the rightmost map applied first.

If $m<L_1$, mark position 1. Otherwise take the unique $n\ge1$ with $L_n\le m<L_{n+1}$ and define

$$
\begin{aligned}
a_n&=\sum_{j=0}^{n-1} L_j,&
s_n&=\sum_{j=1}^{n-1} M_j,\\
b_n&=L_n-s_n,&
e_n&=L_{n-1}-s_n,\\
D_n&=L_n-L_{n-1}-1,&
T_n&=L_n+D_n.
\end{aligned}
$$

**Theorem.** Each row gives a minimum attractor throughout the indicated range.

| Prefix length | Positions |
|---|---|
| $L_n\le m\le T_n$ | $\lbrace a_n,b_n\rbrace$ |
| $T_n\le m<L_{n+1}$ | $\lbrace e_n,L_n\rbrace$ |

In the second row, $e_n$ can also be replaced by $e_n+iL_{n-1}$ for any integer $0\le i\le p_n-2$. This extra freedom makes the induction work. For $n\ge2$ the two displayed pairs have exactly one common valid length in this range, namely $T_n$.

**Example.** Take $p=3,q=1$. Then $X_1=0001$, $X_2=00010001000101$, $L_3=48$. At level 2 the table gives $\lbrace 5,12\rbrace$ for lengths 14 through 23 and $\lbrace 2,14\rbrace$ for lengths 23 through 47.

The factor **01000100010** occurs at positions 3–13, then 13–23. The first occurrence misses both 2 and 14. The second hits 14. At length 24 the longer factor **010001000100** first appears at 13–24 and misses both 5 and 12. This is the general mechanism proved in Section 4.

The switch is specific to these pairs. For example, $\lbrace 6,14\rbrace$ works at all three lengths 22, 23 and 24. The theorem is also specific to prefixes. The internal factor at positions 6–20 is **001000101000100**. Within it, **001000**, **101** and **000100** each occur once, on disjoint intervals 1–6, 7–9 and 10–15. Any attractor therefore has at least three positions, and direct enumeration verifies that $\lbrace 1,7,10\rbrace$ works.

Only the two lengths and their running sums are needed to find the marks. Because $L_n>2L_{n-1}$, the construction takes $O(\log m)$ arithmetic steps with unit-cost access to the parameters.

## 2. Two copies of the same factor

Write $P_r$ for the prefix of $x$ of length $r$, with $P_0$ empty. For a nonempty word $V$, write $V^-$ for the word with its last letter deleted.

**Periodicity.** For every $j\ge0$, $Y_j^-$ is a prefix of $X_j$, and $X_j[M_j]=0$ whereas $Y_j$ ends in 1. This holds for $j=0$. At the next level, after $q_{j+1}$ copies of $X_j$, the shorter word continues with $Y_j$ while the longer one starts a further copy of $X_j$. This proves the claim by induction. Consequently $X_{j+1}^-$ is a prefix of $X_j^\infty$. Its deleted final letter is 1, whereas continuing the period would give 0.

For the rest of the proof fix $n\ge1$. Abbreviate

$$
A=X_{n-1},\quad \ell=L_{n-1},\quad L=L_n,\quad
(a,b,e,s,D,T)=(a_n,b_n,e_n,s_n,D_n,T_n).
$$

Thus $X_n^-=P_{L-1}$ has period $\ell$, and all the prefixes under consideration are prefixes of $X_n^\infty$. We have $L>2\ell$, $D\ge\ell$ and $T<2L<L_{n+1}$.

**A shared suffix.** Let $S_n=Y_1\cdots Y_{n-1}$, empty for $n=1$. We prove simultaneously that $S_n$ is a suffix of both $X_{n-1}$ and $X_n$. The base case is immediate. For the induction step use the two identities

$$
X_n=X_{n-1}^{p_n-q_n}Y_n,\qquad
X_{n+1}=X_n^{p_{n+1}}Y_n.
$$

The first has a copy of $X_{n-1}$ immediately before $Y_n$ because $p_n-q_n\ge1$. The second has a copy of $X_n$ there. Both copies end in $S_n$ by induction, so both new blocks end in $S_{n+1}=S_nY_n$. Moreover,

$$
e_1=1,\qquad e_{n+1}=e_n+(p_n-q_n-1)L_{n-1}\ge1.
$$

Hence $1\le e\le\ell$, $b=L-\ell+e$, and $b>\ell$. Also $a_n\le M_n$ by induction from $M_n=q_nL_{n-1}+M_{n-1}$. In particular $a_n-1\le D_n$ and $a_n<b_n$, since $L_n-M_n=(p_n-q_n)\ell\ge\ell>s$.

**Key identity.** At length $T$ the same word occurs in two places,

$$
\boxed{\quad x[e+1..L-1]=S_nP_D=x[b+1..T].\quad} \tag{1}
$$

On the left, the first copy of $A$ ends with $S_n$ and the remaining $D$ letters restart the period $\ell$. On the right, $X_n$ ends with $S_n$ and the next $D$ letters restart the period $L$. The second copy is shifted by $L-\ell$. For $n\ge2$ we have $s>0$, so position $\ell$ in the first copy corresponds to position $L$ in the second. At $n=1$ the copies start immediately after these positions.

## 3. Proof of the theorem

Induct on $n$, keeping the extra choices of $i$ in the second row. At $n=1$ all relevant words are prefixes of $(0^{p_1}1)^\infty$ of length at least $p_1+1$. The first 1 and any one of the initial zeros suffice. A factor containing a 1 can be shifted left by whole periods until it contains the first 1, and any all-zero factor fits around the marked zero in the first run.

### First range

Suppose $n\ge2$ and first consider $X_n$ itself. Write $a'=a_{n-1}$, $b'=b_{n-1}$ and $p=p_n$. Then

$$
a=\ell+a',\qquad b=(p-1)\ell+b'.
$$

First cover $P_{L-1}$. A leftmost occurrence in it starts at most at $\ell$ by periodicity. If it ends at or beyond $a$, it hits $a$. Otherwise the factor belongs to $P_{a-1}$, and

$$
\ell\le a-1=\ell+a'-1\le T_{n-1}
$$

by $a'-1\le D_{n-1}$. The previous level's first pair therefore gives an occurrence inside $P_{a-1}$ meeting $a'$ or $b'$. Shift it right by $\ell$ in the first case, or by $(p-1)\ell$ in the second. It now hits $a$ or $b$, respectively. Both shifts preserve the factor because $P_{L-1}$ has period $\ell$ and the new end is at most $p\ell+a'-1\le p\ell+M_{n-1}-1=L-1$.

Now let $L\le m\le T$. Any factor absent from $P_{L-1}$ has a leftmost occurrence starting at or before $L$ by period $L$ and ending at or after $L$. If it misses $b$, it lies in $x[b+1..T]$, which occurs in $P_{L-1}$ by (1). Thus the first pair covers the entire range.

### Second range

Take $T\le m<L_{n+1}$. Any factor absent from $P_{L-1}$ has a leftmost occurrence containing $L$, by period $L$. It suffices to cover all factors of $P_{L-1}$.

The previous level's second range includes length $L-1$, because $T_{n-1}<2\ell<L$. At that level choose $i=p_{n-1}-q_{n-1}-1$, an integer between $0$ and $p_{n-1}-2$. The recurrence for $e_n$ shows that **$\lbrace e,\ell\rbrace$ attracts $P_{L-1}$**.

Take an occurrence certified by this pair. If it hits $e$, keep it. Otherwise it hits $\ell$ and starts after $e$. It therefore lies in the left copy in (1). Shift to the right copy. The occurrence now hits $L$, and it fits since $m\ge T$. This proves the basic second pair.

To get the additional choices, put $z=e+i\ell$ for $0\le i\le p-2$. For any retained occurrence at $e$ in $P_{L-1}$, shift right by the least nonnegative multiple of $\ell$ making its end at least $z$. This uses at most $i$ periods, so its start stays at or before $z$. If a shift is needed its end is at most

$$
z+\ell-1\le p\ell-1\le L-1.
$$

The shift is legal by periodicity. Occurrences already certified by $L$ stay unchanged. This finishes the induction. Every prefix in these ranges contains both letters, so the pairs are minimum. $\square$

## 4. Why the two displayed pairs switch at exactly $T$

Fix $n\ge2$. The statements here concern the specific pairs in the table. Other optimal pairs may work over different intervals.

First, **$A$ has no period $h$ with $1\le h\le e$**. Put $d=L_{n-2}$. The word $A^-$ has period $d$, but $A[\ell]=1$ and $A[\ell-d]=0$ by Section 2. Also $s\ge M_{n-1}>d$, so $h\le e=\ell-s<\ell-d$. A period $h$ of $A$ would imply

$$
A[\ell]=A[\ell-h]=A[\ell-h-d]=A[\ell-d],
$$

where the middle equality uses the period of $A^-$. This is impossible.

Let $U=S_nP_D$ from (1). Its first two occurrences start at $e+1$ and $b+1$. To see this, consider any occurrence starting earlier than $b+1$.

* If the occurrence lies in $P_{L-1}$, it starts at most at $e+1$ by length. An earlier start would yield two equal length-$\ell$ windows in $A^\infty$ separated by some $1\le h\le e$, since $|U|\ge D\ge\ell$. Equality across a whole period makes $A^\infty$ invariant under that shift, contrary to the preceding paragraph.
* Otherwise the occurrence contains position $L$. It cannot include $L-\ell$ as well, because $U$ has period $\ell$ but the letters at $L-\ell$ and $L$ differ. Thus its start is $b+1-h$ for $1\le h\le e$. The $s$ letters at the beginning of $U$ are followed by $P_D$, of which exactly $h$ letters have been read by position $L$. Comparing the next $\ell-h$ letters with the restart of $A$ after $L$ yields $A[h+1..\ell]=A[1..\ell-h]$. Again $h$ would be a period of $A$.

The first occurrence misses both $e$ and $L$. The second ends at $T$. Thus **$\lbrace e,L\rbrace$ fails throughout $L\le m<T$**.

The first occurrence of $U$ is followed by 1 at $L$. The second is followed by 0 at $T+1$, since $x[T+1]=X_n[D+1]=X_n[L-\ell]=0$. It follows that $U0$ first occurs at $b+1$, missing both $a$ and $b$. Every later occurrence misses them as well. Thus **$\lbrace a,b\rbrace$ fails for every $m>T$**. $\square$

## 5. Reproducible checks

Run `python3 verify.py` with the [companion program](verify.py). It builds words by applying substitutions to letters, then tracks all distinct factors and those with a marked occurrence. It compares the sets at every prefix length in each claimed interval, including both choices at the transition and all extra shifts. This finite check is separate from the proof.

* All 45 fixed pairs with $1\le q<p\le10$, lengths 1 through 240.
* All 1,296 four-level parameter lists with $1\le q_j<p_j\le4$, lengths 1 through $\min(160,L_4)$.
* Four longer examples through length 720, including two with varying parameters.
* A separate search for the first two copies of $U$ and the first copy of $U0$ at levels 2 and 3 of all 10,000 four-level lists with $1\le q_j<p_j\le5$.

All checks passed. The first three batches comprise 214,451 parameter-list and length cases, with overlaps between batches and many coincident words. The fourth batch comprises 20,000 checks of the transition argument. The script also checks that the two deliberately misplaced pairs from the example fail.
