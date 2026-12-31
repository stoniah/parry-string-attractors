# Large entries of the inverse occurrence matrix

31 December 2026 · [Occurrence circuit](containment.md) · [Literal checks](../Audit2026/occurrences.py) · [Binary family](../Audit2026/mirror.py) · [Local Lean proofs](Inverse.lean)

Use the padded text of length $N=n+2$ and the dictionary $E$ of edge words $T_i$ from [the circuit](containment.md). Let $A_{ij}$ count occurrences of $T_j$ inside $T_i$ with overlaps. Set $C=A^{-1}$ and $f_i$ equal to the frequency of $T_i$ in the padded text.

**Theorem.** The maximum absolute entry of $C$ is unbounded even on binary texts. Along a binary family some negative entries have magnitude $\Omega(n/\log n)$. With growing alphabets both signs attain order $n$. In general

$$
\sum_j |C_{ij}|\le 2|T_i|,\qquad
\sum_{i\ne j} f_i |C_{ij}|\le 3 f_j.
$$

## An interval formula

Every letter is in $E$. A longer factor belongs to $E$ exactly when its prefix missing the last letter is right-special and its interior missing both endpoints is left-special, with empty interior allowed. A right-special word has at least two distinct following letters. Left-special is the reflection.

Indeed the prefix must reach a branching node. It is the shortest representative precisely when deleting its first symbol strictly increases its set of ends. For a nonempty interior that is exactly a second left extension. Such an interior cannot start at the left guard because it has the prefix's different right extensions.

Thus nonempty intersections of positional $E$-intervals are $E$-intervals. In a crossing, the new prefix is a suffix of the earlier prefix and its interior is a prefix of the later interior. These inherit right and left branching respectively. Nested intervals and intersections of length one are immediate.

Given $y=Aw$, fix a row word $T_i$. List the inclusion-maximal **proper** $E$-intervals inside it in increasing order of start, hence of end. For an interval $J$ write $y[J]$ for the coordinate indexed by its spelling, taking zero on empty intervals. Then
$$
w_i=y_i-\sum_s y[J_s]+\sum_s y[J_s\cap J_{s+1}].
$$
Every proper occurrence belongs to a nonempty consecutive block of maxima. Its weight is counted once per containing maximum and subtracted once per adjacent pair in that block when computing the proper total. At most $|T_i|$ intervals can be maximal. This gives the row bound. The same proof applies to any dictionary closed under nonempty interval intersections.

For the column bound fix one positional copy $J$ of $T_j$ in the padded text. Two distinct minimal strict superintervals in the family must intersect exactly in $J$, by closure and minimality. Thus there are at most two, one extending left and one right if both exist. Each negative contribution at $J$ comes from one such superinterval. For a positive off-diagonal contribution, the adjacent maxima are exactly these two superintervals. The outer interval is unique as well. If two outer intervals worked, their intersection would contain both maxima and hence would have to equal each outer interval by maximality. This gives at most three off-diagonal contributions per positional copy. Summing **before** cancellation over all occurrences of every outer word gives the weighted column bound.

For integer inputs bounded in absolute value by $M$, inverse and inverse-transpose outputs are at most $2NM$ and $3NM$ respectively, since $1+3f_j\le3N$ with padding. Evaluate the signed circuits modulo a power of two greater than $6NM$ and take signed representatives. This yields exact outputs with constant words per gate for polynomially bounded $M$. The Python reference uses unrestricted integers.

## Linear entries of both signs

All named letters below are distinct unless repeated explicitly. Use $k\ge2$ and fresh external guards. Each construction makes $T=B y$ an edge word. The occurrences of $B$ have followers $x,y$ and the suffix $U$ of $B$ omitting its first letter has two different predecessors.

**Negative.** Set $U=\prod_{i=1}^k abD_i$, $B=rU$ and use the text $B x B y U y$. Each $a$ is a maximal proper interval in $T$. A longer interval containing it cannot end at $a$ or the next $b$, since the preceding letter forces the successor. To end at $D_i$, extending $ab$ left fixes $D_i$, while $abD_i$ itself fails because $b$ has a unique predecessor. To end later within $B$, the prefix contains $D_i$ and its continuation up to the end of $B$ is forced. Ending at $y$ with a proper start at or before this $a$ leaves a nonempty interior ending in the last $D_k$ with forced predecessor, since each $D_k$ ends a copy of $U$. The column $a$ therefore contributes $-k$.

**Positive.** Set $B=\prod_{i=1}^k C_i abD_i$, $U=B[1:]$ in zero-based notation. Use the text
$$
B x B y U y b \prod_{i=1}^k C_i a z.
$$
At each $ab$ inside $T$ exactly two maximal proper intervals contain it, $C_i ab$ and $abD_i$. The auxiliary blocks branch after $C_i a$, while $a$ has different predecessors. The $D_i$ give different successors of $ab$ and the extra $b$ gives its second predecessor. The edge word $ab$ itself uses the two followers of $a$, namely $b,z$.

To end at $b$, extending farther left than $C_i$ rules out the auxiliary occurrence by its predecessor. To end at $D_i$, extending $ab$ left forces this particular $D_i$. A longer prefix through this $D_i$ ending before the last $D_k$ has fixed successor, since no auxiliary occurrence has a $D_i$. Ending at $y$ is excluded by the same forced-predecessor argument as above. The two maxima are adjacent since anything between them in the order would also contain their intersection. Their intersection contributes $+1$ per copy, hence $+k$.

## Binary mirrors

For $h\ge1$ run through all $k=2^h$ binary strings of length $h$. Encode each as $V$ by writing an initial zero, then each bit followed by zero. Concatenate the blocks $\operatorname{rev}(V)\,111\,V$ in lexicographic order of the original strings, obtaining $U$. Put $B=0U$ and take
$$
B\,0\,B\,1\,U\,1.
$$
Again $T=B1$ belongs to $E$. The only runs of ones have length one or three. The marker $111$ belongs to $E$ because $11$ branches right and $1$ branches left.

Fix a marker in $T$. No proper edge interval containing it can be larger than the marker itself.

* Ending exactly with the marker after extending left would require branching after $011$, which forces a third one.
* Otherwise let $d$ be the number of characters after the marker in the prefix omitting the interval's last letter. Let $s$ count the characters included before the marker. If $d<|V|$ and $s>d$, the next symbol is fixed by the mirror at distance $d+1$ on the left. For $s=d=0$ the next symbol is always zero. For $0<s\le d$ the interior still contains the marker, and the right side determines its dropped left character by reflection at distance $s$. For $s=0<d$ the interior begins $110$, which forces a preceding one.
* Once $d\ge|V|$, the right code identifies the block uniquely inside $U$. Up to the end of $B$ its continuation is fixed. For an interval ending at the final 1 of $T$ with proper start, its interior ends in $11V_{\rm last}$, identifying the end of a copy of $U$. The interior starts strictly inside $U$, so its predecessor is fixed as well.

Each marker therefore gives a maximal proper interval and cannot also be an adjacent intersection. The coefficient is $-2^h$ at length $3(4h+5)2^h+5$. Whether magnitude linear in $n$ is possible on binary words remains open here.

The [source comparison](../Audit2026/oc-priority.md) distinguishes ordinary factor order, scattered embeddings and the present selected consecutive-occurrence matrix. The [Lean file](Inverse.lean) checks local interval identities, counting for a single consecutive block and the intersection of two covers given closure. The word classification, both norms and the families are hand proofs.
