# One BBWT index for every substring

30 December 2026 · [Implementation](rotation_index.py) · [Checks](rotation_index_check.py) · [Lean lifetime bound](RotationIndex.lean) · [Earlier rotation algorithm](optimal.md) · [Research log](../../research/log/2026-12-30.md#1947-utc05--indexing-every-substring)

**Priority correction, 31 December.** An [earlier dated repository](../../Audit2026/rotation-priority-update.md) gives the cyclic minority argument and claims a deterministic $\widetilde O(n+d^{4/3})$ algorithm for all rotation run counts, with $d$ the primitive-root length. We withdraw any claim to the first uniform subquadratic solution. The stronger algorithm still needs a proof audit.

**31 December update.** The [two-stack sweep](rotation-fast.md) improves the rotation bound further, bypassing clipping and selection. The [audit](../../Audit2026/rotations.md) records the original text, the missing case in the proof of multiplicity, the corrected attribution and the scope of the checks.

The [online follow-up](deque-index.md) uses weighted selection across progressions and supports edits at both ends. The construction below remains a separate static approach.

A substring can have many Lyndon factors. To query its bijective Burrows–Wheeler transform, most of those factors can be accounted for by **subtracting two suffix counts**. Only the last factor touched by the substring needs to be factored again. Its prefix has at most logarithmically many distinct Lyndon factors.

**Theorem 1 (proposed).** For a length-$n$ text $T$, let $\lambda=\log_2(2n)$, with $n\ge1$. A deterministic index built in $O(n\lambda^3)$ time and $O(n\lambda^2)$ words supports the following operations on the BBWT of **any** nonempty substring. The model uses constant-time letter comparisons and arithmetic on $O(\lambda)$-bit indices and counts.

| Operation | Worst-case time |
| --- | ---: |
| Open a substring view | $O(\lambda^4)$ |
| Count keys strictly below a supplied periodic row of any interval of $T$ | $O(\lambda^4)$ |
| Find the strict rank of a source position's periodic row | $O(\lambda^4)$ |
| Find the key or letter at an output position | $O(\lambda^7)$ |
| Select the position of a given letter occurrence | $O(\lambda^7)$ |
| Count a letter in a prefix of the output | $O(\lambda^8)$ |

Strict row rank counts **smaller keys**. Letter rank counts **occurrences**. Equal periodic keys therefore share the same strict row rank, even though their occurrences occupy different slots.

**Theorem 2 (proposed).** All BBWT run counts for all rotations of one length-$n$ word can be computed in $O(n^{3/2}\lambda^5)$ deterministic time and $O(n\lambda^2)$ words. This improves the exponent of the [earlier bound](optimal.md) from $5/3$ to $3/2$, using more space. The earlier theorem for arbitrary sequences of interval repartitions remains separate.

## Example

Run from `BBWT/notes` with Python 3. The convention is zero-based positions, half-open intervals and left rotations.

```python
from rotation_index import TextIndex, profile

index = TextIndex("abacabad")
v = index.fragment(0, 7)                 # abacaba = abac | ab | a
assert "".join(v.access(i) for i in range(7)) == "abcbaaa"
assert v.rank("a", 5) == 2              # abcba
assert v.select("b", 1) == 3
assert v.row_rank(6) == 0
assert profile("banana") == [4, 3, 5, 4, 5, 3]
```

## 1. Compressing the collection of suffix factorizations

A factor $[l,r)$ contributes one row per $l\le i<r$, with infinite key $(T[i:r]T[l:i])^\omega$ and letter immediately preceding $i$ inside that cycle. BBWT sorts these rows over the nonincreasing Lyndon factors. Common keys have a common emitted letter, seen just before a common period boundary. All arguments below use multiset counts.

For each cut $t$ consider the factorization of $T[t:n]$. Prepending one letter and merging it to the right while the first two factors are strictly increasing produces the next factorization, since the concatenation of increasing Lyndon words is Lyndon. Only one new interval survives that update, starting at $t$. Popped intervals never return. Thus there are $n$ interval records, each with a consecutive lifetime of cuts $[b,l+1)$ for a factor $[l,r)$. Build these records by a stack, using the substring comparisons of [the interval rank index](optimal.md#3-strict-rank-among-the-rotations-of-one-interval). The implementation reuses the suffix half of `transitions`. It does not assume $T$ is a least rotation.

Write $m=r-l$ and $s=l+1-b$. If $m\le s$, **store** its $m$ rows for use throughout its lifetime. Otherwise **defer** its rows and record the interval once per active cut. The following bound makes both choices affordable.

**Lifetime lemma.** $\sum \min(m,s)\le n\lfloor\log_2(n+1)\rfloor$. At each cut $t$ at most $\lfloor\log_2(n-t+1)\rfloor$ active intervals are deferred.

Charge a record to the last $\min(m,s)$ cuts of its lifetime. At a charged cut $t$, its distance $l-t$ from the cut is less than $m$. List the charged intervals from left to right. If the preceding charged intervals cover a span of length $d$ from $t$ up to their last right endpoint, the next starts at distance at least $d$ and has length at least $d+1$. The span becomes at least $2d+1$. Beginning at zero, $j$ charges therefore require $2^j-1\le n-t$. Sum over cuts. Every active deferred interval is charged. [Lean](RotationIndex.lean) proves the bound for any list of records whose active intervals fit in text order.

Sort all stored rows once. Use a segment tree over cut times. Send each stored row to the $O(\lambda)$ disjoint canonical nodes of its lifetime in this sorted order. Along a time query path each active stored row appears exactly once, in one of $O(\lambda)$ sorted lists. For each text position also retain the stored intervals containing it, ordered by birth. To locate its active owner, scan that cut's deferred list first. If absent there, the latest stored birth at or before the cut gives the owner, because the active intervals partition the suffix. This lookup is only used for positions in that suffix.

The $O(n\lambda)$ stored rows take $O(n\lambda^3)$ time to sort with $O(\lambda)$-time comparisons. Distributing them and sorting the owner lists fits in $O(n\lambda^2)$ space and time after that sort. The deferred lists have $O(n\lambda)$ total entries.

Let $S_t(Q)$ count all rows strictly below $Q$ in the suffix at $t$. Binary search the stored lists. For each deferred interval use [the single-interval rank algorithm](cycle_rank.py), taking $O(\lambda^3)$ time per interval. Thus $S_t(Q)$ takes $O(\lambda^4)$ time.

## 2. Cutting the last factor

Given $[L,R)$, locate the owner $[x,y)$ of $R-1$ in the suffix at $L$. The whole factors before $x$ stay unchanged. Indeed, the first Lyndon factor of $T[x:R]$ is a prefix of $T[x:y]$, hence no greater than the previous factor. Also, the factors of the suffix at $L$ starting at $x$ form exactly the factorization of the suffix at $x$, by uniqueness. Therefore the strict rank function of the substring is

$$C(Q)=S_L(Q)-S_x(Q)+\sum_{j=1}^k e_j\,A_{v_j}(Q),$$

where $T[x:R]=v_1^{e_1}\cdots v_k^{e_k}$ is the grouped Lyndon factorization and $A_v$ counts rotations of one copy below $Q$. The subtraction cancels the **whole** suffix at $x$ before the clipped portion is restored. This handles both $L=x$ and $R=y$.

### Why there are few distinct factors

Let $U$ be a nonempty prefix of a Lyndon word $F$, and write $U=v^a Z$ where $v$ is its first Lyndon factor and $a$ the full initial multiplicity. If $Z$ is nonempty then **$Z$ is a proper prefix of $v$**.

All factors of $Z$ are Lyndon words $f<v$. For each one, $fv^\omega<v^\omega$. This is immediate at a mismatch. If $f$ is a proper prefix of $v$, deleting it from $v$ leaves a suffix greater than $v$, with a mismatch before that suffix ends. This proves the same inequality. Prepending the factors from right to left now gives $Zv^\omega<v^\omega$. If $Z$ differs from $v^\omega$ within $Z$, its first difference is smaller. At that index $F$ still matches $v^\omega$, since it begins with $v^a Z$. Thus $F$ would exceed its suffix starting at $a|v|$, a contradiction. So $Z$ is a prefix of $v^\omega$. If it contained a full first copy of $v$, its first factor, the longest Lyndon prefix, would have length at least $|v|$ and would be no smaller than $v$. This is impossible.

Now $|Z|<|U|/2$ and $Z$ is again a prefix of a Lyndon word, namely $v$. It need not itself be Lyndon. For example $F=\mathtt{aabaac}$ and $U=\mathtt{aabaa}$ give $Z=\mathtt{aa}$. Repeating gives $k\le\lfloor\log_2 |U|\rfloor+1$. This decomposition is already [Urabe et al., Lemma 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol105-cpm2018/LIPIcs.CPM.2018.19/LIPIcs.CPM.2018.19.pdf#page=6). [Amir et al., §9.1](https://link.springer.com/article/10.1007/s00453-020-00744-0) also clip and refactor the last factor for internal Lyndon queries. See also [Kociumaka, §3.1](https://arxiv.org/pdf/1601.08051#page=5).

### Recovering the powers

The last factor is the least nonempty suffix of the current fragment. Its multiplicity is the number of trailing copies of that factor. Write the final group as $v^a$. If another copy of $v$ ended immediately before it, consider the first earlier factor $g$ touched by this copy. The nonempty suffix of $g$ starting there, possibly all of $g$, is at least $g>v$ by Lyndon order. But it is a prefix of $v$, even when the copy crosses several factor boundaries. This contradiction rules out every extra copy. [Lean](../../Audit2026/Trailing.lean) checks the least-suffix and multiplicity implications on lists of Lyndon factors. If the last copy has length $p$, the multiplicity is one plus the longest matching suffix length between the fragment with its last $p$ letters removed and the fragment with its first $p$ letters removed, divided by $p$ and rounded down.

The index implements a simple $O(\lambda^3)$ minimal suffix query. Group suffix lengths of the fragment by $h\le d<2h$ for powers of two $h$. In each band find the least length-$h$ prefix via a range minimum on ordinary suffix ranks over its starting positions. Find the starts in the band matching that prefix by a suffix-array interval and range counting. They form an arithmetic progression, since their span is less than $h$. Along the progression the finite candidate suffixes are monotone, because moving one step left prepends the same word. Compare the two endpoints and minimize across bands. This uses the same [short-window occurrence fact](https://arxiv.org/pdf/1311.6235#page=2) and comparison argument as [the previous rank proof](optimal.md#where-a-wrap-can-change-the-answer). Longest matching suffixes use the doubling table backwards. Faster minimal suffix algorithms are [already known](https://arxiv.org/abs/1601.08051).

Opening the view and evaluating $C$ each cost $O(\lambda^4)$. For a source position before $x$, recover its owner in the suffix at $L$. In the clipped portion use its offset modulo the factor length to find an equivalent row of the representative copy. Applying $C$ gives the strict row rank.

## 3. Selecting a periodic key

Let $K$ be the key at output position $j$, still unknown. For **any** query key $Q$,

$$C(Q)\le j\quad\Longleftrightarrow\quad Q\le K.$$

This remains true with ties and with keys outside the substring. It is enough to find a collection of sorted candidate lists that contain $K$, binary search each for its last admissible key, and take the largest answer. Extraneous candidates are harmless.

Use all the stored lists for the suffix at $L$ if $L<x$. The remaining possibilities come from $O(\lambda)$ intervals, namely deferred whole factors before $x$ and one representative per power in the clipped portion. We cannot list all their rows.

**Bracketing.** Sort the $n$ periodic rotations of the full text as anchors once. Find the last anchor at most $K$ and the first strictly greater by the predicate above, omitting a missing side. If $K$ comes from position $i$ of an interval $[l,r)$, the anchor starting at $i$ agrees with $K$ on the first $r-i$ letters. At least one of the two neighboring anchors shares that prefix, since a prefix class is a lexicographic interval.

For each neighbor and each remaining interval, again take bands $h\le r-i<2h$. Keep the starts matching the anchor for $h$ letters. In the correct band this includes the desired start for at least one neighbor. Each band yields one arithmetic progression by the short-window fact. Its periodic rows are monotone, since the earlier key prepends the same word to the later key. Compare the endpoints to orient the list. It supports direct access by progression arithmetic. This gives $O(\lambda^2)$ lists, each needing $O(\lambda)$ strict rank tests at $O(\lambda^4)$ time each. The anchor search and progression construction fit in the resulting $O(\lambda^7)$ time.

A returned descriptor may lie outside the substring. Its infinite key is exact, so its preceding letter and its one-letter shift are also exact. No claim is made about a particular occurrence among ties.

### Letter queries

To select occurrence $k$ of letter $c$ in the last column, locate the $k$-th copy of $c$ in the first column. This column is the sorted substring. Count letters below and at most $c$ by two rectangles restricting full-text suffixes by first letter and starting position. Call the resulting first-column position $j$ and its selected key $Q$. Let $Q'$ drop the first letter. The desired last-column position is

$$C(Q') + j-C(Q).$$

Indeed cyclic shifting bijects rows starting with $c$ with those emitting $c$, in order because the common first letter is removed. Equal-key groups correspond as whole groups, since equal shifted keys have the same preceding letter. The formula transfers the offset inside the group. Binary search on occurrence number then gives prefix rank in $O(\lambda^8)$ time. These are the standard stable first-to-last semantics. See also [Bannai et al. on BBWT indexing](https://koeppl.github.io/bin/paper/infcomp24bbwt.m.pdf).

## 4. Faster optimal rotation

Apply the index to $WW$, where $W$ is a least rotation of the given word. Rotation $t$ is the substring $[t,t+n)$. A position $i$ of $W$ is represented by $i$ if $i\ge t$, and $i+n$ otherwise. This supplies exact ranks to [the short-context algorithm](optimal.md#4-maintaining-one-block-of-rotations), independent of how many factors have changed since a rebuild.

Set the context depth and edit budget both to $\Theta(\sqrt n)$. The total number of edited factor intervals is linear. There are $O(\sqrt n)$ blocks, each with $O(n)$ short descriptors, costing $O(n\lambda^2)$ per block. The [halving argument](optimal.md#2-few-rows-need-exact-ranks) bounds rows needing exact ranks by $O(\sqrt n\,\lambda)$ per rotation. Each costs $O(\lambda^4)$, and each view need only be opened once. Together these prove Theorem 2. The index dominates the space bound. This is a worst-case estimate, with no assertion about practical crossover sizes.

## 5. Size checks and limitations

Three families clarify where logarithms enter this construction. They are bounds on the representations analyzed above.

* At positions $1\le i<2^h$ use letter $h-1-\nu_2(i)$, where $\nu_2$ is the exponent of two dividing $i$. For $\nu_2(i)=j$, the nearest smaller letters on either side are at distance $2^j$, counting the two outside boundaries as smaller. The intervening letters are strictly greater. Thus the factor starting there has length and lifetime both $2^j$. Indeed it begins at a unique minimum up to the next smaller letter, and a suffix cut includes that factor exactly when it starts after the preceding smaller letter and at or before $i$. The sum of the cheaper costs is $h2^{h-1}$.
* For length $2^{h+1}-2$, place strictly decreasing record letters at zero-based positions $2^j-2$, $1\le j\le h$, filling all other positions with a greater letter. At cut zero the $h$ factors have lengths $2^j$, one more than their respective lifetimes. All are deferred.
* Use $Z_1=a_1$, $Z_{j+1}=Z_j a_{j+1} Z_j$ with increasing letters. $Z_h a_{h+1}$ is Lyndon by induction, concatenating $Z_{h-1}a_h$ and $Z_{h-1}a_{h+1}$, the latter obtained by increasing the last letter. The clipped prefix $Z_h$ has $h$ distinct factors of lengths $2^{h-1},\dots,1$ by the same recurrence and decreasing prefix order.

### Exact maximum of the lifetime sum

In fact the maximum of $\sum\min(m,s)$ for length $n$ over unrestricted alphabets is $\sum_{j=0}^n \operatorname{popcount}(j)$, counting ones in binary. This concerns the accounting quantity, not a lower bound for all indexes.

Form the min-Cartesian tree of the ordinary suffix ranks in position order. At position $i$, let $p,q$ be the nearest strictly smaller ranks to the left and right, using $-1,n$ for missing neighbors. By [the next smaller suffix lemma](https://drops.dagstuhl.de/storage/00lipics/lipics-vol244-esa2022/LIPIcs.ESA.2022.48/LIPIcs.ESA.2022.48.pdf#page=3), the longest Lyndon prefix there has length $q-i$. Iterating next-smaller steps gives exactly the successive record minima from any suffix start, so the active cuts are $p+1,\ldots,i$. Hence $s=i-p$ and $m=q-i$. The subtree spans $(p,q)$, so after completing the tree with external leaves these two numbers are the left and right leaf counts.

Every shape is realizable by taking letters equal to node depths in symmetric order. The root of every subtree is then its unique minimum, regardless of ties elsewhere. Thus the maximum on $N=n+1$ leaves has value zero at one leaf and recurrence

$$f(N)=\max_{a+b=N,\ a,b>0}\big(f(a)+f(b)+\min(a,b)\big).$$

This is exactly the classical recurrence in [Agnarsson, equation (3) and Corollary 1.4](https://arxiv.org/pdf/1106.4997#page=3), giving the stated digit sum. Splitting as evenly as possible attains it, also seen by pairing the popcounts of $2j$ and $2j+1$. The logarithmic-height construction only needs logarithmically many letters.

Run `python3 -B BBWT/notes/rotation_index_check.py --extended` from the repository root. Tests compare explicit periodic rows, two expanded BBWT routines, strict ranks, complete output access, occurrence queries, lifetimes and all rotation counts. [Lean 4.19](RotationIndex.lean) verifies the lifetime inequality under ordered active-interval hypotheses, subtraction arithmetic and tie offsets. It does not formalize the substring index, factorization arguments or time bounds. The [previous proof](optimal.md) gives the underlying comparison and context lemmas. The proposed improvements remain research drafts.
