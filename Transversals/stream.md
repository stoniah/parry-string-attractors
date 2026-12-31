# What must a stream of minimal rare words remember?

31 December 2026 · [Original criterion](rare.md) · [Code](rare.py) · [Review](../Audit2026/basis.md)

Let $w$ have length $n$ and alphabet size $k$. A transversal chooses one position per letter. We ask whether **every** transversal meets some occurrence of every nonempty factor. The input describes each occurring minimal rare word $V$ of length at least two by a record $(x,y,p,q)$ giving its first and last letters, the frequency of its prefix $V^-$ without the last letter, and its own frequency. The frequency must drop strictly from both the prefix and the suffix one shorter. Counts include overlaps. The stream is promised to come from a word and contain all such records. It need not reveal the words, their lengths, or their order in the text.

**Results.** A deterministic one-pass test needs $\Omega(k)$ bits on records alone, even for $n=O(k)$, with $n,k$ and record count given. One count per letter suffices, even if records repeat. With read-only random access to the letter frequencies and one record per distinct word, $O(\log(n+2))$ auxiliary bits suffice. This last result requires exact multiplicities of records in the stream. Constructing the records or the frequency table is excluded.

## One count per letter

Reject unequal endpoints. For each letter require that all its drops $d=p-q$ be equal and that each $d\le q$. Store the first positive drop in a zero-initialized array and check as records arrive. This is `from_records` in [rare.py](rare.py). It only uses comparison and subtraction on the counts.

Indeed in an accepted word, the [padded chain description](rare.md#proof) gives, per letter with records, $C$ identical chains of size $h$. All drops are $C$ and the minimum child count is $C$. Conversely if the answer is negative but all endpoints agree, a minimal failure forces unequal chain sizes. The two-vertex word has drop $C$, the number of chains. The word spanning a longest chain has count equal to the number of longest chains, strictly less than $C$. The checks cannot both pass. This also proves the equivalent criterion that the maximum drop is at most the minimum child count in each nonempty group. Any extra copies of valid records are harmless.

A purely record-local filter fails. The two records of `aaaba` are separately the sole records of `aabaa` and `aa`, which both pass.

## A memory lower bound

For even $r$ use $r$ disjoint pairs of letters $a_i,b_i$ and fresh singletons between successive gadgets. Write $a,b$ for the current pair. Encode a subset of $r/2$ indices. Outside the subset use $aba$, inside use $aabaa$. Each $b$ and each separator occurs once, so no minimal rare word can contain one. Only powers of the individual $a$ remain.

First stream the record with counts $(4,2)$ for each included index, in increasing order. Now select an index $j$ and append one record with counts $(2,1)$ for that letter. This is a genuine stream in either case.

* If $j$ was outside, replace its gadget by $aab$. Its only record comes from $aa$. All runs of each particular letter have equal size, and the test passes.
* If $j$ was inside, replace its gadget by $aaaba$. Its records are $aa$ with counts $(4,2)$ and $aaa$ with counts $(2,1)$. The test fails.

Both completions have $n=5r-1$, $k=3r-1$ and $r/2+1$ records. Two different subsets cannot give the same memory state before the final record. Choose $j$ in their symmetric difference. Thus at least $\log_2\binom{r}{r/2}=\Omega(k)$ bits are necessary. Even if the letter frequencies are streamed **once before** the records the argument holds, since the replacement preserves them for each subset. Random access changes the model.

## One signed sum with frequency access

Again reject any unequal endpoints. For one record per distinct word accumulate

$$
S=\sum_{(x,x,p,q)}(p-q)(f(x)-2q).
$$

Accept exactly when $S=0$. This is `with_frequencies`. Even before a possible rejection, at most $n(n+1)/2$ terms each of magnitude at most $2n^2$ fit in a signed accumulator with $O(\log(n+2))$ bits. Word-operation bounds assume sufficiently wide exact arithmetic. The following structure explains why cancellation across different letters cannot cause false acceptance.

### Nesting when all endpoints agree

Fix $x$ with at least one record. For any prefix $T$ of length at least two of a minimal rare word, deleting its first letter increases frequency. Indeed some occurrence of the full suffix without its first letter fails to extend left by that letter. Its initial segment supplies the same failure for $T$. Thus **every** prefix step dropping frequency is itself a minimal rare word. It must end in $x$ when the original starts in $x$.

Two minimal rare words starting in $x$ therefore cannot diverge. At a first divergence each extension of their common prefix would lose occurrences and both next symbols would have to be $x$. They form a prefix chain and, by reversal and equal endpoints, also a suffix chain in the same length order.

Set $V_0=x$, followed by these words $V_1,\ldots,V_m$. Write $f_i=f(V_i)$ and $d_i=f_{i-1}-f_i$. Along prefixes between successive members no other drop is possible. Thus $V_i^-$ has count $f_{i-1}$, and so does the suffix with the first symbol removed. All occurrences of $V_{i-1}$ extend in the specified direction to each respective truncation.

The drops are nonincreasing. For $i\ge2$ an occurrence of $V_i^-$ failing extension by $x$ has suffix $V_{i-1}^-$ failing the same extension. Distinct ends stay distinct, giving $d_i\le d_{i-1}$.

### Final residual

Put $P=V_{m-1}$ and $V=V_m$. Regard each copy of $V$ as a step of positive size $|V|-|P|$ between its initial and terminal $P$ occurrences. If $2f_m>f_{m-1}$ the start and end sets intersect, so two steps compose. Let $W$ be the resulting word of two copies of $V$ joined over $P$. Every $V$ extends right to $W^-$ because its terminal $P$ extends to $V^-$. By reflection it extends left to the other truncation. Both truncations therefore have frequency $f_m$. But the final $V$ cannot start $W$, so $W$ would be a longer occurring minimal rare word starting in $x$. This contradiction proves $d_m\ge f_m$.

### Telescoping

With $q=f_m$ the contribution of the letter is

$$
\sum_{i=1}^{m}d_i(f_0-2f_i)
=\sum_{i=1}^{m}d_i^2+q^2-f_0q
=\sum_{i=1}^{m}d_i(d_i-q).
$$

Keep the residual square. The identity uses $2d_i f_i=f_{i-1}^2-f_i^2-d_i^2$. Every summand on the right is nonnegative. Equality forces all drops to equal the residual, and conversely. This is precisely the accepted case by the chain and failure argument above. Letters without records contribute zero.

For `aaa`, the two terms are $-1,1$. Duplicating only one term breaks the sum test. The first algorithm tolerates that change. See the [audit](../Audit2026/basis.md) for experiments and limits on priority.
