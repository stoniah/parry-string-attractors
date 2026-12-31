# A shortest transversal failure after every append

31 December 2026 · Research draft · [Online code](online.py) · [Tests](online_check.py) · [Local Lean proof](Online.lean) · [Static basis](basis.md)

A transversal chooses one position carrying each distinct symbol. A nonempty factor is **bad** if some transversal misses every occurrence. The basis $B$ consists of the bad factors minimal under substring containment. All frequencies and tests refer to the current **whole prefix**.

**Results.** With $n$ appends and $k$ distinct letters, at most $2(n-k)$ distinct words ever belong to $B$ across all prefixes. Yet one can have $\Theta(n^2)$ total changes in the set of members. We can still maintain whether **every** transversal works, together with the leftmost interval and frequency of a shortest bad word when one exists. On an ordered alphabet this takes $O(\log(n+2))$ deterministic amortized time per append, linear space and constant query time. A transversal missing the reported word costs $O(k\log(n+2))$ further time on request. Positions, lengths and counts occupy machine words.

The [implementation](online.py) uses a simpler exact longest-common-suffix index with $O(n\log(n+2))$ space and the same expected amortized time under constant expected dictionary costs. The last section gives a separate, unimplemented bound for reporting occurrences of *all* basis words inside a query interval.

```python
from Transversals.online import PrefixFailures

index = PrefixFailures()
assert [index.append(x) for x in "aaaba"] == [None]*4 + [(0, 2, 2)]
assert index.marks() == (4, 3)
```

Intervals in the code are zero-based and half open. Marks follow first appearance of the letters.

## One left context per letter

For a repeated letter $y$ let $U$ be the longest word immediately preceding **every** occurrence of $y$. This is bounded by the prefix before the first $y$, so $U$ contains no $y$. Put $d=|U|+1$. The blocks $Uy$ are disjoint. Partition their endpoints by the predecessor of the block, using a distinct missing value at the boundary. The partition has at least two classes counting the missing value, by maximality and uniqueness of the boundary.

Make the following list, which can include nonminimal bad factors.

1. For a nonempty class with predecessor $x\ne y$ in the alphabet, include $xUy$ if its class size is less than $f(x)$.
2. Split the positions of $y$ into maximal chains of consecutive steps $d$, counting isolated vertices. If their sizes are unequal, let $c$ be the smallest size and include $y(Uy)^c$.

**Every listed factor is bad.** In rule 1 a failed block $Uy$ outside the chosen class is entirely uncovered. Another block is disjoint and its extra preceding cell could only meet the failed block at the latter's final $y$, impossible for $x\ne y$. This leaves a position for each letter of $Uy$. If $x$ is absent there, some $x$ fails to start the factor by the size test. Letters outside the factor are unrestricted. [Online.lean](Online.lean) proves the failed-block argument and existence of an uncovered position for every present letter given a nonstarting $x$ and the concrete failed suffix. In rule 2 the copies are exactly the windows on $c+1$ vertices. Such a window contains only positions in the $Uy$ blocks of its own vertices. A shortest chain therefore provides an uncovered block.

**Every basis member is listed.** By the [endpoint analysis](basis.md#why-the-endpoints-suffice), for a minimal failure $xVy$ with distinct endpoints, both are absent from $V$, every $x$ starts $xV$ and every $y$ ends $Vy$. Some $y$ does not end $xVy$ and some $x$ does not start it, since full coverage of either letter would suffice for success. Thus the common left context is exactly $V$, and rule 1 applies. With equal endpoints, the [chain analysis](basis.md#repeated-least-letter) gives step $|V|+1$ with $V$ immediately before every $y$ and a pair $yVy$. No longer common context can exist since it would contain $y$. The minimal bad core has exactly the size in rule 2.

Thus the shortest listed word is a shortest failure. The inclusion of extra words avoids maintaining containment relations during updates. Even before filtering by minimality at most one listed occurrence can end at a given position. For rule 1 the predecessor fixes the word. Rule 2 requires that same predecessor to be $y$, and its length is fixed.

## Why the list changes little

When appending $y$ only this letter's left context can change. For its first occurrence initialize the context to the entire preceding prefix and issue no candidate. On later occurrences intersect it with the suffix immediately before the new $y$.

* On a strict shrink all old blocks have **the same** predecessor in the old common context, different from $y$. All old vertices are isolated at the new smaller step. Reset the old classes to one group whose ends are the old prefix of the global $y$ position list. Add the new position. If the new predecessor is $y$, the only possible further candidate is diagonal. Otherwise all chains are singletons and there is at most one more off-diagonal class.
* Without a shrink the new position appends to one predecessor class or extends the last chain. At most one new off-diagonal class arises. The diagonal candidate can change, including when a new isolated vertex resets the minimum.

Count every off-diagonal class as soon as it exists, even before its size test passes. Thus at most two new words enter this larger collection per occurrence beyond the first. This proves the claimed $2(n-k)$ bound, including any later activation of an existing class.

Store each off-diagonal group as an initial slice of the $y$ position array plus a list of additional ends. Groups born after the last shrink have empty initial slice. When a group grows, retest it. If its size equals $f(x)$, put it on a waiting list for $x$. Until another $x$ appears this group cannot grow, since each end uses a different $x$. On the next $x$ activate the still valid waiting groups and discard the list. A shrink invalidates a whole generation at once. There are $O(n)$ registrations and visits in total, though a single append may wake many groups.

For chains keep the start of the open chain, the shortest closed chain with its start, the first chain's length once closed, and the first chain that ever exceeds that length. After a shrink initialize the old singleton runs in constant time. The current minimum $c$ is the smaller of the open and closed minima. If there are $s$ chains the frequency is $\sum_j(j-c)=f(y)-sc$ where $j$ ranges over their sizes with multiplicity. For the earliest longer chain take the first chain if its length exceeds $c$, else the first chain exceeding its length. With no longer chain there is no diagonal candidate.

Use a min-heap by length and first start. Off-diagonal entries are valid while their generation and group size are unchanged. Diagonal entries expire on the next occurrence of their letter. After every append remove stale minima. Each insertion and lazy removal costs logarithmic time and occurs only linearly often. The surviving minimum answers both the decision and the shortest query.

## Ordered prefixes and certificates

For the deterministic space bound, store reversed prefixes, including the empty one, in a balanced search tree. A new string is one symbol followed by the preceding reversed prefix. Compare by this symbol and then by the existing order of the tails. Maintain that order with [Bender et al., ESA 2002, Theorem 2, p. 6](https://erikdemaine.org/papers/DietzSleator_ESA2002/paper.pdf#page=6), using constant time for order comparisons and constant amortized insertion. Store the LCP with the predecessor at each node and subtree minima. The LCP of two different stored strings is the minimum over the keys strictly after the smaller and through the larger, found in logarithmic time. Before inserting the new key compute its two neighbor LCPs, zero if initial letters differ or a key is empty, otherwise one plus the old tail LCP. The tails being compared have different lengths. Only two adjacent values change. Intersect the context of $y$ with the new left text using one such LCP between the prefixes just before its first and newest positions. All other dictionaries can use balanced trees. This takes $O(n)$ space and $O(n\log(n+2))$ total time.

The executable instead gives an exact identifier to each length-$2^j$ block ending at each new position by interning the ordered pair of half identifiers at that level. To compare suffixes, test blocks from largest to smallest moving backwards after each match. Each insertion and query uses $O(\log(n+2))$ operations. Dictionary collisions affect performance only.

For a shortest answer of rule 1 find a failed endpoint $q$. If the first $y$ belongs to the group, that group came from a strict shrink and $q$ is the very first position after its frozen initial slice, since that insertion broke the old common context. Otherwise use the first $y$. For rule 2 take a vertex of a shortest chain. For each letter take the last occurrence at or before $q$, or the first anywhere if none. For the letters of $Uy$ this picks within the protected block. Only rule 1 needs a correction for $x$, which minimality guarantees is absent from $Uy$. The ordered starts of the selected group are a strict subsequence of the $x$ positions. Equality at the same rank holds for an initial interval of ranks, so binary search finds the first missing $x$, possibly just after all starts. Both sequences support indexed access. These searches give the claimed certificate cost.

## Quadratic changes in basis membership

Take $p\ge3$ letters and a walk $v_0,\ldots,v_{p^2}$ traversing every ordered pair exactly once, including loops. An Euler circuit exists by equal indegree and outdegree and connectivity. With two fresh letters $a,b$ start with

$$
b\,ab\,v_0\,ab\,v_1\,ab\cdots v_{p^2}\,ab
$$

and append $a,b$ alternately. Each $xaby$ on walk letters occurs once and is always bad. Each walk letter occurs at least $p$ times, and the two guard letters have many other occurrences. Whenever the word ends in $b$, every $a$ starts $ab$, every $x$ starts $xab$ and every $y$ ends $aby$. All proper factors of $xaby$ are then good, including $xa$ and $by$. When the word ends in $a$, the terminal $a$ and the initial $b$ witness failure of $ab$. Thus all $p^2$ words leave or enter the basis on **each** append. Taking $p^2$ further pairs of appends proves the quadratic bound for explicit changes. The matching upper bound follows from the static linear count. The underlying words stay bad throughout.

## Reporting the basis inside a range

Here is a separate hand construction. In linear space we can enumerate **occurrences** of basis words inside a query interval with $O(\sqrt n\log(n+2))$ amortized append time and the same worst-case delay including the first answer and termination. Minimality is still tested in the whole prefix. No deduplication by word is claimed.

Fix a threshold $H$ comparable to $\sqrt n$, rebuilding at doubling times. Keep all active off-diagonal groups of size at most $H$ explicitly in a segment tree indexed by inclusive end, storing the start and subtree maxima. During a group update delete its old small contribution and insert its new small contribution. Discarding all groups in an expired generation costs at most $O(H\log(n+2))$ per discarded group charged to its creation. Keep an iterable list of current larger active groups. Their endpoint sets are disjoint, hence there are at most $n/H$. In each large group of word length $L$, binary search the sorted ends for the first at least $l+L-1$.

Handle diagonal candidates explicitly in the same tree when $f(y)\le H$, rescanning on an append of $y$. Remove the old contribution when crossing the threshold. For each heavier letter maintain a separate balanced tree over its position ranks, storing at each the number of consecutive vertices in the chain ending there, with subtree maxima. Build it by scanning on promotion, reset all old lengths lazily to one on a shrink and insert the last length as one or its predecessor plus one. For a diagonal of length $cd+1$ find the first position at least $l+cd$ with stored value at least $c+1$, by binary search and a range-maximum descent. Again at most $n/H$ trees need querying. Total tree size is linear. A rebuild scans all current groups and positions and costs $O(n\log(n+2))$.

On $[l,r]$ take the earliest feasible end from these searches and the first end with start at least $l$ in the explicit tree. Discard answers beyond $r$. The chosen occurrence must be minimal since any contained smaller failure would contain a listed occurrence with earlier end or violate uniqueness at this end. Minimal occurrences have strictly increasing starts in end order by noncontainment. Continue with $l$ one past the reported **start**, retaining overlaps. This gives the delay bound. [Tests](online_check.py) cover the shortest index and the toggle family. The range structure and ordered-prefix version await implementation. See [comparisons](../Audit2026/bas-priority.md) for the distinction from choosing online marks.
