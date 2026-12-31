# Shortest missed factors directly from a CDAWG

30 December 2026 · [Algorithm](compact.py) · [Checks](compact_check.py) · [Large examples](compact_demo.py) · [Lean lemmas](Compact.lean) · [Arbitrary marks](marked.md)

Given a word $w$ of length $n$, choose one position of each distinct letter. Such a set is a **transversal**. Call a nonempty factor bad if some transversal misses every occurrence of it. One earlier [test](rare.md) decides whether bad factors exist from minimal rare words. Here we recover actual positions, including a bad choice of marks.

**Theorem.** From the compact directed acyclic word graph (CDAWG) of the word padded on both sides by distinct fresh sentinels, with $e$ edges, in deterministic $O(e)$ time and space one can

* decide whether every transversal is an attractor,
* if any fail, give the leftmost occurrence and frequency of **each distinct shortest bad factor**, and
* for the leftmost such factor, return a transversal missing it and the exact number of allowed positions of each letter for all transversals missing it.

The product of these last counts is the number of transversals missing this particular word. We return the counts in factored form. Counts for different words need not be disjoint.

Each arc supplies its destination, first letter and length. No text, full edge labels, suffix links, Weiner links or prescribed edge order are needed. We assume word arithmetic on lengths and counts, dense integer letters, two fresh sentinels, and the compact minimal deterministic automaton of all nonempty suffixes, in topological order. In [Python](compact.py), the real letters are $0,\ldots,k-1$ and the two sentinels have codes $k,k+1$. Construction of the input graph is excluded.

```python
from Transversals.compact import shortest_cdawg
from Transversals.rare_check import graph  # slow test builder only

edges, _ = graph((0,0,0,1,0,0,0,0), lengths=True)
r = shortest_cdawg(edges)
assert (r.start, r.stop, r.choices) == (4, 8, (3, 1))
```

Intervals are zero-based, with exclusive stops and both boundary symbols removed. Here the factor `0000` occurs once. The zero mark must lie in the initial run of three.

## What an edge represents

Use the padded word of length $N=n+2$. Each node $v$ represents the strings read on paths from the source to $v$. All have the same continuation language, equivalently the same end positions. Indeed each end position determines a remaining suffix of a distinct length. The strings are nested suffixes of the longest one. Every intermediate length occurs too, since its set of ends lies between two equal sets. Branching states survive compaction. Write $P_v$ for the shortest string reaching $v$, taking the empty string at the source.

Compute the minimum and maximum path lengths from the source to each node, the initial of the shortest path, the longest path length to the sink and the number of paths to the sink. These are linear passes on the DAG. For an edge from $v$ to $z$ with initial $b$ and length $L$, its **candidate** $t=P_v b$ has frequency $f(t)$ equal to the path count at $z$. Its first start in the padded text is

$$
N-|t|-(L-1)-\operatorname{longestTail}(z).
$$

Every shortest bad factor occurs among the candidates of internal nodes. In fact deleting either endpoint raises its frequency, since equal frequency would let the full coverage of that shorter word transfer to the longer one. Thus its prefix $P$ of length one less branches, allowing also the right sentinel as an alternative. If a shorter string reached that same node, removing the first letter of $P$ would preserve its end set and hence also the frequency after appending $b$. This is impossible. This is the familiar [minimal rare word correspondence](https://arxiv.org/pdf/2402.18090#page=10). We keep extra candidates to avoid computing suffix links.

## Which candidates to flag

For each letter $a$ let $d_a$ be the minimum of $|t|-1$ over internal candidates starting and ending in $a$, if present. For a candidate $t=P_v b$ write $a$ for its first letter.

1. For $a\ne b$, flag it if $f(t)<f(b)$.
2. For $a=b$, take $M$ equal to the path count at the destination of the $a$-edge out of $z$ if $L=d_a$ and that edge exists. Otherwise take $M=0$. Flag it if
   $$
   f(P_v)+M>2f(t).
   $$

An edge starting with the right sentinel cannot pass the distinct-endpoint test since its count and the sentinel frequency are one. The left sentinel is unique at the start. Only real candidates need the row argument below.

Group the second set of lookups by $z$. Fill a table of outgoing counts once per node with a timestamp for missing letters. This takes $O(e)$ total time. The answer consists of **all minimum-length flags**. Longer flags need not be minimal failures.

### Local proof

It suffices to establish the rule on candidates all of whose proper nonempty factors are good. Every shortest bad word is such a candidate. If a flag has a bad proper factor, a shorter flag must therefore exist.

Recall the [row argument](basis.md#finding-a-linear-set-of-candidates). Rank letters by increasing frequency, breaking ties arbitrarily. For the least-ranked letter $x$ of $t$, read from each $x$ to just before the next letter of rank at most that of $x$, in either direction. A first difference past the common prefix in either direction gives a bad word. Hence all parts extending from an $x$ up to but excluding another $x$ agree at **every** $x$ whenever those parts are proper factors of $t$.

If $t$ contains just one $x$ and is good, those extensions agree even for $t$ itself, since a first difference there would make it bad. Thus $t$ occurs around every $x$. The letter $x$ must be the last letter, since otherwise the prefix still contains $x$ and its frequency cannot drop on appending $b$. So $a\ne b$ and $f(t)=f(b)$. If $t$ is bad with just one $x$, it is itself a first difference and has distinct endpoints. Equality $f(t)=f(b)$ would cover every $b$ at a final cell, contradicting badness.

If there are at least two copies of $x$, every consecutive pair in $t$ spells the same $xUx$, with $d=|U|+1$. Every $x$ in the input has $U$ on both sides. Indeed the proper factors $xU,Ux$ give the common parts, and the two rows internal to that pair have exactly length $d$. Any exterior flanks of $t$ have length below $d$, or there is a shorter first difference. A nonempty trailing flank would allow every prefix occurrence to extend. A nonempty leading flank would allow its first letter to be deleted from $P_v$ without changing the end set, since $P_v$ still includes the first $x$. Both are impossible. Thus $t=x(Ux)^h$ with $h\ge1$.

The minimum spacing of $x$ is $d$. Moreover $xUx$ itself is a candidate. The prefix $xU$ branches since some $x$ has another $x$ at distance $d$ and the last one does not. Its starting $x$ cannot be deleted while preserving ends, since $U$ also occurs just before the first $x$ (for empty $U$, use the source). This proves $d_x=d$.

Split the $x$ positions into chains of steps $d$, including singletons. Write $j$ for the size of a chain and $F_i=\sum_j\max(0,j-i)$, counting each chain once. Then

$$
f(P_v)=F_{h-1},\qquad f(t)=F_h,\qquad M=F_{h+1}.
$$

The first equality uses the trailing padding $U$ after every vertex. For the last, all copies of $t$ extend by $U$. After this padding an additional $x$ is possible exactly when a chain has at least $h+2$ vertices. There is always a copy ending at a chain's last vertex, so if the additional $x$ is possible the edge branches exactly at length $d$. This proves the lookup rule.

The second difference $F_{h-1}+F_{h+1}-2F_h$ counts the chains of size exactly $h$. No chain is shorter, since otherwise $x(Ux)^{h-1}$ would already be bad by the [chain criterion](basis.md#repeated-least-letter). The candidate is bad precisely when some chain has size $h$. [Lean](Compact.lean) checks this second-difference identity and the union counts below.

## Returning positions without reading the text

We use two operations. Each costs $O(e)$ and is invoked a constant number of times.

**Letters of an interval.** Use the [reversed CDAWG grammar](https://arxiv.org/pdf/1705.08640#page=7). At node $z$ arrange the initials of its source paths in decreasing path length. At the sink this spells the padded text. An incoming edge $(v,z)$ of length $L$ contributes a copy of the sequence for $v$ starting at offset
$D_z-D_v-L$, where $D$ denotes maximum length from the source. A source edge contributes just its own initial. These blocks partition the sequence by the consecutive-length property. Their sizes are the numbers of paths from the source.

There is no need to sort these blocks. To read a character, follow the containing block. To count letters and obtain one position per letter on an interval, descend only through partially intersected blocks. Each depth of either boundary path has at most one such node per boundary. Accumulate completely included copies by node, remembering one base position. Propagate these multiplicities and representatives once in reverse topological order. This visits every edge only constantly many times.

**A tail in a set difference.** At a locus represent the remaining suffixes by a node and the length of the forced continuation before reaching it. Given nested continuation languages with strict count difference, find the length of a tail in the larger only. Optionally exclude one initial at the first step, requiring a strict gap after exclusion.

If the larger side has a forced first character, the strict residual gap implies this character is allowed. Discard the exclusion in that case. The [original helper](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/Transversals/compact.py#L158) rejected this redundant exclusion, including on `0101` after `0` versus `010` with `0` excluded. Neither certificate call needs that case.

Skip the common forced part. The larger language must branch no later than the smaller, because it contains the smaller. At two explicit nodes, group the smaller outgoing counts by initial and descend into a larger branch with a strict count advantage, ignoring the excluded initial if needed. If the branch is absent on the smaller side, finish with any longest tail there on the larger side. Otherwise repeat on the resulting nested languages. Each walk visits a node at most once on its own side.

If the smaller side still has $q>0$ forced cells before node $u$, its next character is at padded position $N-q-\operatorname{longestTail}(u)$. Take an allowed branch with a different initial if possible. Only the initial exclusion can prevent that choice. In that case follow the shared initial and drop the exclusion. Thus at most two character accesses are needed. Terminal tails cause no ambiguity since the distinct right sentinel makes complete continuations prefix-free.

### Constructing a missing choice

* For distinct endpoints write $t=aUb$. The [endpoint lemma](basis.md#why-the-endpoints-suffice) gives every $a$ the following $U$, and every $b$ the preceding $U$, with neither endpoint inside $U$. An alternative outgoing edge at $v$ yields a copy of $aU$ failing to extend by $b$. Its cells are uncovered since copies of $aU$ are disjoint. Subtract the tails after $t$ from those after $b$ to find an uncovered $b$. Every $b$ covered by $t$ is a final cell. The copies of $t$ are disjoint, so multiplying its letter counts by $f(t)$ gives the covered counts.
* For equal endpoints take the tails after $P_v=(xU)^h$ and subtract the tails after $(xU)^{h+1}$. In both sets exclude the initial $x$. The remaining difference represents exactly ends of chains of size $h$. Indeed the first set after exclusion counts all chains of size at least $h$, the second those of size at least $h+1$, with the same tail at each common end. The first $xU$ of such a short chain is completely uncovered. For the counts, $C=F_h-F_{h+1}$ chains contribute windows. A contributing chain of size $j$ covers $j$ copies of $x$ and $j-1$ intervening copies of $U$. In total this is $F_h+hC$ copies of $x$ and $F_h+(h-1)C$ copies of $U$.

Use the interval operation on that one uncovered block. For letters absent from $t$, take any occurrence using the corresponding source edge. Subtract the covered counts from the frequencies. Each position choice is independent of every other one for this fixed word.

## Checks

Run `python3 -B Transversals/compact_check.py --extended` from the repository root. Tests compare against literal unions of occurrences and shuffle edge lists. [The large demo](compact_demo.py) constructs graphs with exponential padding directly. [The follow-up](marked.md) treats supplied sets of positions. The graph and string arguments here are hand proofs, with local arithmetic formalized.
