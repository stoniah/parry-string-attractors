# Eleven graphs for all smallest attractors of Sturmian factors

30 December 2026 · [Enumeration](partners.py) · [Finite proof and checks](partner_check.py) · [Lean lemmas](Partners.lean) · [Gap reduction](README.md) · [Counts on complete words](complete.md)

Let $w$ be a finite Sturmian factor containing both letters. Each smallest string attractor marks a zero and a one by [Dvořáková, Theorem 10](https://arxiv.org/pdf/2211.01660#page=6). Put an edge between two positions exactly when they form such an attractor.

**Theorem.** On each side there are at most four distinct nonempty sets of partners. Delete isolated vertices, then merge positions on the same side having the same neighbors. Up to renumbering within each side the resulting bipartite graph is one of exactly eleven possibilities.

In the table the zero positions index rows and the one positions index columns. Read each space-separated string down one column. The canonical form is the lexicographically least list of sorted columns over all row orders. Every example is a finite balanced word, hence a Sturmian factor.

| Reduced matrix by columns | Witness |
|---|---|
| `1` | `01` |
| `01 11` | `0101` |
| `01 10` | `0110` |
| `011 101` | `0100010` |
| `001 011 101` | `0110110` |
| `001 011 111` | `01001001` |
| `001 010 111` | `0100010001` |
| `0011 0101 1111` | `01000100010` |
| `01 10 11` | `0100101010010` |
| `0001 0011 0111 1111` | `001010010100101` |
| `001 011 101 111` | `01001010100101010010` |

Consequently the family of pairs is a disjoint union of at most four Cartesian products. Take each row class times its partner set. **Four is sharp even for covers allowing overlap.** In the four-step staircase matrix select the four entries where the columns first turn to one. No all-one rectangle can contain two of them, since one of the opposite corners is zero.

In contrast, `000101000101000` has an attracting pair and has **five** different nonempty partner sets on the zero side. Its reduced columns are `00011 00101 01011 10101`. The word is unbalanced, containing `000` and `101`.

## 1. Keeping the two marks independent

Allow optional deletion of the first letter, the last letter, both or neither, as specified by two fixed flags. At each position attach copies labeled by a nonempty set of two-bit tags, the same tag set at all positions of a given letter. The sets can differ between letters. A tag allows that particular mark to hit immediately outside an occurrence on the indicated side when that end was deleted. Ignore bits on disabled sides. A pair must hit every substring in every allowed trim. Initially both deletions are disabled.

Orient the word to avoid `11`. For a reduction with gaps $d,d+1$, assume at least one internal gap of length $d+1$, with the two exterior runs of lengths $a,b\le d+1$. The [gap rule](README.md#3-proof-of-the-reduction-rule) replaces each child one by a parent zero, and each long run by a parent one. All other child zeros are isolated by the untrimmed test $0^{d+1}$. The proof there also applies when **all** internal gaps have length $d+1$. It uses a surviving internal long run and the two allowed gap lengths. An actual short gap is unnecessary.

Here is why the rule preserves the reduced graph, even though its two boundary tests originally use the same zero offset. Deletion in the parent is enabled at the left if it was already enabled or $a<d$. The new permission for a parent zero comes solely from the child **one** tag, and the permission for a parent one solely from the child **zero** tag and its offset $t$ in its run. Explicitly at the left, with $D=d+2-t$, the two conditions when parent deletion is enabled are

* for a parent zero, child deletion is enabled, $a\ge d$ and the child one permits a left hit,
* for a parent one, $a\le d$ and $D\le a+e$, where $e$ is the child zero's left bit when deletion is enabled in the child, and one otherwise.

Reflect at the right using $D=t$. The two bits attached to a single mark may therefore be correlated. Keep them together. For each parent letter take the set of all tags produced by its own lifts, allowing all offsets for a long run. Every position of that letter gets the same set. All choices for one mark combine independently with all choices for the other. The gap rule says that a pair is accepted exactly when its image is. The only effect on the graph after removal of isolated vertices is to copy vertices with identical neighborhoods and exchange sides. The displayed list is closed under transposition.

## 2. Reducing the possible leaves

When both internal gap lengths occur, the [Sturmian desubstitution](README.md#1-decompose-at-the-ones) applies and decreases length. When all internal gaps agree and there are at least two ones, let their common length be $g$. Balance implies $a,b\le g+1$ by comparing a block of zeros with $1 0^g 1$. If $a,b\le g$ and $g\ge2$, take $d=g-1$. All internal gaps are long and the new word alternates. For $g=1$ and $a,b\le1$ the original already alternates.

Three cases remain.

### Just one one

If the outside runs have unequal lengths, the zero must be in the longer run. A zero there that survives every trim works with every one tag. Indeed the longer run stays at least tied for longest, and every query with a one contains that unique position. A zero at the outermost end can be lost when that side is deleted. Its own permission can restore the hit. Without it, the set of qualifying one tags is fixed, since the mark has the same position in every such case. This gives at most two nested rows.

For equal outside lengths, both positive, a zero on the left works exactly when left deletion is disabled or the one permits a left hit. Deleting only the left end leaves the full right run, which forces this condition. The same hit works if both ends are deleted and zeros remain. Reflect for a zero on the right. Two nonempty row types can be nested, disjoint or overlapping. All resulting matrices appear in the table.

### At least two ones and an exterior run of length $g+1$

If both exterior runs are long, a zero on the left forces the last one to be marked by the test $1 0^{g+1}$. When left deletion is enabled, the pure right run then requires left permission on that one. These conditions suffice. All patterns ending in more than $g$ zeros use the last one, and any pattern starting with more than $g$ zeros includes the entire first run. For smaller paddings one may use the last possible block of centers, which includes the last one. Pure zeros use the left run while intact and the right run with its licensed neighbor otherwise. The reflection gives the other row, with disjoint partners.

Otherwise assume the left run alone is long. All useful zero positions lie there. For pure zeros only one bit of information matters, namely whether this mark survives left deletion or can hit the shortened run by its own left permission. If the run is shortened its remaining length $g$ is still maximal. With no left deletion the original mark always works on pure zeros.

For patterns containing ones, leading padding at most $g$ can be reduced to zero, since every feasible starting center has at least $g$ preceding zeros in every trim. Any hit on the shorter test extends. Leading padding $g+1$ necessarily includes the whole left run. With zero leading padding the only contribution of the marked zero is as a permitted neighbor just before the first one after a left deletion. This requires the **last** zero of the first run with left permission. That zero also survives. Thus the two useful conditions on the zero are nested and all rows form a chain of length at most three. After equal columns are merged a chain of $k$ distinct nonempty rows gives the $k$-step staircase, included above.

### Alternating words

For each trim it suffices to check singletons and adjacent pairs that occur. A longer pattern shortens to length one or two by deleting an even number of letters at the right. Every copy of the shorter pattern extends at the two ends by an even number of letters to the longer one whenever any copy of the latter fits. Indeed, given starts $x$ of the short copy and $y$ of a long copy, and length difference $2k$, take $x$ if $x\le y$, otherwise $\max(y,x-2k)$. This preserves hits including permitted neighbors.

For length $n\ge6$ every trim has all four tests. The first two and last two positions retain the same individual test results at any length of the same parity at least six. A position farther in hits both adjacent-pair tests and its own singleton. It hits the other singleton exactly when either side permits a neighbor in that trim. Both letters occur among those interior positions. Thus lengths six and seven represent all larger lengths with their respective parities. The [Lean lemmas](Partners.lean) check this arithmetic.

The remaining finite proof uses [literal substring enumeration](partner_check.py), independent of the gap recursion. At each length two through seven and each starting letter, choose which ends allow deletion. With $j$ enabled ends each letter has $2^{2^j}-1$ choices of nonempty tag set. This gives $12(1+9+9+225)=2928$ cases. The checker forms all edges, merges equal neighborhoods and canonically sorts the columns over all row orders. The nonempty outputs are exactly the eleven listed. It also checks the balanced witnesses directly, including transposition of the list. This finishes the proof.

## 3. Enumeration

```python
from Sturmian.partners import rectangles, enumerate_pairs

w = "001010010100101"
assert len(rectangles(w)) == 4
assert len(list(enumerate_pairs(w))) == 23
```

[The implementation](partners.py) returns one-based positions, zero first. It uses the original equal-gap stopping rule. At the leaf record which of a constant number of tests each tagged position hits. The support progressions give constant-time membership per test. Propagate these signatures back independently through each mark projection, dropping positions excluded by a longest-run test. Two positions are partners exactly when their signatures together cover all tests. Group equal signatures and then merge equal partner sets. There are constantly many signatures and the reduction lengths sum to $O(n)$, giving linear preparation and space followed by constant delay per pair. For compressed input the [earlier index](README.md) avoids expanding the text.

```sh
python3 -B Sturmian/partner_check.py --proof-only
python3 -B Sturmian/partner_check.py --extended
lean -t0 -DwarningAsError=true Sturmian/Partners.lean
```

The extended test compares all emitted pairs on 5,414 nonunary balanced words through length 20 against direct enumeration. The structural reduction is a hand proof with a finite Python step and local Lean lemmas. See the [priority record](../research/log/2026-12-30.md) for the comparison with earlier work and remaining uncertainty.
