# A linear-time test with certificates for every choice of marks

30 December 2026 · [Implementation](linear.py) · [Tests](normal_check.py) · [Run-length input](runs.md) · [Counting](shapes.md)

Choose one position of each distinct letter of a word. We call such a set a transversal. It is an attractor if every nonempty substring has at least one occurrence meeting it.

**Theorem.** In $O(n)$ time and space one can decide whether **every** transversal of a word of length $n$ is an attractor. On success the algorithm returns a canonical grammar with one rule per letter. On failure it returns a specific transversal and a substring missed at every occurrence. The time bound is deterministic for integers in $[0,n)$ and expected with standard constant-cost hashing for more general symbols.

```python
from Transversals.linear import Grammar, certify

yes = certify("abacabadabacaba")
assert isinstance(yes, Grammar) and len(yes.rules) == 4
no = certify("ababcab")
assert (no.start, no.stop, no.marks) == (1, 3, (5, 6, 4))
```

Positions are zero-based, with an exclusive stop. In the example the chosen marks spell `a`, `b` and `c` and the only occurrence of `ba` lies at positions 1 and 2. Rule numbers and the order of the marks follow first appearance in the input.

## Keep the multiplicities of identical blocks

The [previous reduction](recognition.md) split the input at successive least frequent letters. It merged identical blocks and updated frequencies. Instead **keep all copies of every block**, with the original positions. Splitting at a letter leaves every other frequency unchanged. We can therefore fix the whole elimination order up front by increasing original frequency, breaking ties in any fixed way. For the canonical version use the first occurrence of each letter, earlier first.

At the step for $x$, the current blocks are maximal intervals avoiding all letters of smaller rank. A factor avoiding these letters occurs exactly within the current blocks. The relevant test is whether the union of all its copies covers an entire letter class. Indeed a transversal can miss it exactly when one can pick an uncovered position for each letter.

Consider only blocks containing $x$. If every transversal works they must all have the same form

$$
LxR \quad\text{or}\quad U(xU)^p,\qquad p\ge2.
$$

Here repeated copies must agree literally, including $p$. To see why duplicates cause no difficulty, start a row at each occurrence of $x$ and read up to but excluding the next $x$ or the block boundary. If the rows differ, take a shortest prefix of a row absent as a prefix of some other row. Its shorter prefix of length one less occurs in all rows. Every letter of that common prefix has an uncovered position on the failing row. A new letter can be covered only at the last positions of the successful copies, fewer positions than the frequency of $x$. This contradicts the coverage test since the rows are disjoint and $x$ still has minimum frequency. Reflect for leftward rows. Agreement in both directions gives the asserted forms, except possibly for unequal exponents. A longest block then fails the coverage test, since all its letters occur together in a shorter block it cannot cover.

Conversely, if these forms hold, each factor containing $x$ in the current blocks can use **any** mark of $x$. For $p$ repeated separators, place the factor on a consecutive group of the required number of separators containing the mark. The flanking copies of $U$ supply the necessary padding. Every factor is handled at the step of its least-ranked letter. This proves necessity and sufficiency with the ranks fixed.

## Replace string comparisons by child labels

Use a stable minimum Cartesian tree on the letter ranks, taking the leftmost minimum as root. The [Cartesian tree](https://arxiv.org/abs/1905.08974) is a standard tool. Here we give all occurrences of the same letter the same priority, then group equal-priority right chains.

Each maximal block containing $x$ at its step is a subtree rooted at its first $x$. Within the subtree every further $x$ is the next root on the right, since all other letters have larger rank. Group this chain into a single node. Its children in order are the subtrees of the gaps before, between and after its copies of $x$, including empty gaps. Represent a nonempty gap by the letter at its root and an empty one by a special symbol.

Test two conditions.

1. Within any node with at least two copies, all its gap labels must agree.
2. All nodes of a letter must agree on their copy count and gap labels.

The conditions are necessary because equal words have equal root labels. For sufficiency process letters in decreasing rank. All gaps with the same label already represent identical words, by induction. Thus these tests imply literal equality of all required gaps and subtrees. Each label yields one rule, with child labels referring to higher ranks. In [the implementation](linear.py) the record $(l,r,1)$ for $x$ means $LxR$ and $(l,l,p)$ means $L(xL)^p$. The empty label is $-1$.

The stack construction pops strictly greater ranks only. Each index enters and leaves the stack at most once. Scanning positions left to right and skipping chain members already visited inspects each tree edge constantly many times. A bucket per frequency gives the priorities in linear time.

## Negative certificates

Even a single failed comparison identifies a letter $x$ for which the literal block forms are impossible. Scan the input once to recover its blocks. Find the longest common prefix of the rightward rows, and try the reflected rows if necessary. A first difference gives the factor described above. Its copies are precisely the successful row prefixes, reversed back for the leftward case. If both families agree, take a longest block. Its only copies are the longest blocks containing $x$.

These rows or blocks are disjoint. Computing the common prefix, comparing with the chosen prefix on rows long enough and marking all covered intervals therefore cost $O(n)$ in total. Every occurrence of the chosen factor in the original input lies in one of these blocks. Taking one uncovered position per original letter produces the promised transversal, including positions of letters with smaller rank.

## A unique description up to renaming

The [Lean reconstruction theorem](Ranked.lean) proves uniqueness of the unfolded tree given a common rank strictly increasing into its children. The argument below establishes the rank hypothesis and recovers sharing.

Refer to the rule introducing one separator as an addition and to the repeated-separator rule as a multiplication. Regard the rules as a rooted ordered directed acyclic graph, with arcs from a rule to the earlier rules it uses. Count two references to the same child of an addition twice. Empty inputs have no vertex. Every vertex must be reachable.

**Normal form.** Forbid a left child of an addition that is itself an addition with just one incoming reference. The remaining grammars, with every exponent specified, are in bijection with accepted nonempty words up to renaming. Graphs are identified up to ordered rooted isomorphism.

In fact let a rule expand $c$ times and introduce $p$ copies of its letter each time. Its letter occurs $cp$ times. For an addition $p=1$, and its child expands at least $c$ times. For a multiplication the child expands at least $c(p+1)$ times. Thus the frequency is nondecreasing along an arc. Equality occurs precisely for two additions where the child has one incoming reference. In that case the first appearance of the child letter precedes that of the parent exactly for a left child.

Consequently the restriction says precisely that the chosen global rank increases strictly along every arc. The grammar produced by the parser has this property. Conversely, in any such grammar the introduced letter is the least-ranked letter of the rule word. Grouping its copies recovers exactly the constituent gaps and hence, recursively, the whole graph. Sharing is forced since each letter has just one introducing rule. This proves uniqueness and yields [an exact counting procedure](shapes.md).

The [checker](normal_check.py) verifies both certificate types against literal substring coverage on 127,171 words up to renaming and checks recovery of grammar shapes and parameters. These are hand proofs with executable tests. See [the search and test log](../research/log/2026-12-30.md).
