# Which runs can be lengthened?

30 December 2026 · [Code](runs.py) · [Linear recognizer](linear.md) · [Tests](normal_check.py)

Call a word good if every choice of one mark per distinct letter is a string attractor. Its **run skeleton** is the word obtained by replacing each maximal constant run by a single letter. Let $s$ be a skeleton, and let $f_x$ count the occurrences of $x$ in $s$.

**Theorem.** A word with skeleton $s$ is good exactly under these conditions.

1. The skeleton is good.
2. All runs of a letter $x$ have one common positive length $p_x$.
3. If $p_x>1$, every letter $y$ next to $x$ anywhere in the skeleton satisfies $f_y\le f_x$.
4. Two letters with lengths greater than one are never adjacent in $s$.

Thus deciding goodness on $r$ maximal runs takes $O(r)$ time and space under the same alphabet assumptions as the [linear test](linear.md), counting an operation on a run length as one step. The [Python implementation](runs.py) uses a dictionary for alphabet renaming. It never writes the expanded word.

### Proof

Use the [grammar characterization](recognition.md). All occurrences of a letter $x$ come from copies of its introducing rule. If $xx$ occurs, the rule must insert at least two copies with empty gaps. Indeed an occurrence of $xx$ cannot first appear at another rule, whose new adjacencies all involve its own fresh separator. Thus $x$ is produced by a leaf $x^{p_x}$ with $p_x\ge2$. The surrounding symbols in larger rules cannot extend such a run. Replacing these leaves by single letters generates the skeleton. Two such leaves cannot supply neighboring letters since one of the two rules would have to create the adjacency.

Consider an adjacency of a former repeated leaf $x$ to $y$ in the skeleton. The rule introducing $y$ created this adjacency, as the rule for $x$ has no children. On that same side of every $y$ is a copy of $x$. This gives $f_y\le f_x$.

Conversely, break frequency ties in the skeleton by putting the letters to be lengthened **last** among letters of equal frequency. The Cartesian-tree test works for any fixed tie order. Every position to be lengthened has only strictly lower-ranked neighbors when they exist. At its elimination step it is therefore a singleton block. Its rule is a leaf. Replacing the leaf by the desired power realizes the given word in the grammar. This proves sufficiency.

### Counting the possible lengths

In a good skeleton mark every letter satisfying the frequency condition in item 3 as eligible. Form a graph on eligible letters with arcs for consecutive letters. Each arc $x\to y$ joins equal frequencies and must use all copies of both letters. Otherwise one could choose an uncovered position of each to miss $xy$. Hence the graph is a disjoint union of directed paths, isolated vertices included. Each vertex has at most one incoming and one outgoing neighbor, and following a directed cycle would require positions beyond the end of the word.

Lengthen any independent subset of this graph, with arbitrary lengths at least two for the chosen letters. On a path of $j$ vertices with common frequency $f$, the generating function for extra length is

$$
P_0=1,\quad P_1=1+w,\quad P_j=P_{j-1}+wP_{j-2},
\qquad w=\frac{z^f}{1-z^f}.
$$

Multiply over paths. This follows by conditioning on the last vertex and gives the exact count since the skeleton fixes the order of the runs. For example `abcab` has a single eligible path $a\to b$, each appearing twice. Every positive even amount of extra length can be obtained in two ways and no odd amount is possible.

```python
from Transversals.runs import recognize_runs, inflation_counts

assert recognize_runs([("a", 10**80), ("b", 1), ("a", 10**80)])
assert inflation_counts("abcab", 8) == [1, 0, 2, 0, 2, 0, 2, 0, 2]
```

The [checker](normal_check.py) compares the run criterion with direct coverage on every tested word and verifies the series against 660 explicit inflations. See the [priority record](../research/log/2026-12-30.md).
