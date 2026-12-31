# Counting one CDAWG edge word inside another

30 December 2026 · [Circuit](containment.py) · [Checks](containment_check.py) · [Shortest certificates](compact.md) · [Minimal failures](basis.md)

Use the [compact suffix graph conventions](compact.md#what-an-edge-represents). Each edge $i=(v,b,z)$ leaving $v$ with initial $b$ represents the word $T_i=P_v b$, where $P_v$ is the shortest path string from the source to $v$. The source represents the empty string. These words are distinct by determinism. There are $e$ edges. Let

$$
A_{ij}=\#\{\text{occurrences of }T_j\text{ in }T_i\},
$$

including overlaps. Even a unary input gives quadratically many positive entries, since successive powers of its letter are edge words.

**Theorem.** A circuit of $O(e)$ additions computes $Aw$. With subtraction available, the inverse, transpose and inverse transpose each take $O(e)$ arithmetic operations as well. The graph with suffix links gives a deterministic $O(e)$ construction on dense integer alphabets. From only edge lengths and initials in addition to the topology, suffix links can be recovered in expected $O(e)$ time with constant expected dictionary cost, or deterministically in $O(e\log(e+1))$ time. Space is linear in graph size, counting arithmetic cells. The general inverse bound counts operations, without assuming all intermediate integers fit in single machine words.

**Application.** Given any subset of the edge words, list the members containing no other selected member. Multiply its indicator by $A$ and keep the selected words with count exactly one. For this application the numbers are bounded by the **padded** text length times the number of edges. This gives linear time after construction and uses word-sized arithmetic.

In particular it finds **all distinct minimal factors missed by some transversal**, each reported by its leftmost interval and number of occurrences. Take the full set of flags from the [previous algorithm](compact.md#which-candidates-to-flag). Every minimal bad word is a candidate and the local proof on words with good proper factors flags it. Conversely a flag with a bad proper factor contains a smaller minimal bad word, hence another flag. A flag that survives filtering therefore has only good proper factors and the local proof says it is bad. The result reports distinct words without expanding their occurrence lists.

```python
from Transversals.containment import OccurrenceIndex
from Transversals.rare_check import graph  # test builder

edges, _ = graph((0,1,2,0,1,3,1,2), lengths=True)
index = OccurrenceIndex(edges)
assert sorted((t.start, t.stop) for t in index.failures()) == [(0, 3), (2, 4)]
x = list(range(index.m))
assert index.apply(index.apply(x), inverse=True) == x
```

IDs follow the concatenation of outgoing rows. Source edges for sentinels are included in the matrix. Their coordinates refer to the two padding positions. No returned minimal failure involves padding.

## A partition of all occurrences

Write $S_v$ for the longest string reaching an internal node $v$, and $q(v)$ for its suffix link. The path strings reaching $v$ are the successive suffixes of $S_v$ down through $P_v$, one per length. They have identical end sets, and a string of intermediate length sandwiched between two of them has the same end set. Deleting the first character of $P_v$ yields $S_{q(v)}$. Indeed this suffix still branches, and a longer string reaching its node would be a left extension forced at all its occurrences, contradicting minimality of $P_v$. For length one the suffix is empty.

Give each candidate weight $w_i$. For a path, count an edge's weight only if the part of the path *before* that edge is its tail node's shortest representative. The resulting sum counts weighted pattern occurrences **starting at the first cell** and ending by the end of the path. This holds since the pattern reads exactly one character of its final edge and the rest of that edge is forced.

Use three quantities at each internal node, all zero at the source.

* $M_v$ is the sum of those path scores over all paths to $v$.
* $I_v$ is the score of the shortest path to $v$.
* $H_v$ counts all weighted occurrences anywhere in $S_v$.

For an incoming edge $i$ write $u_i$ for its tail. Let $j$ be the incoming edge on the shortest path. Then

$$
M_v=\sum_{i\text{ entering }v}(M_{u_i}+w_i),\qquad
I_v=I_{u_j}+w_j,\qquad
H_v=M_v+H_{q(v)}.
$$

For the first equality exactly one path through each incoming edge gains its weight. The shortest path uses a shortest prefix, proving the second. For the third, occurrences starting in the first $|S_v|-|P_v|+1$ cells are counted by the path scores, one score per start. The remaining occurrences lie wholly in $S_{q(v)}$.

Finally let $B_{v,b}$ be the total weight of patterns ending at the last position of $P_v b$. Its eligible prefixes before $b$ are the shortest representatives along the suffix-link chain, including the empty one. All these nodes have outgoing initial $b$. Thus for edge $i$ out of $v$,

$$
B_{v,b}=w_i+B_{q(v),b},\qquad
(Aw)_i=I_v+H_{q(v)}+B_{v,b}.
$$

At the source both $B_{v,b}$ and the output are just $w_i$. The last equation separates occurrences ending at the final position from those in the prefix. Within the prefix, first-position occurrences and those confined to the suffix after the first character are disjoint.

## Linear evaluation, inversion and transposition

Match each outgoing initial with its counterpart at the suffix parent. Group nodes by parent, filling a direct-address table once per parent and visiting each outgoing list a constant number of times. The recurrences use a linear number of gates and wires, including multiplicities.

In length order $A$ is triangular with unit diagonal. For inversion let $y=Aw$ and set $w_i=y_i-(I_v+H_{q(v)}+B_{q(v),b})$ at non-source edges. Each expression in parentheses counts only occurrences strictly shorter than $T_i$. In the forward circuit all coefficients are nonnegative and every path of dependencies from a weight contributes positively. Consequently feeding these expressions back cannot make a cycle, since following a dependency between weights strictly reduces length. A topological traversal constructs the evaluation schedule without sorting lengths. Reversing the linear circuit and accumulating each signed contribution at its inputs gives the transpose of either transformation.

## Recovering suffix links

Here is a way to avoid storing the input text or comparing labels. Put $D_v=|S_v|$ and $m_v=|P_v|$. For each incoming edge from $u$ of length $L$, its block in the [reverse grammar](marked.md#record-candidate-starts-in-a-grammar) runs from length $D_u+L$ down through $m_u+L$. These intervals partition the lengths at the target. Their upper ends identify the blocks uniquely.

1. For each internal node $v$, choose one occurrence of its block inside the expansion of the sink. Record a node $r$ whose **longest path** begins the next position after that block. More precisely, the suffix at the next position starts with $S_r$ followed by an edge. To find it, process targets before predecessors. For a block of $v$ inside a target reached by an edge of length $L$, look up the sibling beginning at $m_v+L-1$. If present take its predecessor as $r$. Otherwise inherit the target's record. This chooses a consistent occurrence by extending to a continuation of the target. No internal node block can be last in the sink expansion, since the shortest suffix is the one-letter end marker.
2. At the final position of the $v$ block the suffix starts with $P_v$. At the next position it starts with $P_v$ minus its first letter, followed by the same continuation. This shortened prefix has length $m_v-1$ and reaches the explicit node $q(v)$. The path to the common enclosing target still has positive length left after this prefix. Thus the prefix cannot stop strictly inside the next sibling edge or after it. It lies on the longest path to $r$.
3. The longest paths form a tree, because each longest path uses a longest prefix. Attach the query for depth $m_v-1$ to $r$. During a tree traversal keep the active ancestors indexed by their string lengths. Each exact-depth lookup returns the suffix link.

For an inherited record, take the first enclosing vertex where a next block exists. The last string of the original block reads $P_v C$ there for a nonempty continuation $C$. The next string reads $S_r$ followed by its final edge and equals $P_v$ without its first character followed by $C$, by consecutive lengths. This gives exactly the same strict-before-the-last-destination argument. A chain of last blocks cannot persist all the way to the sink from a nonempty internal prefix.\n\nBoth dictionaries can use hashing, or balanced search trees for deterministic comparison time. [The implementation](containment.py) accepts a vector of suffix targets to skip this step. Its Python dictionaries carry no unconditional worst-case guarantee. The [weighted implementation](weighted.py) recovers links deterministically by sorting incoming rows and binary searching the active depth stack.

## Further results\n\n[Inverse entries](inverse.md) have sharp linear growth and allow word-sized arithmetic for bounded integers. [Arbitrary intervals](weighted.md) extend the query family at additional preprocessing cost.\n\n## Scope

This is a restricted internal dictionary matching problem. Both query words and patterns belong to the edge family. The [test suite](containment_check.py) checks link recovery against independently minimized tries, compares with explicit matrices and tests the compressed minimal-failure list against literal coverage. Run `python3 -B Transversals/containment_check.py --extended`. The proof is by hand. See the [dated literature comparison](../research/log/2026-12-30.md#1714-utc05--exact-length-queries-and-occurrence-counts).
