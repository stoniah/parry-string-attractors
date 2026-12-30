# When are there only two optimal pairs?

31 December 2026 · [Tag projection](partners.md#1-keeping-the-two-marks-independent) · [Direct check](minimum.py) · [Maximum](extrema.md)

**Theorem (draft).** A nonunary balanced binary word of length $n\ge7$ has at least **three** smallest string attractors with just one exception up to exchange of letters,

$$
1\,0^{n-2}\,1.
$$

This exception has exactly two. At lengths $3,4,5,6$ the minimum is still two. At length two it is one. Balance means that equal-length factors differ by at most one in their number of ones. It is equivalent to being a finite Sturmian factor. We count unordered pairs of positions meeting some occurrence of every nonempty substring. Singletons force one mark of each letter.

The exception is balanced since only the entire word has two ones. Marking the first one forces the last zero by the test `01`. This works since every pure zero block has a copy ending there, and every factor containing a one has a prefix or suffix copy. Reflect for the other choice.

## Keep the multiplicities

Orient the word to avoid `11` and apply [the reduction for the partner graphs](partners.md#2-reducing-the-possible-leaves), **including** the all-long step for a common gap $g\ge2$ when both outside runs have lengths at most $g$. Here the parent alternates. In a mixed step the parent is again a Sturmian factor by the [gap lemma](README.md#1-decompose-at-the-ones). Each step makes a parent with an **internal one**, because there was an internal long gap. Stop on a unique one, an exterior run of length $g+1$ with equal internal gaps $g$, or an alternating word.

Each possible mark now has copies. Retain even copies with equal permission bits. For each enabled end the tests include deleting that end, with a licensed mark allowed to hit immediately outside an occurrence on that side. The two deletions can also be simultaneous. Start without enabled ends and with $Z=O=1$ copies per zero and per one respectively. For a long gap of length $D=d+1$ the projection gives

$$
Z'=O,\qquad O'=DZ.
$$

Each parent zero comes from a child one and each parent one from the $D$ positions in its long run. Every combination of the two marks' copies gives a distinct original pair by reversing these choices. By the gap lemma, accepted combinations count exactly the original attracting pairs. After one step $O\ge2$, and after at least two steps $Z\ge2$ and $ZO\ge4$.

**Permission invariant.** At an enabled end some copy of the letter opposite the current endpoint permits a hit on that side. For the left end let $a$ be the child exterior length. If the parent begins with one, $a=D$, so deletion was already enabled and the child begins with zero. Its licensed one yields a licensed parent zero. Otherwise $a\le d$ and the new endpoint is zero. Choose the offset at distance one in the left test of [the projection](partners.md#1-keeping-the-two-marks-independent). The threshold is $a+1$ if previously disabled, and $a+e$ otherwise, with $e$ the child zero's permission. Only $a=0$ can require $e=1$, and the child then begins with one. Reflect on the right. No step needs one copy licensed at both ends.

## Leaves after at least one step

* **One one, equal flanks of length $x$.** Both flanks are positive. A zero on the left works with any one licensed on the left, or with any one if that deletion is disabled. After a left deletion the one can hit the run on the right from just before it. This and its reflection give at least $2xZ$ pairs. Equality at two needs $x=Z=1$, hence a single step and parent `010`. The exact count is $(a+1)+(b+1)$ for child exterior lengths $a,b\le d$. Indeed when enabled, the left test requires permission on the one by deleting only the left end, giving $a+1$ offsets. When disabled $a=d$ and all $D=a+1$ work. Reflect for the other end. Thus two requires $a=b=0$, exactly the exception.
* **Unequal flanks at a unique one.** Let the longer length be $x$. Its $x-1$ nonextreme zeros survive and remain in a longest run under every trim. This gives $(x-1)ZO$ pairs. A count below three requires one step, $D=2$ and lengths two and one. If the longer side is disabled, use both zeros. If only that side is enabled, add its extreme zero with a one licensed there. When that end is deleted the opposite singleton run remains and can be hit from the one. If both ends are enabled then both child exterior lengths are less than $d=1$, hence zero. Three child ones with gaps two and one give only six letters.
* **Two long exterior runs.** Each has $g+1\ge2$ zeros. Every left zero works with the last one licensed on the left when needed, by the [exterior tests](partners.md#2-reducing-the-possible-leaves). Reflect for the right. This gives at least four.
* **Only the left exterior run is long**, or the reflected case. Choose any of its $g$ nonextreme zeros and the first one. Each survives. The run stays longest. Any feasible block of centers with given zero paddings can be placed starting at the first one, since the left padding is maximal there and the right exterior has length at most $g$. This gives $gZO$. For $g=1$ also use the extreme left zero with the first one licensed on the left if necessary. After left deletion the remaining longest zero runs have length one and the zero following the first one survives even if the last one is deleted. This gives at least one extra pair.
* **Alternation.** The length is at least four when there are two or more ones and an internal one. Two consecutive interior positions hit both singletons and both adjacencies in every trim in which those tests occur. For the opposite adjacency use the preceding or following letter. If neither remains the trimmed word is just that pair. The [alternating extension argument](partners.md#alternating-words) suffices for longer factors. At length at least five there are two such pairs. At length four orient by reflection as `0101`. Add positions 1 and 2, using left permission on the one if needed. When the initial zero is deleted, every occurring singleton and adjacency meets that one or starts immediately after it.

## Inputs requiring no step

For $n\ge7$ a unique one has a longer or tied flank of length at least three, and every zero there works. With both exterior runs long the preceding argument gives four. With only one long exterior run all its zeros work with the nearest one. If $g=1$, the length forces at least three ones. Orient the long exterior to the left. The second one works as well with each of these zeros. A pattern with two leading zeros contains the whole long run. For smaller leading padding its possible starting centers form an initial segment, losing at most the last possible start for a required trailing zero. Its block of centers can therefore include the second one. For alternation take any of the at least three consecutive interior pairs.

The bound of three is attained for every $n\ge7$ by $01\,0^{n-3}1$. Any factor containing both ones has length at least $n-1$, too long to be pure zeros, so this word is balanced. Its parent is `010` with $a=1,b=0$.

For the small cases the following are all minimizers up to complementation, retaining reversal. [Direct enumeration](minimum.py) checks this finite step.

| Length | Words beginning with zero |
|---|---|
| 2 | `01` |
| 3 | `001`, `010`, `011` |
| 4 | `0010`, `0100`, `0110` |
| 5 | `00101`, `01011`, `01110` |
| 6 | `010110`, `011010`, `011110` |

This proof uses the hand-proved gap rule. The reduced graph table and its finite enumeration are unnecessary here.
