# Audit of the seven-minimum bound · 31 December 2026

**Defend six edges as a restricted upper bound.** The [proof](../BBWT/notes/seven.md) follows the [earlier conjectural search](https://github.com/stoniah/parry-string-attractors/blob/a333aff313837a8501f75a23435382a38bbb411e/Audit2026/seven_runs.py). The [original audit baseline](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452) predates the exposure results. A candidate route in the intervening log fails.

## Review sequence

1. **Statement first.** The blind reviewer reduced the four-block question to a short list of run lengths. An attempt to guarantee a final minimum by freeing a whole $bT$ factor overlooked periodic extensions inside the first block. The reviewer withdrew a second shortcut after checking which side of a cut is the suffix. For $C=b$, $D$ starts at the second letter and ends in $b$.
2. **Proof reader.** The proposed proof initially left the triple case open when two blocks end in the maximum. The reader found a different proof by separating the three minimum contributions in the high rows of the interior transform. A fresh reader checked both separators independently, including equality at the low block.
3. **Five blocks.** Independently classified small block orders and examined the positions of the whole and proper winners. The fresh reader identified the last-block tie in the split and a route for the last double. A separate reviewer attacked the resulting recursion, including its stopping condition and a first block with several factors. A final reader checked the combined manuscript and recommended clarifying the position of the surviving double.
4. **Sources.** The separate search below found a related cut graph and a materially different claim about optimizing rotations. The latter is a separate priority issue.

## Dependencies and decisions

| Claim and proof section | Mathematics and strongest objection | Time and space | Evidence | Lean | Originality and value |
|---|---|---|---|---|---|
| Reductions and notation | Pass using [earlier tests](tail.md) and [winner order](blocks.md). Inside the final nonsingleton factor, a later finite winner must win before reaching the terminal singleton. | At most four edges on discarded cases | Earlier oracles plus the new branch checks | Earlier strict order, marker and tail lemmas only | Reuse of prior restricted proofs |
| Four blocks, two doubles | Pass. If $V<A<H<T$ the last split may wrap. The high follower agrees with the first symbol or the cut word ends in $bb$. | At most three new edges | Direct and wrap branches reached | [Wrap lemma](../BBWT/notes/Exposure.lean) only | Resolves the previously frequent two-double obstruction |
| Four blocks, one triple | Pass. The proof needs isolation in $B(L)$ even when its last letter is high. A periodic row in $A$ can beat $T$. | One reverse edge then at most two | Explicit failing shortcut and successful separation | [First separator](../BBWT/notes/RowOrder.lean) | Useful new step beyond enumerating cuts |
| Five blocks, split cases | Pass. Equal final $Y$ can change the immediate successor. Use the cut after $bA$. | One new edge | Tie mutation and planted winners | Informal | A case distinction needed for the reduction |
| Why the reduction stops | Pass. Only the two low rows can be adjacent. Their double occurs before block three. A further reduction places a nonmaximum at the start of block two. | At most two reverse edges plus four earlier edges | Directed checks reach the new double for all three positions | First separator only | The main structural result. No uniform bound over all multiplicities |
| Implementation | Direct periodic comparison and LF suffice. The membership of a branch can be checked with scans and explicit rows. | $O(m^3)$ character work and $O(m^2)$ space. No efficient dynamic index assumed | Validation scripts rebuild transforms | No cost formalization | No algorithmic optimality claimed |

## Reproduction

In a clean checkout, CPython 3.11.12 and Lean 4.19.0.

```sh
lake build BBWT
for n in Slot Exposure Tail RowOrder
do
  lake env lean -t0 -DwarningAsError=true "BBWT/notes/$n.lean"
done
python3 -B Audit2026/seven_check.py
```

[The new script](seven_check.py) imports no project helpers. It uses Duval factorization, compares rotations by concatenating in both orders, and inverts by following the stable first-to-last permutation. It checks the new implications and edges and stops at named older cases. See [the earlier route tests](minimum-runs.md) for those cases. It does not compute graph distances. Increasing alphabet renamings repeat all branches except the three immediate exits `earlier`, `top` and `known`.

* Exhausted 38,880 words with four or five blocks, every placement of seven minima with isolated ends and all six nonempty blocks of length at most two over `cd`. Only two used the middle split in the new two-double analysis.
* Seed 25117535 produced 45,000 biased trials. The middle split appeared 178 times, the last split 45 times including one fallback, and the triple reduction 15 times.
* Seed 317909 produced 12,000 directed trials including cyclic extensions that can beat $T$. The new double appeared 285, 500 and 176 times for $r=3,4,5$ respectively. Trials can repeat. The same branch counts were obtained on replacing both transforms with the older least-suffix and LF implementations, sharing the case logic.

```sh
cd Audit2026
python3 -B - <<'CROSS'
import seven_check as q, routes_tail as t
q.B, q.inv = t.B, t.I
q.guards()
for gen in (q.short, q.stress, q.directed):
    q.run(gen())
CROSS
```

The kernel checked `LinearBBWT.RowOrder.firstSeparates`, which assumes a nonincreasing chain of Lyndon factors with a positive first factor. Rank $b$ as zero, pad finite high blocks with zeros and let $A$ be the chain concatenation. If $H\le A$, the periodic first row of $A$ beats $H$ with any continuation starting at zero and loses to any row starting above $A$'s first symbol. The theorem imports `BBWT.Lyndon` and reports only `propext`, `Classical.choice` and `Quot.sound`. The second separator, the reduction and its iteration remain informal.

### Failed implications

* On `bdbgbbbegbcb` both internal splits of the triple give closed targets with isolated minimum ends via $S(B(W))$. This refutes the proposed split-only extension of the earlier sample. Reverse $J$ works.
* On `bcdebeccebbbdeccebcb` the interior transform ends high despite the whole $bT$ factor. Conversely, dropping strict initial separation in the triple argument allows $A=$ `cd`, $T=$ `d`, $V=$ `cd`, $H=$ `c`. The interior transform then contains `bb`.
* On `bccbebbdebcbdeb` the split after five symbols contributes `c` after the marker, although $t=$ `e`. The alternative cut gives the asserted high follower. This attacks a row identity without giving a distance lower bound.

## Priority

[Zheng, 12 December 2026](https://doi.org/10.5281/zenodo.25117531), eq. (4) and Lemmas 3, 6–8, supplies the graph, reverse move and endpoint bounds. Proposition 9 depends on the number $N$ of arrangements. Even bounding the number of high blocks by six on every closed vertex leaves the ball-growth argument dependent on $N$, which can grow factorially with distinct high letters. Restricting the ball to a fixed number of high blocks also fails. Under reverse $J$, `bcbbbcbdbcddb` goes to `bdbbdcbcbdbcb`, increasing the block count from four to five. Section 7 p. 10 asks for an absolute constant.

[The 27 December ternary manuscript, Lemmas 7–8 and Theorem 9](https://github.com/critno/algorithm-research-notes/blob/c73973208cc47845b2bacf803278dcfd7756830a/strings/bbwt/BBWT-TERNARY-GATHERING-AND-CUTS.md#L92-L150) uses a marker between two letters and relates cuts of a binary necklace. [Its discussion](https://github.com/critno/algorithm-research-notes/blob/c73973208cc47845b2bacf803278dcfd7756830a/strings/bbwt/BBWT-TERNARY-GATHERING-AND-CUTS.md#L160-L170) distinguishes the aligned reachability problem. Neither graph gives a free rotation in Zheng's model. Compare [the unique-minimum manuscript](https://github.com/critno/algorithm-research-notes/blob/c73973208cc47845b2bacf803278dcfd7756830a/strings/bbwt/BBWT-REACHABILITY-UNIQUE-MINIMUM.md) on whole-word paths.

The [earlier search](zh-prior.md) was supplemented with English and Chinese terms for exposure, cyclic shifts, repeated minima, seven minima, cut connectivity and BBWT. The source reviewer checked the single Zenodo version, OpenAlex citation count and public repositories. Direct GitHub code search required authentication. No matching theorem was located. Treat priority as provisional.

**Next, by importance.** Remove the multiplicity dependence or find a genuine distance lower bound. Check whether a double can be forced into the same position with six high blocks. Formalize the output-row classification. Recommend combining this partial result with the earlier families before considering submission.
