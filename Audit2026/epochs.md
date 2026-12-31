# Finite histories and all maximizing lengths · 31 December 2026

[Original baseline](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452) · [Revision reviewed here](https://github.com/stoniah/parry-string-attractors/tree/c49f49bf068aa711d45b79243a92ff164141faa2) · [Earlier scan correction](marks.md)

## Initial verdicts and reconciliation

* **Statement first, oracle.** A reviewer independently obtained the two-instance bound $5N+3$ for a fixed capacity with disposable probes. Use disjoint arenas, immutable snapshots, and no escaping addresses. This yields no equality guarantee between independently generated signatures.
* **Proof and cost.** The proof reviewer accepted DynamicBWT/README.md lines 63–67 and 165–169, batch.md lines 91 and 119–125, and BBWT/notes/cut-index.md lines 24–30. For the latter the actual bound is $9b$ permanent suffix operations per length-$b$ instance. Tradeoff.md lines 164–166 admit an unsafe interpretation. On a global rebuild clock a hot length-one block receives $8n$ calls in replay and active life. An allowance proportional only to its length is insufficient. The [implementation convention](../DynamicBWT/epochs.md) gives both safe alternatives. A fresh reader checked the aggregate space bound and the variable-length schedule.
* **Oracle sources.** [Kempa and Kociumaka, January 2022 v1](https://arxiv.org/abs/2201.01285v1), [Definition 3.3, p. 10](https://arxiv.org/pdf/2201.01285#page=10) and [Proposition 10.15, p. 74](https://arxiv.org/pdf/2201.01285#page=74) cover the numerical operations, including swaps of adjacent intervals. The finite lifetime counts ordinary queries as well. Theorem 10.16 already deamortizes. We do not rely on its sketch to budget replay. Neither statement alone gives a live-space bound. [Section 8, pp. 58–62](https://arxiv.org/pdf/2201.01285#page=58) handles the separate collection of strings. Keep the [corrected scan](marks.md) in Lemma 10.9. The cached source PDF matched the recorded v1 hash. Searches for alternative deterministic dynamic SA and ISA with block moves returned e.g. [Nishimoto and Tabei, 2024](https://arxiv.org/abs/2404.07510v3) and [ESA 2026](https://doi.org/10.4230/LIPIcs.ESA.2026.6) with different expectation or query guarantees.
* **Statement first, ties.** An independent reader derived a balanced hull tree carrying the mass of tied collinear points, bridging a gap only between consecutive original knots. The implemented [support proof](../DynamicBWT/lengths.md) uses exact switches from a local grid. A second reader inspected the implementation through the AVL rotations, sign at the root and tie routing. The grid cell can contain only one distinct line intersection. Witnesses from opposite sides still meet at it, even at a multiple tie. A tie across a subtree need not fill a gap. For signed weights $(0,-1,0,-1,-1)$ only lengths 1 and 5 maximize.
* **Constructions.** The first check of the alphabet-only bound gave a padded ring and an extension with one short marker. A second reader checked the directed trail proof and proposed excursions along both orientations of a nonneighbor pair. The residual reverse ring extends the construction through $k=A(A-1)$. A fresh reader checked the last step independently, including the two parity orbits. The sharp upper bound is attained by choosing $r=R$. Smaller $r$ in the construction prescribes the set and need not maximize its size.

## Literature and significance

A search on 31 December covered normalized substring complexity, maximal and maximizing lengths, linear factor complexity, finite prescribed profiles, directed and de Bruijn walks, and support queries with collinear hull points. We checked the following overlap.

* Linear multiplicity already follows from [Fici and Shallit, December 2021, Theorems 3 and 9, pp. 6 and 12](https://arxiv.org/pdf/2112.12125). Use the infinite Stewart word specified by repeating `0?1`. Each position eventually fills. For $j\le 3^{\ell-2}$ all its binary length-$j$ factors already occur in the length-$3^\ell$ partial prefix, and those occurrences survive filling the hole. There are exactly $2j$ in the limit. No longer length in the filled prefix can exceed ratio two.
* [Kucherov and Nekrich, 2025, revised 2026, Example 2 and §§2–3](https://arxiv.org/pdf/2510.16454) give three tied lengths and a streaming slope approach. [Kutsukake et al., Theorem 4](https://arxiv.org/pdf/2005.09524v3#page=5) identify a Thue–Morse maximizing length. A long maximizing length alone does not count ties.
* [Fischer, Kurpicz and Nalbach, December 2026, Algorithm 1](https://arxiv.org/pdf/2610.39482v2#page=4) use slope events for a terminated input. The [implementation repository](https://github.com/regindex/substring-complexity) describes an argmax. Handling of all ties in its code was not verified. The source search also located [Pape-Lange's dissertation, §2.3.6](https://d-nb.info/1309143757/34#page=30). Dynamic hull techniques are classical, including [Overmars and van Leeuwen, 1981](https://www.sciencedirect.com/science/article/pii/002200008190012X). No priority claim for the hull machinery.
* No direct earlier sharp count with both observed alphabet size and prescribed density was found. Priority is provisional. The more promising result is the dense construction that reuses directed edges, since the free-density bound follows by a short counting argument. Further search should check realization results for finite factor complexity functions and Rauzy graphs.

## Reproduction

In an isolated tree of the reviewed revision with the new files, use Lean 4.19.0 and CPython 3.11.12 with assertions enabled.

~~~sh
lake build BBWT
for name in BBWT/notes/CutIndex BBWT/notes/Tradeoff DynamicBWT/Batch DynamicBWT/Profile Audit2026/Context DynamicBWT/Replay
do
  lake env lean -t0 -DwarningAsError=true "$name.lean"
done
for name in epochs_check lengths_check attainment controls
do
  python3 -B "DynamicBWT/$name.py"
done
~~~

* [Epochs](../DynamicBWT/epochs_check.py) checked 7,680 comparisons of LCE, ISA and restored state. Binary texts through length seven, a 500-query pause, and seed 14131 with 698 insertions, 697 deletions and 535 swaps forced 561 exchanges. At most 16 real machine updates per tick including replay and construction. The mock sorts suffixes and logs writes to both sparse and repeated addresses. [Lean](../DynamicBWT/Replay.lean) imports Std and proves the semantic exchange for arbitrary transition functions and the size allowance. Its printed dependencies are propext and Quot.sound, plus Classical.choice for the allowance. None of these proofs constructs a suffix array.
* [Lengths](../DynamicBWT/lengths_check.py) checked 8,354 word instances including all binary words through 11 and ternary through 7, constructions and reversals. Seed 50112 also exercised 1,200 signed changes with 3,600 support comparisons. A two-knot test represents a trillion tied integers. The oracle computes literal factor sets and obtains signed events by second differences. No full update time is inferred.
* [Attainment](../DynamicBWT/attainment.py) checked 7,650 distinct-edge and 2,898 paired constructions by literal substring sets through the last feasible length. The remaining lengths fail by the window bound. Paired cases cover $3\le A\le13$, every claimed high density, $r=3,4,7$ and three paddings.
* [Six negative controls](../DynamicBWT/controls.py) failed as intended. They remove rollback, reverse replay, slow replay, omit missing winners, fill an invalid gap or perturb the exact zero. These are isolated mutants.

| Result | Mathematics | Resources | Tests | Formal status | Originality and recommendation |
|---|---|---|---|---|---|
| Epoch schedule and tradeoff clarification | Accept under stated interface | Soft linear live words, polylog overhead. Reclaim temporary tables promptly | Mock and mutations | FIFO and allowance | Standard scheduling refinement. Keep as implementation detail |
| Index of every maximizing length | Accept signed-event reduction | Linear in knot count plus one, logarithmic rank and select | Exact model and controls | Hand proof | Useful extension. Include with joint index after independent review |
| [Sharp tie count](../DynamicBWT/attainment.md) | Accept in stated integer range | Explicit witnesses. No general density algorithm claimed | Both constructions | Hand proof | Candidate finite extremal result. Broaden range and check priority before submission |

**Residual risks.** Most consequential is the missing efficient dynamic suffix-array implementation, including grammar maintenance and physical allocation. Verify it by tracing accesses against the bounded interface and a separate literal oracle. Next connect the signed events to the sparse tree in a complete implementation and formalize the switch and witness proof. Separately test larger and fractional densities. The extremal result has no dependency on the suffix oracle.
