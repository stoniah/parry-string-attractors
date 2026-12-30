# Explicit membership · adversarial review

31 December 2026 · [Frozen source and line numbers](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/ExactLength/explicit.md) · [Repair and refinement](https://github.com/stoniah/parry-string-attractors/commit/40730220fa307d38ebf6ccf2feb79320c60ecfca) · [Source comparisons](explicit-priority.md) · [Queue](queue.md)

**Pursue the negative-document result.** I would defend the [new deterministic construction](../ExactLength/stars.md) as a candidate extension of known exact-length algorithms. It handles arbitrary numbers of negatives under a local condition that can hold even with many different left and right extension sets. Its general bound is exponential in the number of negatives. A stronger exponent uses a theorem from a recent preprint. The [four-bit implementation](../ExactLength/stars.py) is independent of that theorem.

## Separate initial verdicts

* The statement-only reviewer reconstructed the two original bounds using predecessor reporting on suffix intervals, products of extension sets and sparse corrections. The reviewer independently suggested grouping repeated sides and choosing a cheap suffix, initially using a maximal matching approximation.
* The proof reviewer accepted the abstract model, identified an overflow and a misleading test counter, and requested an explicit convention for nonobserved letters.
* The source reviewer first identified the document predicate in Okabe et al. and a failed charging argument. After comparison the reviewer downgraded both all-positive and EBF novelty in view of SPIRE 2018.
* Fresh reviewers tested the exact prefix optimizer, the independent word oracle and the second merge separately. They found that a tie order is essential to reproduce the **budget**, that the old copy cutoff cannot be imported unchanged and that synthetic exceptions must be restricted to the union rectangle. All three are addressed. These are independent model reviews, without external peer review.

## Decisions

All queries below fix the membership vector during construction, require at least one positive and return descriptors. Times assume polynomial integer codes and constant-word counters. The evidence letters refer to checks below.

| Claim | Mathematical verdict | Time and space | Experiments | Lean coverage | Originality and scientific weight | Action |
|---|---|---|---|---|---|---|
| All positives and exact lengths | Defend | Deterministic linear preprocessing, constant count, output-linear query | B, W | Local criteria | Routine extension of SPIRE 2018 Thms 6 and 10 | Cite as corollary |
| EBF with arbitrary negatives | Defend with real extension counts | Same | B, W | Informal | Low novelty given linear EBF enumeration and global naming | Include as corollary |
| Original adaptive MAW theorem, lines 9–23 | Defend with alphabet convention | $O(N+\min(D,(m+1)2^{\lceil r/2\rceil}))$ with local choices | B, W | Local tests and split only | Useful combination, older split identity | Preserve as baseline |
| Prefix covers and repeated merges | Defend | Deterministic local minimum of the stated budgets. Concrete global $O(N+(m+1)3^{r/4})$, constant-delay reporting | W, K, F, C | Count test, membership and fold invariant | Most promising contribution, priority open | Develop |
| Base 1.2 and linear regime | Defend conditional on Ye Thm 7.7 | $O(N+(m+1)1.2^r)$, including blocked-cell lookup | No implementation of the large block | Informal transfer | New application plausible, circuit bound prior | State dependency prominently |

## Checks by dependency

1. **Tables.** Frozen explicit.md 27–35, explicit.py 54–117, Contexts.lean 9–69. A missing full cell with both truncations gives two occurrences differing on both sides, including endpoints. An omitted local center contributes no veto. Each predecessor list of size at least two charges the outgoing edges of its distinct reversed suffix-tree node. Lists of size one cost one per node. A child list is scanned once by its parent. This proves total linear incidence size, including empty documents.
2. **Naming.** Lines 39–43, explicit.py 24–117, Transversals/basis.py 9–56, index.py 10–57. Unique terminators prevent a shared prefix crossing a boundary and justify the last-letter Kasai comparison. The DC3 sample includes the dummy position for length one modulo three. Triple names distinguish the join of the two residue classes. Rank comparison after one or two symbols merges the orders. Filtered rank intervals and adjacent minima recover local branching depths. Equal minimum depths retain a common stack identifier until a smaller depth intervenes. Reparenting the previous child gives valid local trees even if the new parent has a higher ID. Reverse parent-first traversal avoids assuming numerical postorder.
3. **Original veto accounting.** Lines 47–78 and explicit.py 224–318. The negative weight counts missing pairs on the common truncations even when a positive contains the full cell. Direct signed cancellation leaves one penalty per veto. In the split, compatible pairs have exactly one address. When masks overlap, an answer requires actual exceptions covering the entire intersection. Each such pair is touched. Missing this branch loses answers. The strict comparison to $D_X$ bounds the original half widths. Resetting only touched entries is sufficient.
4. **Outputs.** Lines 80–88 and explicit.py 155–222, 320–337. Stable global passes put column headers before row headers and exclusions in increasing column order. Each nonempty gap contains only outputs. Productive lengths and at most two singleton groups give constant delay. A real EBF incidence occurs once per document, so positive-only support of size $p$ suffices. Printing middles is additional.
5. **New optimizer.** Revised stars.py 16–119, 149–226. Fresh naming preserves equality of partial sets by induction. Parallel edges count once for degree, with all weights retained. A skipped edge touches an endpoint forced by $K+1$ distinct neighbors. The compact graph has at most $K(K+1)+1$ retained edges up to cutoff. Matching searches operate on compact IDs. Only the last prefix at each feasible cover size matters. Since $D_X\le q\ell s$, all fixed polynomial costs in its bit length fit the local input charge. Comparing to $D_X+\ell+s$ is essential. On two identical documents 01 with one positive, $D_X=3$ and the new one-bit budget is 6, below 7 but above 3. This comparison still bounds the key widths.
6. **Synthetic records and keys.** Revised stars.py 122–146, 200–275, explicit.py 127–151, 240–334. A merged exception must have positive incidence and as many hits as relevant records containing its varying letter. Thus the veto is a union and list mass cannot increase. A second merge can use synthetic inputs. Direct flags override partial exceptions. The global short-chunk table prevents per-cell logarithmic overhead. Codes fit three base-$(N+1)$ digits by the selected budget. A failure of the large partition transfer leaves this implementation intact. A failure of the cover optimizer would leave the original direct and split proof.

## Reproduction and objections in severity order

**1. Priority and scope.** The strongest editorial objection is direct derivability from existing algorithms. The [comparison](explicit-priority.md) traces the known intersection formula, EBF enumeration, prior scan counterexample, bounded-cover kernel and partition results. The unresolved comparison is whether an earlier algorithm already combines repeated support merges, sparse exceptions and this local bound. No claim of global priority. The general negative-mask barrier persists.

**2. Concrete failure, repaired.** On 64-bit CPython the frozen call `ExplicitIndex([()], [0], extra=2**63)` raises `OverflowError` at line 197 when taking the length of a range. One less passes. With 512 empty positives the same count is $N^7$. Adding the interval size arithmetically at revised line 213 fixes counting and permits lazy output. For sparse original names keep the inverse map and gaps, or use the dense-plus-extras API.

**3. Formal coverage.** Clean Lean 4.19.0, warning-as-error. The original table and context lemmas use `propext` and `Quot.sound`, with `Classical.choice` also in target and commonBucket. [Stars.lean](../ExactLength/Stars.lean) adds count equality, both orientations, selection under a grouping hypothesis, initial validity from literal infixes, and preservation under any further valid fold. Axioms are within the same three, no placeholders. The Lean MAW definition uses the two truncations. The matching routine, suffix trees, complete encoding, delay, EBFs and cost proof remain informal.

**4. Experiments.** From this revision with Python 3.11.12 and pinned Lean run

```sh
export PYTHONPATH=.
python3 -B ExactLength/explicit_check.py --extended
python3 -BP Audit2026/explicit_oracle.py
python3 -BP Audit2026/star_probe.py
python3 -BP Audit2026/fold_probe.py
python3 -BP Audit2026/star_cost.py
sh check.sh
root=$PWD
tmp=$(mktemp -d)
git archive 8b4ed35e61150421ddb1f35dd9f5d742b9e74452 ExactLength Transversals | tar -x -C "$tmp"
cd "$tmp"
python3 -B ExactLength/explicit_check.py --extended
python3 -BP "$root/Audit2026/explicit_oracle.py" --baseline
lean -DwarningAsError=true ExactLength/Contexts.lean
```

* **B** Both versions passed 38,639 triples up to renaming and 540,946 mode/target builds, plus random and long inputs. The old 458 split count excluded the 700 regular random cases. The new 12,291 counts folded centers over the enlarged counted sample, so the numbers are not comparable.
* **W** Seed 3492880422, independent literal word sets. Each version passed 163,272 count/report comparisons and 79,934 decoded results, including 6,754 exhaustive input/target tuples, 300 random inputs, 900 transformations and 54 stress cases. Large interval probes separately reproduce the old failure. The revised run exercised 346 mixed and 102 tiled centers.
* **K** Seed 3112007, 10,224 ordered kernel checks against enumerated covers, 3,000 optimizer comparisons, 256 digit pairs and 5,000 chunk checks. Premature degree cutoff, single-hit cancellation and duplicate edge counting were detected.
* **F** Seed 30131, 5,456 exhaustive triples and 1,200 random families. Both preliminary orientations preserve literal veto sets. Replacing the varying count by one hit or the whole group size on the second merge failed. Both separation families checked at six scales through 24.
* **C** Seed 31725, 365 traced builds. 25,336 headers against a 71,353 copy budget. Direct enumeration visited 52,263 cells for 45,538 vetoes and 6,725 exceptions. The complete support graph at 48 used 290 headers and no direct cells on input size 338,833. The matching work can be large in practice. These traces check specific charges, without establishing asymptotics by timing.
