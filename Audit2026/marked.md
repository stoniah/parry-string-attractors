# Arbitrary marks on compressed input · 31 December 2026

**Defend the frozen scalar theorem under its input promise. Revise before submission.** The most interesting step is aggregating hits for every candidate without enumerating its starts. The [frozen proof and AVL code](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/Transversals) have different resource bounds, as stated there. The [new balancing implementation and distinct-support extension](https://github.com/stoniah/parry-string-attractors/commit/e8e6c8804b60ac0a63ddf82d7efd2acc5f53c015) came later. No mathematical counterexample found to the original under its hypotheses.

## Initial reviews and dependencies

The [statement-only derivation](mk-blind.md), [line-by-line review](mk-proof.md) and [literature search](mk-priority.md) were independent. The last two columns below identify the checks and where a failure would propagate. Let $N=n+2$, $e$ count edges of the prebuilt two-sentinel CDAWG and $g$ count distinct supplied marks.

| Step | Location | Necessary implication checked | Exposure |
|---|---|---|---|
| Candidates | frozen marked.md 29–33, compact.md 28–38 | Both endpoint deletions of a shortest miss increase frequency. The prefix branches and is shortest in its end class. Include source edges. | Every shortest answer. Independent of the one-mark-per-letter transversal filter. |
| Blocks and tags | frozen marked.md 37–47 | Path lengths to a state form an interval. Deterministic disjoint incoming blocks put the shortest prefix last. Pair with every continuation to get exactly the starts, one per copy. Longest continuation gives first start. | Every result on CDAWG inputs, including ties and multiplicity. |
| Growth and height | frozen marked.md 47, [new balancing review](mk-balance.md) | Decorated length at most $N(N+1)$. Weight counts tokens while descent width ignores them. Charge all temporary rules. | Logarithmic descent and linear space. A balance defect need not falsify the coverage recurrence. |
| Gaps | frozen marked.md 49–62 | Every token before a mark separates from it at a right turn. Shifting through identical descendants preserves realizability and ordering of competing distances. | Scalar and deletion algorithms. Lean covers the expansion identity. |
| Capped propagation | [deletions.py 15–135](../Transversals/deletions.py), [initial review](mk-del.md), [crossing repair review](mk-final.md) | Minimize separately for each position before truncating. Each excluded pair remains dominated by distinct identities after each shift. A short support retains every closest crossing. | All deletion outputs. Counting occurrences instead would overcount a mark in overlapping copies. |
| Query | [deletions.py 143–197](../Transversals/deletions.py), [fresh trie review](mk-trie.md) | Sort participating marks once, distribute ranks through owner lists and charge each probe to a unique query subsequence. | Specified deletions only. |

Review hashes distinguish successive proposals. The first deletion pass used a sorted tuple dictionary with a larger comparison bound. The second (`updated.py`) added token addressing and crossing copies. On `00` marked at zero-based position 1 the first copy of `0` does not certify the hit. The final `trie.py` reviewed is byte-identical to published `Transversals/deletions.py`. Only this last version claims the faster query construction. The earlier hashes identify scratch drafts. The reproducible baseline remains the frozen repository.

## Verdicts

| Claim | Mathematical | Time and space | Experimental | Lean | Originality | Importance and recommendation |
|---|---|---|---|---|---|---|
| [Scalar](../Transversals/marked.md) | Defend for arbitrary streamed sets, empty cases included | $O(e\log(e+1))$ preprocessing or linear ordered, $O(e+g\log N)$ per set, $O(e)$ words. Frozen AVL uses $O(e\log N)$ preprocessing and words, $O((e+g)\log N)$ per set. | Both variants pass exhaustive masks and structured cases | Expansion lemma only | Prior explicit algorithms and candidate bound. No matching bulk compressed bound located | Strongest claim for sparse marks on repetitive words. Revise with model and prior art |
| [Binary balancer](../Transversals/centroid.py) | Pass for reachable rules | Linear construction after ordering, height at most $11\lceil\log_2 M\rceil$ for decorated length $M$ | DAG, weight and depth tests | None | Adaptation of [GJL](https://arxiv.org/pdf/1902.03568#page=7) | Important implementation evidence. Credit existing theorem |
| [Distinct supports and profile](../Transversals/deletion.md) | Defend with distinct stream, integer budget, initially valid set required only for essential marks | $O(e(K+1)+g\log N)$ beyond preprocessing, $O(e(K+1))$ words | Literal occurrence, private and crossing checks | Uses expansion lemma, caps informal | [ESA 2018, Thm. 22](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.52/LIPIcs.ESA.2018.52.pdf#page=9) already treats essential positions. [Comparison](mk-res-prior.md) derives an explicit-text variant | Useful extension, include with scalar result |
| [Specified deletions](mk-trie.md) | Pass for subsets of original marks, independent queries | Construction within profile bounds. $O(r\log(r+1)+2^r\log(e+1))$ per query, stack bounded by trie | Literal subsets plus independent synthetic probes | None | Standard subset lookup once supports are available | Small-budget application only |

## Reproduce

CPython 3.11.12, assertions enabled. Use a separate export of the original revision for the original extended command. From the repository root run the following. The full `sh check.sh` passed, including the new regular checks. Extended runs are separate.

```sh
python3 -B Transversals/marked_check.py --extended
python3 -B Transversals/marked_check.py --centroid --extended
python3 -B Audit2026/grain.py
python3 -B Audit2026/centroid_check.py
python3 -B Audit2026/centroid_mutations.py
python3 -B Audit2026/marked_index.py
python3 -B Audit2026/deletion_check.py
python3 -B Audit2026/selection_check.py
lean -DwarningAsError=true -t0 Transversals/Marked.lean
```

* Each extended run covered 1,187,043 word/mark choices through length eight up to renaming, then 600 seeded words and four structured examples (48642). This harness shares a graph builder. The independent graph and occurrence checks below matter.
* Literal unfolding of 133,353 binary grammars with one to four rules gave 91,437 positive-width cases and 457,643 queries. All three distance mutations failed. Balancing faced 38,226 reachable DAGs, 19,530 weight vectors in both orientations, 300 random trials (55019), four deep cases and four rejected mutations.
* Independent end-set rows on 1,396 inputs including reversal/relabeling (197001) checked order options and candidate records. A separate Zimin padding demo at depth 60 used 2,023 arcs and 27,658 grammar symbols of height 248 for 10,376,293,541,461,622,783 positions. This measures representation size. It does not time the RAM model.
* Literal end sets and all occurrence intervals (62013) checked 54,279 builds through length six and 192 larger builds. All 329,395 + 121,284 deletion queries agreed. Four mutations failed. A wrong selection branch survived these cases and failed on keys `[2,0,3,1,5,4]` at cap four in 5,050 separate selection tests. The [crossing](mk-final.md) and [trie](mk-trie.md) reviews describe additional independent runs and protocols.
* Clean standalone [Marked.lean](../Transversals/Marked.lean), Lean 4.19.0, imports Std only. No placeholders. `bound` and `spread` use propext and Quot.sound. `exactDistance` and `covered` also use Classical.choice. They identify delivered gaps and half-open coverage for one selected slot in an arbitrary binary expansion with zero-width tags. DAG merging, top distinct positions, graph correspondence, balancing and costs remain informal.

## Ranked objections

1. **Priority and positioning.** [DCC 2026, author manuscript §§3–5](https://koeppl.github.io/bin/paper/dcc26attractor.m.pdf#page=5) already discusses CDAWG verification and charges a window-length term. The literal Boolean inference fails on pattern `aa`, position 1 (one-based), window `ab`. The factors `ab` and `b` have the same end set but different coverage. This challenges that inference alone. Compare final publisher text and any revisions, and seek an independent compressed batch theorem before claiming priority. The [source review](mk-priority.md) separates deductions and search limits.
2. **Model.** A scan of the graph per set remains. The deterministic linear preprocessing option trusts ordered arcs. Dictionary chaining has conditional cost. A deterministic linear algorithm for unordered bare arcs would need a separate ordering argument.
3. **Formal gap.** Prove the shared-DAG truncation invariant next, then connect it to the CDAWG path bijection. The proofs and tests here justify further review, with no end-to-end formal claim.
