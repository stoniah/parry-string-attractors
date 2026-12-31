# Compressed universal certificates and four simultaneous witnesses

31 December 2026 · [Original theorem](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/Transversals/compact.md#L5-L15) · [Repair and new result](https://github.com/stoniah/parry-string-attractors/commit/47e9e7d0eb3f577e32697b69b93c8c8ccddd176d)

**Retain the original public theorem in its stated model.** The private subtraction routine rejected a legal input on `0101`. Both public calls avoid that case. The stronger new [four-transversal result](../Transversals/four.md) is a hand proof for explicit text.

## Independent passes and adjudication

* The [statement-only reconstruction](co-blind.md) derives the candidate bound, leftmost offsets and multiplicities. It leaves recovery open. Its `xaay#xaa$aay` example rules out filtering solely by substring-minimal rarity plus unequal chains. Here the two separators are ordinary letters. The manuscript keeps a superset and applies local tests, so the example does not invalidate it.
* The [proof and cost ledger](co-proof.md) gives original line numbers, the dependency on the [basis review](basis.md), the minimal helper failure and both call sites. At the two loci after `0` and `010` the allowed tail lengths are respectively {4,2} and {2} when excluding 0. I checked the residual length 4. Every larger tail begins with 1. In general an excluded forced initial would eliminate every larger tail, violating the strict gap. The [repair](../Transversals/compact.py) clears the exclusion and [a separate reviewer](co-attack.md) checked it. The revised text also explains the right sentinel.
* The primary [literature pass](co-priority.md) separates earlier minimal rare words, path statistics and grammar partitions from the coverage decision and witness extraction. In particular [DCC 2026, §4, p. 5](https://koeppl.github.io/bin/paper/dcc26attractor.m.pdf#page=5) inspects the full window for supplied marks. I checked the existential propagation issue separately. On `aabb` with marks 1 and 4, `aab` and `ab` end only at 3. Only the longer one crosses a mark. This challenges an inference as written. The audited proof does not use it.
* The [first attack](co-attack.md) covers the common-length case. A [fresh review](co-extend.md) attacked unequal lengths, binding, mixed letters and multigraph peeling. The [coloring comparison](co-four-prior.md) concerns the special case. I also looked for the full claim under substring-minimal failures, transversals, attractor hypergraphs and minimal coverage certificates. [Faro, Marino and Pavone, Prop. 3.2](https://arxiv.org/pdf/2610.10950v1#page=7) minimize position sets by inclusion. That order and substring containment differ. No exact earlier bound located. Discovery of an earlier special case would affect its priority even if the extension remained distinct.

## Verdicts

| Claim | Mathematics | Time and space | Experiments | Lean | Originality | Significance and action |
| --- | --- | --- | --- | --- | --- | --- |
| All shortest descriptors, universal decision | Supported via branching, shortest representative and local flags | Deterministic linear in edges on dense word RAM, prebuilt padded graph | Literal graph and word checks below | Chain arithmetic only | Candidate bound established. Classification in this interface provisionally distinct | Useful specialized algorithm. Retain with exact assumptions |
| One witness and per-letter choice counts | Supported for the leftmost shortest failure. Private assertion repaired | Same bounds. No multiplication of the full product or spelling of labels required | Nested languages, intervals, overlap and mutations | Counts and forced exclusion, no traversal | Coverage criterion elementary. Bare-input recovery is the candidate contribution | Retain alongside decision. Avoid general verification priority |
| [Four for the full minimal basis](../Transversals/four.md) | Supported including lower bound on `01213230` | Deterministic linear in explicit length and space, dense integer letters | Literal unions for **all** minimal words, sharp instance and mutations | Conditional assembly and local implications | Prior conflict coloring. Mixed-letter exclusion and sharp bound appear distinct | Strongest new combinatorial result here. Develop with classification for submission |

The principal open proof obligation for formal verification is deriving the row and chain structure from actual word occurrences. The simultaneous theorem also needs a formal proof that the conflict graph is 3-degenerate. The most consequential scope risk is substituting minimal coverages or arbitrary bad superstrings for the substring basis. Neither implication is used. Next investigate construction of these four rows on compressed input.

## Reproduction

From the repository root with Python 3.11.12 and Lean 4.19.0, using fresh copies of standalone Lean files for isolation.

```sh
lean -t0 -DwarningAsError=true Transversals/Compact.lean
lean -t0 -DwarningAsError=true Transversals/Joint.lean
python3 -B Transversals/compact_check.py --extended
python3 -B Transversals/compact_demo.py
python3 -B Audit2026/tails.py
python3 -B Audit2026/redundant.py
python3 -B Audit2026/tail_mutations.py
python3 -B Audit2026/compact_check.py --extended
python3 -B Audit2026/four_mutations.py
sh check.sh
```

* Original suite reproduced on the frozen export. 142,418 words through length ten up to renaming, 2,000 random and 160 chain checks. The demo passed 500 padding comparisons and three large examples. The extended certificate suite passed again after repair.
* The independent builder in [tails.py](tails.py) takes literal continuation sets, contracts forced paths and shuffles arcs. Seed 31122026. The [ledger](co-proof.md) counts were reproduced including 146,553 calls, 68,611 intervals, 2,856 additional exclusions and all six detected mutations. Edge counts check the implementation against the proof, with no speed inference from the slow builder.
* [Literal oracle](compact_check.py), seed 13913. All 142,418 words through ten for the new family, through nine for the independent compressed comparison. Family sizes 0 through 4 occurred 2,616, 23,865, 70,444, 42,864 and 2,629 times. These are outputs of the construction, not optima. Also 500 random inputs with reversal, relabeling and fresh separator padding and 32 chain cases. All five [family mutations](four_mutations.py) detected. Omitting mixed-letter conflicts fails on `0101212`. Limiting the greedy choices to three fails on `010212`, which alone would not prove sharpness. The seven bigrams on `01213230` give maxima 2, 4, 6, 7 witnessed by one through four rows over all 16 choices.
* Both files import only Std. No placeholders or extra axioms. The four original and six new statements report subsets of propext, Classical.choice and Quot.sound. The exclusion lemma needs none. The new `joint` proves simultaneous selection assuming valid backup positions, color separation and valid transfers for assigned letters. Graph and word hypotheses remain manual. Project suite passed. The full-basis extension and final Lean assembly were added during that run and their affected checks were separately rerun.
