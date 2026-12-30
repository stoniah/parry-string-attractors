# Separate compressed inputs and EBF hardness · 31 December 2026

Frozen [separate.md](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/ExactLength/separate.md), [prescribed.md](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/ExactLength/prescribed.md) and [ebf_ov.md](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/ExactLength/ebf_ov.md) at `8b4ed35e61150421ddb1f35dd9f5d742b9e74452`. These three files were unchanged at `10c26e64b3f875564d37d8539bc61e3c3fb54aad`. [Repairs and new proofs](https://github.com/stoniah/parry-string-attractors/commit/9008521e0625c08f289d2e117ca6df62cfa7fd06) are later changes. See the [independent source comparison](separate-priority.md).

## Initial verdicts before reconciliation

* **Statement first.** A reviewer given only the definitions and targets derived an alternative approach with colored virtual tries, explicit exceptional cells, half-mask disjointness and persistent lists. The reviewer also proposed an independent distinct-letter prefix OV gadget with compressed graph construction. No counterexample emerged. The alternative implementation and persistence estimates have no role in the accepted proof.
* **Manuscript and resources.** The line review supported all four mathematical bounds subject to the model below. It identified a missing normalization before the faster LCE call and a reproducible root deletion in optimized Python.
* **Sources.** The independent literature pass found the explicit symmetric-difference problem, prior single-document compressed results and a prior formal refutation of an explicit multiple-document scan. The separate orientations and compressed EBF lower bound remained plausible contributions.
* **Subsequent checks.** Fresh reviewers attacked the two fixes, the alternating-weight accounting, the tagged reduction, and the exact-scale padding and graph builder. One supplied the untagged endpoint argument. A separate tester built graph inputs and literal extension tables from scratch.

## Ranked objections

1. **High, implementation, repaired.** [Frozen ebf_ov.py line 132](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/ExactLength/ebf_ov.py#L132) called `intern(root)` inside an assertion. Optimized Python removed the call. A minimal legal width-one block gave a graph with one empty state instead of four source edges. This invalidated graph experiments under optimization. The hand construction and normal-mode experiments survive. The new builder records the root unconditionally and merges states by sorting. Reproduce in each revision with

```sh
python3 -BO -c 'from ExactLength.ebf_ov import compressed,instance; print(compressed([(1,1)],1)); w,d=instance([1],[1],1); print([len(compressed(doc,w)[0][0]) for doc in d])'
```

   Observed root degrees changed from `[2,3,2,2]` to the required `[9,7,8,9]`. An independent preliminary test of the simple hoist found the defect on all 1,880 old optimized graphs. The final implementation passed the same mode comparison.

2. **Medium, missing hypotheses, repaired.** [Tomohiro I, Theorem 2 and §2](https://arxiv.org/pdf/1611.05359v2#page=2) requires a suitable integer alphabet and an injective production mapping. A dense text alphabet may have an arbitrarily high code for its only nonempty center, as in distinct letters followed by a repeat of the last. Rank terminals actually used and intern reachable right-hand sides. When the concatenation is short, use direct suffix sorting. This issue concerns the comparison route in separate.md line 39. The [new direct construction](../ExactLength/separate.md#linear-working-space-by-alternating-weights) removes that dependency.
3. **Medium, scope and priority.** All reports are descriptors, with a letter for singletons or two endpoints and an interval in a named document. The interval may be empty. Writing all characters costs extra. Worst-case query time uses static perfect hashing. Python dictionaries do not certify that guarantee. The lower bound concerns uniform deterministic algorithms under the stated OV conjecture. A matching unconditional lower bound or historical priority remains unproved.

## Dependency and cost trace

Let $E$ count input edges, $N$ padded letters. Use valid topological graphs with edge initials and lengths, dense local maps, orientation flags and distinct fresh boundaries. Local real extensions exclude markers even though markers affect the graph. The optional interval of globally missing letters is represented by its endpoints. No query for an all-zero membership mask is included.

| Dependency, frozen lines | What was checked |
| --- | --- |
| Separate 15–26, containment 69–77, collection 28–60 | End classes give one reaching word per length. The shortest label giving a branching real row is $aX$, since otherwise $X$ would have the same ends. Interior loci give the disjoint paths of [the audited local interface](exact.md). A terminal-only row counts for left eligibility but contributes no real cell. Only empty or locally maximal centers can qualify. Reverse input transposes endpoints and reflects the witness interval. |
| Separate 28–49 | The incoming length intervals partition the class, so their first letters spell the missing prefix of the longest representative. Concatenating the suffix-link representative completes it. Reversing each rule also reverses every descendant expansion. Fixed-document comparison uses sorted local lists, capped LCE and the normalization above. Popping run boundaries and selected pair sides leaves substitutions exact. Each expanded adjacency is weighted once via its lowest rule. |
| Separate 51–72 | A fixed center membership class induces the same prefix forest for all participants in one orientation. Project a path once per class and recompute its final continuation. A missing side entrance would have a junction at the LCA of two marked descendants. Explicit opposite columns must be marked too. This gives linear total marks for fixed document count even with coincident projected first steps. |
| Separate 74–91 | Excluded anchor and inclusive top give one signed contribution exactly for anchors below the queried child with top outside. The interval and depth filter enumerate the same set. A useful cell has an explicit endpoint. Cut explicit column lists at present cells and skip the unique continuation for implicit rows. Products are retained only when productive. Clipped Cartesian traversal uses constant query workspace. |
| Prescribed 23–49 | Count positive centers and local eligibility before projecting. For a common center missing from a negative graph allow a temporary bit. An erroneous collision would cover the lower of two comparable surviving tops, contradicting original disjointness. At marks clear missing negative centers. A row is counted once even with many cells. Disjoint paths justify arithmetic on packed counts without carries. |
| Prescribed 51–81 | The two half-mask buckets meet uniquely exactly for disjoint negative sets. At a present cell with no positive occurrence, equality of negative occurrence and negative intersection masks can still certify a MAW. In interiors, opposite columns and eligibility never carry bits from holes. Always skip the forced continuation even if all negative contributions are fictitious. At most $B=2^{\lceil r/2\rceil}$ isolated lists per child for $r$ negatives. Preorder snapshots on whole child intervals avoid sorting all copies. Masks and addresses must fit constantly many words. |
| Prescribed 83–93 | On each path the length stack incurs at most $q$ selected hits and one failed test. At one vertex distinct passing letters give at most $\sigma$ hits. Store successful explicit keys once. No bound on the number of packed negatives is needed here. These are preselected lengths, unlike online choice after preprocessing. |
| EBF OV 13–40 | In the positive each nonempty bispecial middle is a spine prefix. Overlapping guards catch all adjacent pairs, whole-spine cells and nonrow predecessors. A selected row controls occurrence while the short block and final marker control a second successor. Each orthogonal pair has a distinct descriptor. Empty coordinate supports are allowed. |
| EBF OV 42–63 | A grammar alone would be insufficient. Marker-starting suffixes and the disjoint groups of tails give actual tries. The full spine gives an exit at maximum length. Equal minimum tail lengths imply a common end, hence nested right languages. Equal counts force equality. Group boundaries respect the unique terminal. Uniform zero-output deadlines handle reporting even without a delay promise. The $m$ effective lengths suffice for the query consequence. |
| [New upper proof](../ExactLength/separate.md) | Second cut counts only neighboring literal symbols. Both members of a selected explicit pair survive popping. The derived recurrence $4A'\le3A+27R+V$ suffices for linear temporary space. This uses the known alternating strategy of [Jeż §6.1](https://arxiv.org/pdf/1111.3244v4#page=22) and [I §4.2](https://arxiv.org/pdf/1611.05359v2#page=10). Reusing old dictionaries indefinitely would defeat the bound. |
| [New rectangular proof](../ExactLength/rectangular.md) | Same-marker lengths require a partial token LCP. Offline position queries and two-integer state keys fit two radix digits each under the rank and word assumptions. The injective copy preserves cells with no row letter. A middle crossing the final row into the filler contains $z$ and is covered by the prefix. The added negative has no row letter and supplies $Gm$ distinct centers in either graph model. This forces the lower as well as upper scale on $E$. The endpoint uses shorter local spines in the coordinates. |

## Reproduction

CPython 3.11.12 and Lean 4.19.0. In a clean export of the frozen tree, then again with the revision above, run

```sh
for f in ebf_ov separate prescribed
do python3 -B "ExactLength/${f}_check.py" --extended
done
mkdir -p build/ExactLength
for f in Separate Prescribed
do lean -DwarningAsError=true -o "build/ExactLength/$f.olean" "ExactLength/$f.lean"
done
```

On the later tree also run

```sh
export PYTHONPATH=.
LEAN_PATH=build lean -DwarningAsError=true ExactLength/Tagged.lean
python3 -B Audit2026/sep_oracle.py
python3 -B Audit2026/sep_shrink.py
python3 -BO Audit2026/sep_graph.py
python3 -B Audit2026/sep_radix.py
python3 -B Audit2026/rect_oracle.py
python3 -B ExactLength/rectangular_check.py --extended
```

* Baseline extended reruns gave 240,988 orientation cases, 240,432 prescribed builds and 4,800 four-document builds, including depth 60 and 137 positives. The OV rerun gave 1,000 block trials, 4,432 vector pairs and 438 dual-index cases. The final graph builder again passed the OV suite, including a 450,445,104-letter padded instance with 60,087 joint edges. The alternating implementation repeated the separate and prescribed tests.
* [Independent upper tests](sep_oracle.py), seed `0x5E9A2026`, constructed input graphs by minimizing suffix tries with shuffled local maps. All binary pairs through length four and triples through two, all orientations, plus 100 random and six adversarial tuples with reversals gave 1,471,812 count/report checks and 358,932 descriptors including repeated queries. Removing the continuation skip adds a false MAW 011 on 0111. Dropping the exceptional intersection loses 00 on positive 0 and negative 00. An exclusive floor loses EBF 01 on 01.
* [Recompression](sep_shrink.py), seed 602419, compared 3,680 grammars and 24,860 wrapper outputs to literal expansions. The size recurrence passed and 1,697 skipped flat cuts were exercised. A wrong-side pop failed on two copies of 001. Normal and both optimized compilation modes agreed on 1,880 graphs.
* [Tail sets](sep_graph.py), seed 311226, covered 1,818 fixed assignments, 200 random OV families, 4,650 variable-length assignments and a sparse external alphabet. [Trie and mutation checks](sep_radix.py), seed 654789, covered 16,426 exhaustive and 400 random graphs. They reject cyclic ordering, incorrect partial LCP, shifted initials and cardinality-only merging. Ascending length at equal marker changes the total alphabet order consistently and survives. The independent order test in [rect_oracle.py](rect_oracle.py) detects a mismatch with the specified marker-above-spine order, which alone is not a graph counterexample.
* [Tagged oracle](rect_oracle.py), seed 318062, checked 9,732 list pairs, 16,306 batches, 4,918 graph languages and five mutations including removal of guards and final markers. [Integration](../ExactLength/rectangular_check.py), seed 551273, compared three indexes on 224 tagged batches, including padding. At 2,048 rows and 128 columns a joint graph with 225,338 edges represents 5,444,540 padded letters. The separate untagged endpoint oracle checked 4,436 small instances. These checks do not measure asymptotic complexity.

**Formal scope.** [Separate](../ExactLength/Separate.lean) and [Prescribed](../ExactLength/Prescribed.lean) import Std. Printed axioms for their path, endpoint, collision, filtering, tail and coordinate lemmas are confined to propext, Quot.sound and Classical.choice. The original coordinate implication assumes the occurrence and branching tests. [Tagged](../ExactLength/Tagged.lean) imports Prescribed. Its fork, row_match and veto results use propext and Quot.sound. Split a document into the initial marker letter and successive payloads each followed by a marker, using empty payloads for adjacent markers. A tag's first digit cannot lie inside another payload away from its start. The next spine letter is fixed at longer matches. Under these local hypotheses the actual EBF predicate is equivalent to a matching marked row and a payload ending exactly at the middle. Guard completeness, instantiation of the digit scheme, graph construction, complexity and OV reductions remain informal. No placeholders found.

## Decisions

| Claim | Mathematics | Time and space | Experiments | Lean | Originality | Importance and action |
| --- | --- | --- | --- | --- | --- | --- |
| Separate all masks | Pass after normalization | Expected $O_d(E\log(N+2))$, now linear workspace for fixed $d$ | Pass | Local | Distinct candidate for independently oriented inputs | High, consolidate |
| Prescribed MAW and EBF | Pass | Expected $O(E\log(N+2)+EB)$, $O(EB)$ words | Pass | Local | Membership predicate known, compressed overlay appears distinct | High, retain |
| Selected EBF | Pass | Expected $O(E\log(N+2)+q+E\min(q,\sigma))$, corresponding linear plus scan workspace | Pass | Local | Direct application of paths and naming | Useful upper comparison |
| Balanced OV barrier | Conditional pass | Actual linear-size graphs, optimized build repaired | Pass after repair | Conditional core | Explicit MAW precedent differs | Keep as simpler proof |
| Polynomial scales | Conditional pass | Excludes deterministic saving in exponent $1+\rho$ at specified scales | Tagged and endpoint tests pass | Actual local veto | No equivalent found in preliminary searches | Strongest lower statement, revise for submission |

The additional search covered extended special factors, compact graph construction under expansion, alphabet size, Orthogonal Vectors and conditional hardness. The main open priority question concerns compressed collections under related terminology. Check the full SPIRE chapter and the announced grammar work before submitting. The empirical and Lean results cannot settle that question. [Next queue](queue.md).
