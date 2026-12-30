# Dynamic BBWT evidence and priority review

31 December 2026 · [Proof and dependency report](dynamic-bbwt.md) · [Scan repair](marks.md) · [New run lower bound](../BBWT/notes/probes.md)

## Reproduction

Run in a checkout containing the audit, with Python 3.11.12 and Lean 4.19.0 (6caaee842e94) on PATH. The frozen files were built without project build artifacts. Each imports only Std.

```sh
set -eu
rev=8b4ed35e61150421ddb1f35dd9f5d742b9e74452
scratch=$(mktemp -d)
git archive "$rev" BBWT lean-toolchain | tar -x -C "$scratch"
(
  cd "$scratch"
  for f in DequeIndex Switch CutIndex Tradeoff
  do
    lean -t0 -DwarningAsError=true "BBWT/notes/$f.lean"
  done
  for f in deque switch tradeoff
  do
    python3 -B "BBWT/notes/${f}_check.py" --extended
  done
  for f in cut cut_index fragment_sa
  do
    python3 -B "BBWT/notes/${f}_check.py"
  done
)
lean -t0 -DwarningAsError=true Audit2026/Probe.lean
python3 -B Audit2026/probe_check.py --extended
python3 -B Audit2026/excess_check.py
python3 -B Audit2026/marks_check.py
sh check.sh
```

All passed. Frozen drivers, with their own counters, reproduced the following.

| Driver | Observation | Limitation |
| --- | --- | --- |
| Deque | 8,846 views, 32,182 positions, 10,280 history views | Python dictionaries, allocation, coordinates and resizing do not implement deterministic packed RAM costs |
| Switch and cut extremum | 5,090 matrix-vector cases, 14,644 probes, 2,239 neighbor inspections, 620 independent outputs, 52,142 cuts with 1,658 double cases | Explicit transforms and interval enumeration |
| Cut index | 16,601 anchors and slots, 62,148 continuations and 192 updates | Ordinary suffix backend rebuilds |
| Fragment SA | 3,159 intervals, 7,347 slots, 108 updates | Rebuild model |
| Tradeoff | 3,075 instances, 85,937 cuts and slots, 8,187 extras, 150,000 additional periodic probes | Scans presorted records, explicit survival, dense minimizers. No fast updates or range trees |

### Independent tests

* [Probe oracle](probe_check.py) repeatedly peels the smallest finite suffix. It expands rotations to twice the longest period and sorts by expansion and source. No project routines participate in the oracle. On all matrices and vectors for dimensions $(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(4,1)$, 186 matrices gave 972 vector cases, **5,192 subset tests** and 2,196 adjacent differences per window mode. Seed 3112 added 24 larger matrices, including constant matrices, 72 vectors, 144 masks and 273 differences per mode, length up to 2,504. Tested restoration after each subset, all-on to all-off transitions, removing padding, and equality of suffix and fixed-width counts. Equality of scalar counts alone was insufficient, so the oracle also checks the actual slot maps and LF inverses.
* The minimum dimensions expose three mutations. For $A=v=[1]$ removing the second guard copy changes the run increment from 2 to 4. Using the old zero count gives inverse LF slot 12 instead of 20. With $A=[1],v=[0]$ omitting the compulsory padding bit gives change $-1$ instead of 0. A separate preliminary test with the threshold equal to the current root survived. In an off column the subsequent data cell is larger than the query's next comparison cell, so equality need not defeat the reduction. Retain the strict construction for clarity.
* [Progression test](excess_check.py), seed 20161, checked every nonempty binary word through length 12 and 800 random periodic tails. Of 489,577 nested progression starts, 156,253 had at least four starts after the initial factor. No disagreement in the interior. On `aa(ab)^15 aaa(ab)^15 z` with $U=2$, omitting high-exit rejection reports start 2 falsely at suffix 35. On `z^5(cba)^18` with $U=59$ the four residuals at the chosen cut are $1,2,2,2$. Assigning the first to every hit counts 0 instead of 3.
* [Marks and index tests](marks_check.py) checked all binary contexts of length $3\tau-1$ for $\tau=3,4,5$. The corrected level-one rule missed none. The rejected longer-run rule failed 8, 64 and 352 times in 256, 2,048 and 16,384 cases respectively. Seed 231231 compares grid sampling with enumerating every interval on 500 periodic words. Seed 2219 and exhaustive binary words through length 7 plus seven adversarial words give 306 base strings. With order-preserving recoding and different deque histories the oracle checked 5,576 slots against both models, including stable ties. This slower driver is separate from the default suite.

### Lean boundary

The original four files print 23 axiom reports in total. Inspection of imports, statements and proof bodies found no new axioms, placeholders or native evaluation shortcuts. Printed dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. The five additional reports in [Probe.lean](Probe.lean) use only `propext` and `Quot.sound`. No file proves an end-to-end dynamic index.

| File | Checked implication | Unproved input |
| --- | --- | --- |
| DequeIndex | Age and edge gaps, midpoints, contraction and label counts | Completion schedule, factor recovery, coverage of the second search |
| Switch | Symbolic switch mismatch, exit, dot product, access, two local edge identities | Actual parsing and exhaustive classification of marker positions |
| CutIndex | Weighted finite and periodic cuts and selection bracket | Correct ordering, bracketing and candidate enumeration in strings |
| Tradeoff | Low-exit lexicographic comparisons and high rejection, phase arithmetic, excess and selection | Long-run discovery, survivor decomposition, sparse structure, costs |
| Probe | Lexicographic convexity on streams and exclusion of all other keys in a closed guard interval, composition on full output lists, padding | Every marker has one of three prescribed contexts, and sorted changes have the stated trace |

## Primary sources and overlap

Checked 30 December UTC, 31 December locally. Searches used reverse online Lyndon construction, BWTS, Scottified transform, generalized conjugate array, eBWT, dynamic indexing, substring suffix selection, substitution sensitivity, OMv, OuMv, fixed-width run queries and matrix products. Followed the survey to its construction references and checked the online product paper underlying the dynamic suffix lower bound. Negative results are provisional.

* [Bannai, Köppl and Lipták, 8 August 2025, §3.1, Theorem 4](https://drops.dagstuhl.de/storage/01oasics/oasics-vol131-manzinis-festschrift/html/OASIcs.Manzini.2/OASIcs.Manzini.2.html) discuss reverse input without specifying the same resource target. [CPM 2019, Theorems 3 and 22](https://doi.org/10.4230/LIPIcs.CPM.2019.17) index complete factors. [Badkobeh et al., CPM 2022, Theorem 15 and Corollary 16](https://doi.org/10.4230/LIPIcs.CPM.2022.13) give back-to-front Lyndon processing. [Köppl and I, 2 November 2026 v1, Example 3.3](https://arxiv.org/pdf/2611.02969v1#page=4) distinguish intermediate batch outputs. These do not immediately supply online order statistics for all cyclic readings. [bbwt](https://github.com/mmpiatkowski/bbwt) and [cais](https://github.com/davidecenzato/cais) describe static construction.
* [Babenko et al., v4 of 15 May 2015, Theorems 3.19–20 and 3.24–25](https://arxiv.org/pdf/1408.6182v4#page=23) give static interval suffix selection and ranking, and output-sensitive ordinary BWT reporting. See also [Kociumaka's thesis, chapter 8](https://mimuw.edu.pl/~kociumaka/files/phd.pdf#page=77). [Amir et al., Algorithmica, July 2020, §9](https://doi.org/10.1007/s00453-020-00744-0) already address factorization after edits. [Kociumaka, 2016, Lemma 3.3](https://arxiv.org/pdf/1601.08051#page=4) traces earlier factor merging. The new claim combines ordinary **dynamic** local suffix arrays with a finite cut correction and periodic lists. Retrieving the owner alone does not rank its cyclic rows.
* [Henzinger et al., arXiv v1 of 20 November 2015, Theorems 2.2 and 2.7](https://arxiv.org/pdf/1511.06773v1#page=12) supply rectangular OMv and OuMv, including polynomial preprocessing. [Kempa and Kociumaka, 4 January 2022 v1, Theorem 11.3 and Remark 11.4](https://arxiv.org/pdf/2201.01285v1#page=76) copy selected columns and exploit counts for ordinary SA queries. That update can change length. Their Sections 8–10 also supply our dynamic ordinary primitives. The [scan correction](marks.md) concerns their cited version. No separate corrigendum was located. Binary point substitutions, periodic markers and simultaneous scalar isolation are the substantive differences here. Once the isolation lemma holds, the exponent arithmetic is a direct application of prior work.

## Recommendations by result

| Result | Mathematics and resources | Experiment and Lean | Priority, importance and action |
| --- | --- | --- | --- |
| End edits | Retain implicit worst-case statement, including circular case | Model and local schedule lemmas only | Useful, plausibly distinctive combination. Revise scope before submission |
| Switch for single rows | Reduction stands in stated time and error model | Strong small tests, symbolic proof only | High interest paired with tradeoff. Submit together after external review |
| Active blocks | Retain upper bound and joint maximum | Cut enumeration, no general Lean bound | Secondary structural lemma. Narrow quantifier |
| Original scalar run result | Valid but superseded for small update exponents | Neighbor tests and local Lean identities | Keep as a stepping stone |
| Simultaneous probes and windows | Conditional bounds stand in specified models | Independent exhaustive and random checks, conditional Lean isolation | Strongest follow-up. Revise into a separate section of the same paper. No independent invention claim for OuMv |
| Finite interval SA | Polylogarithmic reduction with corrected oracle | Rebuild model, finite counting lemmas | Potentially useful separately. Check dynamic-fragment literature again |
| Square-root periodic queries | Supported, included in full tradeoff | Rebuild model, abstract cuts | Retain as simpler proof |
| Full tradeoff | Defensible on stated RAM with scan correction | No fast backend tested, partial Lean | High potential, largest proof burden. Revise, seek independent implementation |
| Run reporting | Immediate rank search, multiplicative cost | Consequence only | Standard observation. Do not advertise as a faster scalar counter |
