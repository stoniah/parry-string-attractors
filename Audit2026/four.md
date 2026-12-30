# Directed BBWT with four exceptions and the gap code

31 December 2026. [Frozen version](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452) · [later corrections, checks and new results](https://github.com/stoniah/parry-string-attractors/commit/3350c6269eed994f2fb5da752b4f4e87e264bf94). One call is a forward BBWT. Rotations cost zero. Each exception occurs once. Rank $u$ counts the exceptions below the repeated letter $p$ of multiplicity $k$.

**Correction.** The original [README line 30](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/README.md#L30) and [research table line 29](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/RESEARCH.md#L29) omit $q\ge3$. At $q=2,k=8,p$ largest the nine classes each reach all nine in one call. At $q=1,k=5$ diameter is zero. [Reproduction](four_scope.py) tries every nonincreasing Lyndon decomposition and expands periodic rows to a common multiple for all 96 cuts. The precise theorem already had the right restriction.

## Initial independent assessments

* **Statement first.** A reviewer derived record minima and a round-robin deletion code for the two sides from the model. The number twelve needed separate evidence. A boundary case of the collision construction suggested a larger family. A subsequent hand argument gave two routes for rank four, leaving a finite connection to prove.
* **Proof first.** A second reviewer accepted the original mathematics conditional on the computations. The literal two shifts modulo the length were missing from the Lean injectivity check. A visited set also obscured the deterministic implementation bound. This review found the public scope error.
* **Sources first.** A third reviewer separated earlier reachability and permutation coding from the proposed distance and row arguments. No matching earlier quantitative theorem surfaced. Details below.
* **New proofs.** Separate reviewers challenged the extended schedules, the two hand routes and the finite connection. The latter was independently reimplemented. These were independent model runs. External review remains desirable.

## Dependency and verdict table

Frozen line numbers refer to [collisions.md](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes/collisions.md) (C) and [exception-code.md](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes/exception-code.md) (G). Call counts are graph distances. No fast path construction is inferred.

| Result | Mathematical check and dependencies | Cost and evidence | Lean | Originality, importance and action |
| --- | --- | --- | --- | --- |
| C7–29, one pair at $(23,1)$ | Pass. Five.lean 133–182 uses two forward constructors, a split up to rotation and inverse witnesses checked by forward application. The closed two-step sets of sizes 742 and 630 are disjoint. The displayed shifts give five. | Explicit finite search and expanded row replay agree. | Both directions proved with native evaluation. | Distinct from reachability. Retain as a sharp obstruction. |
| C31–45, diameters through 35 | Pass as finite computation. four_distinct.cpp 16–47 spells the inverse via stable occurrence ranks and prepends cycles in minimum order. Lines 49–103 include self loops and all rotations. Fresh bit layers propagate closed reachability. | Full table reproduced. Costs below. | Only the witness. | The isolated spike is interesting evidence. Avoid extrapolation. |
| C47–101, $q\ge3$, maximum $p$ | Pass. The cycle $1,q,2$ gives the final factor. Appending a run preserves its minimum. Positive compositions yield disjoint pairs, with matching shifted full rows. Counting shorter walks separately is safe. | Counting proof. 45,864 pairs and 294 estimates in original tests. | Local ranks, triple codes and threshold. [Added actual shifts](RawCuts.lean). | Beats elementary volume by one call. Revise summaries. [Including boundaries](../BBWT/notes/collisions.md#extension-including-the-boundary-cuts) improves the loss to $\binom{k+1}2$ and threshold to $q^2+1$ by hand. |
| G11–61, two codes | Pass. High starts compare by decreasing run then label. Low records take the terminal run. Each depth has one row per surviving label. Reflect only the lows. Adjacent positions yield the digit equation. Division and selection undo it, cycles in reverse discovery order restore the singleton gap. | $O(1+q\log(q+1))$ operations and $O(1+q)$ words including validation and sorting. Requires unit-cost count arithmetic and division. Replaced the visited hash set by a dense array. | GapCode.lean 10–53 verifies local identities and feasibility only. | Established digits. The BBWT correspondence and compressed inverse are worth presenting. |
| G65–86, interior twelve and restricted isolation | Pass conditional on the integer-set proof detailed below. | All slices rerun. No uniform runtime estimate for the solver. | No symbolic coverage formalization. | Strong quantitative result. Seek a portable certificate before submission. |
| [New rank four](../BBWT/notes/maximum.md) | Hand reduction to three small gaps, two padding-preserving edge rules, then backwards construction from target. No inverse edge is charged as forward. | $1338+7+4+4=1353$. Two finite graph implementations agree. | Informal plus finite checks. | High interest as a uniform bound. Revise and tighten. Smallest rank remains unresolved. |

## Computational objections

For $n=k+4$, $V=(k+1)(k+2)(k+3)$ the original table builds $Vn$ inverses, each up to quadratic work including prepends, assuming ordinary hash lookup costs. Four passes over each batch of 1024 use $O(64\lceil V/1024\rceil V(n+1))$ word operations plus diagnostics and $O(Vn+32V)$ words. All 175 rows had the expected vertex count. Of 74,247,977,520 ordered pairs across cases, 22,614,606,656 missed radius three. Every $k>1$ case had a miss. Only the displayed pair missed four. Direct forward checks through 11 supply the radius-two misses at one.

The main risk in G is a wrong translation of the unbounded relation. In isolated.py 15–81 zero and unit samples suffice because fixing the orders fixes record minima, predecessors and affine run differences. [A second builder](four_maps.py) instead quantifies the five input gaps directly. It counts earlier rows using strict inequalities for label ties. It agrees on every one of 180 order-pair relations, including the extreme ranks. Reversing tie admission changes all 36 rank-one relations. Both builders use islpy.

In isolated.py 84–149 each layer uses the preceding set, reverses both the relation and order pair on the incoming side, and preserves total. The 12 ordered zero/one and six unordered zero/zero slices cover $Z$. The rank-three order restriction and the exceptional source exclusion apply only on the incoming side. Subtraction checks the exact leftover, with early exit only for an empty set. Concatenation uses the **same** center at a fixed total, giving $2+4+4+2$. All 36 two-call order tests and 576 four-call slices passed. The finite check compares 1,980 vertices per interior rank through seven. Isolation concerns only the specified source slices and center. A bug in this cover would leave the single witness and maximum-rank method intact.

For the new maximum-rank graph, [independent code](four_bridge.cpp) enumerates linear words with five gaps, emits events depth by depth and ranks vertices combinatorially. It reproduces both required radii on 130,944 marked sources and 24 targets. Expanded tests through $k=12$ covered 10,920 circles and 7,950 crossing cases. Seeds 2775 and 2776 add 500 crossing and 200 complete reduction tests. All 3,696 adversarial labeled reductions decrease the cost. Omitting the compulsory initial $p$ fails on `abcpdp` with cut `dpabcp` and inverse `pacpbd`. Seed 1872 also tests 5,000 arithmetic profiles up to 80 bits. The new paired schedules passed 5,282 cases for $3\le q\le7$, including 655 of each boundary kind. A backwards shift and a swapped stream order were both detected.

## Prior work and remaining objections

The [2026 journal paper, Conjecture 1, Lemma 4 and Theorem 5](https://doi.org/10.1007/s00224-025-10235-w) and [associated code](https://github.com/koeppl/bbwtreachability) concern reachability and special contents. [Shen, 26 November 2026, Theorems 3 and 4](https://github.com/huberyshen1/bbwt-reachability/blob/1ce64b75276779de5cc824f6cdb5d9a98160c55e/en/manuscript.md) covers reachability with singleton interiors. Conditional on his merging rule 4(b), lifting endpoints separately and projecting a path gives twelve also for ordered counts $(2,k,1,1)$ and $(2,1,k,1)$. [Zheng, 12 December 2026, Theorems 1–2, pp. 1–2](https://doi.org/10.5281/zenodo.25117531) gives forward reachability and quantitative two-way paths. Reachability alone yields at most the number of classes minus one. The degree estimate gives $q-1$ asymptotically before the collision correction.

Compare [RLE factorization, 2014, Lemma 10](https://arxiv.org/pdf/1405.4892#page=8), [LF cycles, Definition 1](https://doi.org/10.4230/OASIcs.Manzini.2), [Vajnovszki, Proposition 2](https://arxiv.org/pdf/1203.3964#page=6) and [Gessel on Stanley's partition theory, pp. 2–3](https://arxiv.org/pdf/1506.03508#page=2). Stable orders with forced drops at descents and the digit transformation already exist. Searches included iterated BBWT, Parikh classes, Gessel–Reutenauer, weighted cycles, Foata and McMahon codes, RLE and compressed inverses. Priority remains open.

**Direct corollary.** For fixed positive $q$, rank and radius, the count of missed ordered pairs is eventually quasi-polynomial in $k$ by [Woods, Theorems 1.5 and 1.10](https://arxiv.org/pdf/1211.0020#page=2). Anchor at a unique exception. Affine pieces, merged boundary gaps, bounded composition and relative complement are Presburger-definable. Quantify paths and count endpoints only. With a uniform diameter bound the finitely many threshold tests are ultimately periodic, hence so is the diameter. This supplies no explicit cutoff for the spike at 23.

**Ranked issues.** First, a certificate independent of the integer-set engine would settle the main trust concern. Second, shrink the finite maximum-rank graph or formalize its padding invariant. Third, resolve priority beyond the indexed material. The smallest rank requires a separate proof.

## Reproduction

Use an empty archive checkout of the frozen revision for the original checks, then the linked later revision for Audit2026. Python 3.11.12, islpy 2026.2.2, Apple Clang 21.0.0, Lean 4.19.0. No proof placeholders were required. Five uses `Lean.ofReduceBool` in addition to the usual propositional extensionality, choice and quotient soundness. The arithmetic results and new RawCuts proof use subsets of the latter three.

~~~sh
lake build BBWT
mkdir -p .lake/build/lib/lean/BBWT/notes
for f in Descent Five Collisions GapCode; do
  lake env lean -t0 -DwarningAsError=true -o .lake/build/lib/lean/BBWT/notes/$f.olean BBWT/notes/$f.lean
done
python3 -B BBWT/notes/exception_check.py --extended
python3 -B BBWT/notes/collisions.py --extended
python3 -B BBWT/notes/four_cross.py --through 11
python3 -B BBWT/notes/isolated.py
c++ -O3 -std=c++17 BBWT/notes/four_distinct.cpp -o .lake/build/four-distinct
.lake/build/four-distinct $(seq 1 35)
# Later revision
sh check.sh
for f in maps scope pairs routes drop; do python3 -B Audit2026/four_$f.py; done
for f in BBWT/notes/bridge Audit2026/four_bridge; do
  c++ -O3 -std=c++17 $f.cpp -o .lake/build/bridge && .lake/build/bridge
done
~~~
