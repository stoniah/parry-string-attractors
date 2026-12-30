# Sensitivity audit evidence · 31 December 2026

[Verdicts and line references](sensitivity.md) · [Frozen source](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452) · [Repair and verification source](https://github.com/stoniah/parry-string-attractors/commit/dae309fdd123b5dad6d3cc5027d2ef5409c4bd59)

## Priority comparison

Checked 30 December UTC. Searches included BW-distance, relative FM-indexes, invariant subsequences, additive sensitivity of BWT runs, multiple edits, PLCP slope events, distinct irreducible LCP values, substring complexity breakpoints, finite factor complexity, bilateral orders, bispecial factors, rank of changes and noncrossing distinct substrings. We checked papers and their references, preprint versions, thesis work and public code. The comparison below concerns the original statements and the later [support and ranked change bounds](../DynamicBWT/spread.md). No negative search proves priority.

| Predecessor | Consequence for the claims |
| --- | --- |
| [Belazzougui et al., SPIRE 2014, pp. 3 and 10](https://arxiv.org/pdf/1404.4814#page=10), [Relative Suffix Trees, 2018](https://doi.org/10.1093/comjnl/bxx108), [relative-fm code](https://github.com/jltsiren/relative-fm) | The distance and the question of controlling it by input differences predate W. Source-order preservation imposes an additional constraint. W concerns the ordinary output LCS only. |
| [Giuliani's thesis, 2023, ch. 4](https://iris.univr.it/bitstream/11562/1105526/1/thesis-SG.pdf#page=52) and [Giuliani et al., June 9, 2025, Props. 32 and 40, pp. 22 and 28](https://arxiv.org/pdf/2404.10426#page=22) | The latter already gives square-root single-edit run increases for both conventions. No priority claim for the one-edit lower bound. |
| [Inenaga, Hexagon version history](https://hexagonmath.org/2612.04353v2), [v1 Dec 19, 2026, Thm. 18](https://hexagonmath.org/pdf/2612.04353v1#page=18), [v2 Dec 22, Thm. 14 p. 16](https://hexagonmath.org/pdf/2612.04353v2#page=16) | A single edit costs $O(\sqrt{n-r}+\log n)$ deletions per side for $r\le n$, logarithmic for $r=n+1$. The [conclusion](https://hexagonmath.org/pdf/2612.04353v2#page=22) discusses multiple edits. Iteration alone yields $O(\min(n,k\sqrt n))$ up to constants. W improves the many-edit unrestricted additive bound, losing the initial-run parameter. Treat this as a Hexagon preprint. The unrelated [arXiv 2612.04353](https://arxiv.org/abs/2612.04353) is Chen and Ren's FLIP. See the [earlier provenance record](priority.md). [Inenaga on LZ77, December 2026](https://arxiv.org/abs/2611.39263) studies a different statistic. |
| [Fischer, Kurpicz and Nalbach, Dec 10, 2026, §3 Eq. (3)](https://arxiv.org/pdf/2610.39482#page=3) and [Kempa and Kociumaka, Thm. 3.9](https://arxiv.org/pdf/1910.10631#page=9) | Two slope events per PLCP interval and a weighted LCP bound imply $\sum_j j|\kappa_j|=O(n\log(2\delta))$ for nonempty input with endpoint corrections. Thus the static upper bound in C and $O(n\log(2n)/s^2)$ for the $s$-th largest change between arbitrary texts are consequences. The latter follows since $s$ nonzero indices weigh at least $s(s+1)/2$. The new sensitivity estimate also depends on $k$. |
| [Fujimaru, Mieno and Inenaga, August 2025, Thm. 1](https://arxiv.org/pdf/2508.16092#page=2) and [Umezaki et al., June 2026, Thm. 18](https://arxiv.org/pdf/2506.22728#page=12) | Minimal unique factors covering a site differ from all factors with every occurrence crossing a cut. The latter paper's intermediate unions give complementary counts for a fixed text. C permits both outside endpoints to vary and returns a compact list of canonical occurrences. |
| [Akagi, Funakoshi and Inenaga, February 2023, proof of Thm. 2](https://arxiv.org/pdf/2107.08615#page=12) | Locality directly gives $O(km)$ per coordinate. Summing that estimate over the band only gives $O(km^2)$. The capped argument in B controls the whole band at once. |

No reviewed source matched the full interpolation, prescribed bands or spread lower bounds. The upper estimate for support follows from B by summation. The substantive new step beyond B is the lower construction producing many affected indices with controlled cancellation.

## Reproduction

Run at a revision containing the audit, with history available. The clean archive prevents later edits from overwriting the original failures. The tests used Python 3.11.12 and Lean 4.19.0 release 6caaee842e94.

```sh
set -eu
d=$(mktemp -d)
git archive 8b4ed35e61150421ddb1f35dd9f5d742b9e74452 BBWT DynamicBWT lean-toolchain | tar -xf - -C "$d"
cp Audit2026/Capped.lean DynamicBWT/Spread.lean "$d/"
(
  cd "$d"
  export LEAN_PATH=.
  lean -t0 -DwarningAsError=true -o BBWT/notes/BWDistance.olean BBWT/notes/BWDistance.lean
  for f in DynamicBWT/Corners.lean DynamicBWT/Batch.lean Capped.lean Spread.lean
  do
    lean -t0 -DwarningAsError=true "$f"
  done
  python3 -B BBWT/notes/bw_distance_check.py
  python3 -B DynamicBWT/corners_check.py --extended
  python3 -B -m DynamicBWT.cut_queries_check
  python3 -B DynamicBWT/batch_check.py --extended
  python3 -B DynamicBWT/bands_check.py
)
python3 -B Audit2026/sensitivity_oracle.py "$d"
python3 -B Audit2026/sensitivity_oracle.py
python3 -B DynamicBWT/batch_check.py --extended
python3 -B DynamicBWT/spread_check.py --extended
sh check.sh
```

**Original tests rerun.** W counted 31,352 upper trials and 3,741 matched edges, nine materialized small lower examples and 36 symbolic checks. C tested static levels through $b=6$, 22,615 joins at 69,149 scales, and 13,948 cut queries. B checked 90,040 scripts, 56 binary pairs, 16 prescribed pairs, 3,045 global and 10,149 prescribed budget checks, and 3,933 bands. The repaired batch driver also passed. Large symbolic parameters and small physical examples serve different purposes.

**[Independent oracle](sensitivity_oracle.py), seed 231231.** Identical totals on frozen and revised code. Binary through length 7, ternary through 5, plus 280 periodic or random cases. Checked 6,862 scripts by literal suffix orders, 8,526 cut queries by occurrence lists, 2,842 joins by literal unions, 180 static coefficients, 16 BW pairs by explicit rotation sorting and LCS, and eight split orders and paddings. Trace counts included 20 anchor-dropping choices, 1,303 trimming choices, 26 deep-only repairs and 12,794 retaggings. Three mutations caused incorrect output. Left instead of right bisection fails after adjacent skipped ranks 1 and 2. Dropping gap depths fails on building `aba` from empty. Removing old deep candidates fails on `baa` to `baaa` at thresholds 1 and 2. These checks do not measure a sublinear backend.

**[Spread verifier](../DynamicBWT/spread_check.py), seed 3137.** Checked its independent gap-tuple counter against literal factor sets in 2,046 tests, then exercised actual sparse binary words and 25,398 parameter choices. Lengths count all letters including implicit zeros. At $n=2^{26}$ two edits changed 60 of 64 sampled coefficients with net loss 60. At $n=2^{31}$ the 32-edit example changed 118 of 128 sampled coefficients with net loss 930. Both observations held for substitutions, deletions, moves and joins. The checker enumerates all possible gap tuples within the length cap and counts zero flanks exactly. These are counts at selected depths, without a claim about all other indices. A smaller-alphabet-digit stress case $h=8,d=3,q=192$ outside the proof's $h\ge32$ regime had eight gains, demonstrating why summing just the negative terms is unsafe.

**Lean scope.** The original files import Std. W proves a weighted binomial charge, edge-list aggregation and a potential budget given its per-depth hypothesis. C proves arithmetic for collisions, periodic shifts, widths and differences. B proves helper matching, digit arithmetic, the interior sum and local alignment bounds. [Capped.lean](Capped.lean) imports W and derives the capped product inequality assuming disjoint masses and at least one small child. [Spread.lean](../DynamicBWT/Spread.lean) imports Std and proves the signs from quantified helper extension pairs and the residue exclusion. All five built cleanly. Printed axioms were subsets of `propext`, `Classical.choice` and `Quot.sound`. No placeholders were used. The occurrence model, physical localization, cap from periodicity, data structures and asymptotic statements remain hand proofs.
