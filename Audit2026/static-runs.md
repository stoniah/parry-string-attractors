# Audit of static run counting and matrix products

31 December 2026 · [Frozen notes](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes) · [Subsequent extensions](https://github.com/stoniah/parry-string-attractors/commit/dfea650381ee85790c58ef4d4ad289b6a5498796) · [Priority assessment](static-priority.md)

**Verdict.** Retain the three original hand proofs with two implementation qualifications. The strongest new candidate is [algebraic preprocessing](../BBWT/notes/algebra-grid.md). It lowers the construction exponent from 1.5 to about 1.4518 using Strassen, and to $(13-\sqrt7)/8+\epsilon$ using a recent external rectangular theorem, while keeping near-linear words and square-root times polylogarithmic queries. The [single-query construction](../BBWT/notes/one-query.md) improves the number of calls in the reverse direction, without changing its conditional exponent. Both are research drafts.

## Initial independent passes

* **Statements first.** The blind reviewer independently proposed reverse order on the two sides so one adjacency per coordinate sees the selected pair. Off-target suffix interference was unresolved. On the index side, sampling endpoint pairs and correcting through a common subsequence looked plausible. The risks were clipping, dense changes and retaining every sampled permutation. After reading, this reviewer accepted all three and proposed a single-count encoding and direct run selection.
* **Line review.** No fatal mathematical error found. Flagged unbounded batch addressing, the Python sentinel collision and the possibility of improving the rounding constant. The given constant is safe.
* **Sources.** Earlier reporting implies sentinel access directly. Range mode and entropy already use two endpoints to encode matrix indices. The distinguishing claims involve binary transforms and independence from the number of output runs.
* **New proofs.** Separate reviewers challenged the pivot and gap grid, the sparse rectangular implementation and the single-count encoding. The grid review required suppressing artificial endpoint toggles and distinguishing tied source events. The rectangular review required packing by nonzeros as well as width. The encoding review required a leading one on the unique anchor and variable block lengths. These details are in the new proofs.

## Dependencies at the frozen revision

All queries use the substring's own transform. Count linear equal-letter runs, including the terminal where present. Write $L=\log_2(2N)$ in one length-$N$ window.

| File and lines | Claim and check |
| --- | --- |
| [substring-runs.md](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes/substring-runs.md) 29–37 | [Lifetime lemma](rotations.md) bounds stored length and deferred copies. Splitting raw lifetimes gives one record per eligible position per cut. Sample the destination of every overflow and reset. The crossing step pays even if arbitrarily large. Steps between the preceding sample and query cost at most the budget. |
| 39–51 | For each sample insert in source order but aggregate in catalog order. Full raw cycle plus active stored cycles gives at most $2N$ rows. Restriction then median loses at most a factor two against the best constant label per context. The [shared predictor](README.md) applies to completed cycles. Canonical lifetime nodes and prefix root path copies give $O(NL^3)$ words with rank and selection in $O(L^2)$. |
| 53–80 | Delete fringes, exceptions, touched sites, first and last context boundaries. [Clipping](rotations.md) gives logarithmically many additional power groups. Surviving contexts and predecessors agree, so the residual letters agree even if source order changes. For tied strict ranks use the number of strictly earlier marked keys, placing all copies before tied survivors. Distinct gaps replace distinct edges. Add the first run separately for an empty residual. |
| 82–100 | BBWT needs fresh strict ranks via the substring index. Circular rank uses one interval. For sentinel rank only shorter suffixes can change sides at truncation. Match within doubling bands and trim the raw and truncated progressions independently. The inserted sentinel row is first. Per sample $O(NL)$ with $O(1+NL/B)$ starts. Geometric window sizes yield $O(n^{3/2}\log^2(2n))$ time and $O(n\log^4(2n))$ words. A batch costs $O(nL^3+n\sqrt qL^4+q\sqrt nL^5)$ in one full window. For arbitrary $q$ stream after the saturated size is known or assume polynomially many addressable items. |
| [output-runs.md](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes/output-runs.md) 43–62 | Align by visible survivor count. Include full costs only for gaps strictly before that count. At most one partial new block remains, with no outgoing edge. The formula $1+F(y)-F(x+1)$ excludes the incoming edge at $x$. Empty ranges return zero. |
| 64–82 | Global possible label intervals use all stored cycles, costing $O(NL^2/(D+1))$. Local exceptions use only currently active cycles, costing $O(NL/(D+1))$. Rank differences and selection find them without scanning dense buckets. |
| 84–125 | Local grids on $K$ entries use ordinal prefixes, so simultaneous events can split. A deletion updates two incident edges and their replacement. Fewer than $2\lceil\sqrt K\rceil$ entries need rechecking. Subtract earlier additions from the true rank to find the common gap. Sum square roots geometrically over a prefix cover. With $p$ calls, at most $\min(p,2^j)$ complete nodes per depth need correction. Private caches are charged separately. This proves the claimed $O(n^{3/2}\log^{3/2}(2n))$ build time and the opening and repeated-query bounds. |
| 127–143 | Under monotone right endpoints each record is active over one interval, hence two path-copy events suffice. Width $w$ costs $O(nL_w^3)$ build and $O(nL_w^2)$ words. Trimming costs an extra $O((w-m)L_w)$ to open. Polylogarithmic calls apply after opening. |
| [run-product.md](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes/run-product.md) 21–67 | The four guards guarantee the two sides at every coordinate. Maximal bounded zero stretches of lengths 4, 6 and 8 isolate tags, anchors and headers. Increasing complete header IDs make every interval Lyndon. Suffix order agrees with rotations. Sentinel mode replaces the initial two ones by one, terminal, one, adding two runs. The complement changes the middle edge by ±1 and each coordinate bridge by +1, hence $2qE-1$. |
| 69–87 | Remove the anchor and eight preceding offsets. The 31 prefix groups cannot nest because the anchor is unique in a tag. Both one-bit groups emit both sides in order. All longer tags determine their predecessor. A surviving suffix reaching a changed bit must already agree through the left marker and the two determining bits. No surviving label changes. This proves ordered residual equality and the numerator error bound 93. |
| 89–107 | At 64 copies, $93+2(17)<128$. Exact decoding instead cancels all internal gap changes. Truncation at one header plus two records sees a full unique identifier or a true end. Only the last block changes on clipping. Summaries join by endpoints within the claimed soft-linear input plus quadratic output time. A clipped-output anchor alone also suffices by subtracting same-side Hamming distances. |
| 109–131 | Splitting the common dimension at $h=\lceil k^\gamma\rceil$ gives $\beta<u$ and $P<2-u$ with $u=\gamma/(1+\gamma)\le1/2$. For additive $O(N^\delta)$ error replace both exponents by their ratios to $1-\delta$, choose repetition with positive slack, and sum integer products before taking support. These are sufficient conditions for a faster BMM algorithm. A lower bound requires the deterministic combinatorial conjecture and closure of the composition. It charges opening, excludes no purely algebraic method and says nothing direct about fixed width. |

## Defects, extensions and remaining risks

1. **The main dependency risk** is exact row ranking and clipping. A failure there propagates to all three counting indexes including the algebraic one. The binary product reductions use only literal transforms. The algebraic implementation and proofs are independent of the dynamic suffix oracle corrected in [the previous audit](marks.md).
2. **Sentinel collision.** On frozen Python, `RunIndex([None], 'sentinel').count(0,1)` returns 1 instead of 2. So do `OutputIndex` and `SlidingIndex` at width one after opening. The terminal must be distinct. The corrected implementations reject this input. Ordinary character strings were unaffected.
3. **Optimal exponent.** The rectangular result depends on [Theorem 1.2 of the 21 October preprint](https://arxiv.org/pdf/2610.30054v1#page=2) and the [streamed evaluation argument](../BBWT/notes/algebra-grid.md#6-rectangular-refinement). An independent implementation with an efficient rectangular identity would test feasibility. The square proof and its code need neither assumption.
4. **Further simplifications.** In the original binary proof inserting equal-ended groups contributes a boundary term in $[0,2]$, unequal-ended groups in $[-1,1]$, by checking the two possible external bits and missing endpoints. Two groups have unequal ends in version zero and three in version one. Thus $|F_1-F_0|\le63$ and even 32 copies suffice for exact answers. The original 64-copy Lean statement stays separate. Increasing the original sampling budget to $\lceil\sqrt N L\rceil$ saves a logarithm in preprocessing at the same asymptotic query cost.

**Direct selection candidate.** For base prefix length $k$, let $j_A$ count old insertions in it, $s=k-j_A$, and $a,b$ count old and new insertions in gaps strictly below $s$. Evaluate the target prefix through survivor $s$ by subtracting the partial old tail from $F_U(k)$, then subtracting full old and adding full new costs at $a,b$. This monotone quantity permits one descent on base summaries, keeping the skipped prefix. At a jump, search the new gap's partial costs and then its right survivor. Check the trailing gap separately. The geometric sum gives the same cost as counting. For sliding views split at the union of edited gaps into singleton insertions and untouched base intervals. Precompute target run prefixes at their boundaries while opening. Binary search the first qualifying piece, then perform at most one base run descent after adjusting the count by the piece's first run. This would give $O(\log w)$ selection. The scripts test these identities. The production paths still use binary search on prefixes.

## Reproduction and formal scope

Python 3.11.12 and Lean 4.19.0 (6caaee842e94). Run from the checkout containing this audit.

```sh
set -eu
d=$(mktemp -d)
git archive 8b4ed35e61150421ddb1f35dd9f5d742b9e74452 BBWT lean-toolchain | tar -xf - -C "$d"
(
  cd "$d"
  export LEAN_PATH="$PWD"
  lean -t0 -DwarningAsError=true -o BBWT/notes/SubstringRuns.olean BBWT/notes/SubstringRuns.lean
  lean -t0 -DwarningAsError=true BBWT/notes/OutputRuns.lean
  lean -t0 -DwarningAsError=true BBWT/notes/RunProduct.lean
  python3 -B BBWT/notes/substring_runs_check.py --extended
  python3 -B BBWT/notes/output_runs_check.py --extended
  python3 -B BBWT/notes/run_product_check.py --extended
)
lean -t0 -DwarningAsError=true Audit2026/Gaps.lean
python3 -B Audit2026/grid_check.py --extended
python3 -B Audit2026/rectangular_check.py
python3 -B Audit2026/one_query.py
python3 -B Audit2026/direct_select.py
python3 -B Audit2026/single_check.py
sh check.sh
```

Lean's first isolated output build needed the local `SubstringRuns.olean`. The explicit order above resolved it. Other imports are Std. The 13 original and two new printed axiom reports use only subsets of `propext`, `Quot.sound` and `Classical.choice`. No placeholders or project axioms found.

| Result | Evidence | Originality, importance and recommendation |
| --- | --- | --- |
| Whole and batch upper | Seed 230179. 19,493 intervals per transform, 349,524 insertion masks. Lean verifies transfer, charge, boundary and window arithmetic | Retain batch result and use the newer index for online bounds |
| Output and sliding | Seed 839697. 227,894 ranges per index and 8,442 structured views. Lean verifies prefix transfer, clipping, touched ordinals and path threshold | Plausible output-independent contribution. Prior sentinel access is immediate. Revise scope |
| Binary two-count reduction | Seed 486257. 1,040 exhaustive or capped entries, 324 seeded, 60 amplified. Lean verifies abstract column, noise and rounding identities | High interest alongside the algebraic upper bound. Keep conditional |
| Single count | Seed 827136. 17,701 intervals. Omitting the repeated private coordinate fails already for one all-zero row and column of length three. No Lean encoding | Constant-factor improvement, present as a refinement. Check fast summary implementation separately |
| Algebraic index | Seed 126031. 42,824 independent grid cells, 227,894 exhaustive ranges plus 70,022 structured and random ranges. Forced matrix batches, signed products and true sampled tables checked. Lean proves the gap bijection | Highest interest. New reduction appears plausible. Weighted biclique products are known. Seek external review |
| Rectangular specialization | Seed 31120. 28 signed sparse products with a small scaled rectangular identity, 22 decoder sign mutations detected. No fast-exponent identity tested or formalized | Retain analytic bound alongside elementary fallback. Avoid practical performance claims |

None of these Lean files connects the entire binary encoding or data structure to the final asymptotic statement. The [source comparison](static-priority.md) and [algebraic references](../BBWT/notes/algebra-grid.md#8-provenance-and-checks) distinguish prior tools from the proposed reductions.
