# Two and three exceptions · 31 December 2026

[Frozen notes and programs](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes) · [Subsequent parity result, corrections and tests](https://github.com/stoniah/parry-string-attractors/commit/1217001e2526a1e2dcc84e0383c2edfa7dadf46b)

**Recommendation.** Keep the sharp directed diameter as a computer-assisted theorem and lead with the new [parity law](../BBWT/notes/parity.md). The latter gives both paths and lower bounds on a positive proportion of ordered pairs by elementary inequalities. The strongest unresolved objection to the full diameter formula is trust in the all-length upper-bound computation. An independently checkable cover certificate would settle that objection.

## Model and initial assessments

A paid step is one forward BBWT. Rotations at all positions are free. Diameter takes the maximum of shortest directed distances between rotation classes of one multiset. The parameter $k\ge1$ counts copies of $p$. All other occurrences are called exceptions, including repetitions.

* The blind reviewer derived the two-exception answers by merging the row lists, recovered the affine rank argument and independently found the first four-call misses at 21 and 22 with a drop to three at 23 and 24. This assessment preceded reading the drafts. The later signed-cut derivation supplied a hand check of the old infinite obstruction.
* The proof reviewer accepted the gap lemma, alias closure, residual operations and quantifiers conditional on exact integer-set computations. The reviewer asked for explicit qualification of the maximum across alphabets.
* The source reviewer first considered the least bulk letter, then expanded to all ranks. The mixed two-exception case follows from Shen's inverse formulas. The factor-boundary observation in the three-exception proof is already published.
* A fresh reviewer challenged the new larger family independently, checked the arithmetic relation against literal cuts, then verified the odd-parity path as well. An exploratory alternate path had a left versus right shift error. The published table specifies the linear input instead. All assessments are by model instances with coordinator review.

## Dependency and failure analysis

Line numbers refer to the frozen files above. Put $C=(k+1)(k+2)/2$.

| Claim and dependency | Check and verdict |
| --- | --- |
| `two-exceptions.md` 5–39 | For $x<y$ the gap identifies the class. In the $x<y<p$ case the $X_s$ ranks are $1+i+\min(i+1,s+1)$ for $x$ and $1+s+\min(s,i+1)$ for $y$. Interchange the lists and predecessor labels for the other cut. The four intervals cover all gaps, including zero and the wrap. Diameter one. |
| Same, 41–78 | For $p<x<y$ the equality case merges only in the order starting with $x$. Every source reaches an endpoint that covers all classes including itself. Gap one misses zero when $k\ge3$. For $x<p<y$ the one-step set is $[i,k]\cup\{k-i\}$. For equal exceptions identify reflected gaps and compare the continuation at tied run lengths, with identical factors at equality. The diameter is zero only for equal letters at $k=1$. The table survives. |
| `three-exceptions.md` 13–51 | A run cut internally by factor boundaries consists entirely of singleton factors. Otherwise it stays intact. A Lyndon factor with exceptions cannot start and end with the bulk letter. Whole-run comparisons persist under spacing changes, and suffixes inside a run lose to its start when this case matters. A full row receives contributions from shorter, equal and longer offsets. Weak order including zero fixes all comparisons and makes the counts affine, including $G_f=0$. Hence origin and unit samples suffice. |
| `three.py` 20–125 | Four cut gaps have 149 nonzero weak orders relative to zero. The first and last gaps are summed only on the source circle. Each joint source and target uses the same spacing variables. All source aliases are included and cyclic target aliases restored for constant triples. No other length-three order has rotational symmetry. Reversing this relation gives preimages for forward paths. |
| `three.py` 133–264, `three-exceptions.md` 53–115 | Covering by fewer pieces enlarges the residual, so verified emptiness suffices. The early proof uses $3+3$ or a step to a zero gap followed by $3+2$. For the three-call lower bound the stable positions of $b^t cdab^s$ are $t+3,1,\ldots,t,t+4,\ldots,k+3,t+1,t+2$. Parity of $s$ gives the two incoming families. Zero initial gap with prefix $ac$ requires all $k$ letters between $c,d$, impossible in the outgoing set. Small $k=2$ checked directly. |
| `four_steps.py` 32–147, `four-steps.md` 68–106 | A center has one class at a fixed total when present. The extra center for `bbc` is restricted to $k\ge14$. Subtracting a covered rectangle as two overlapping products is sound. Projected totals can discard a product only when disjoint. The boundary route costs one extra call. The $k\ge42$ obstruction uses complete sets without omission on either side. The parity theorem now supplies a second proof independent of all projections. |
| `sharp.py` 21 onward, `sharp.md` 27–58 | Each target has a set of missed centers. Inclusion intersects the target region with the miss set. Exclusion keeps the entire region, which is safe since only simultaneous misses are required. If the region is a subset of the miss set, excluding the center cannot be maximal. A previously realized superset also permits pruning. Complement each maximal set. Every target is reachable from every center of at least one group. Every source must reach some center **in each group**. The preserved total fixes the same center. The 3, 26 and 14 groups passed both symbolic runs. |
| `four_finite.py`, `sharp_finite.py`, `obstruction_smt.py` | Whole-word normalization includes periodic words. Closed bitsets track at-most radii. The separate integer solver finds a path for the specified pair at 41 and no path for any $k\ge42$. The control at 41 is for that pair alone. It does not bound diameter by three there. |

A failed affine lemma would invalidate all the old unbounded symbolic checks, including the solver check. It would leave the literal graphs, the two-exception proof and the signed-cut parity proof intact. A failed upper-bound cover alone would leave the established lower bounds intact.

## Reproduction

The first group ran on a fresh archive of the frozen revision. Run the second group from the revised project root. Python 3.11.12, islpy 2026.2.2, z3-solver 4.15.4, Lean 4.19.0. Assertions enabled.

```sh
(
  cd BBWT/notes
  python3 -B two_exceptions.py 40
  python3 -B check_affine.py
  python3 -B three_lower.py
  python3 -B three.py --check 12
  python3 -B four_finite.py
  python3 -B sharp_finite.py
  python3 -B four_steps.py
  python3 -B sharp.py --check 23
  python3 -B four_steps.py --reference
  python3 -B sharp.py --reference
  python3 -B obstruction_smt.py
)
python3 -B Audit2026/sparse_graph.py
python3 -B Audit2026/sparse_maps.py
python3 -B Audit2026/sparse_groups.py
python3 -B BBWT/notes/diameter_check.py
lake env lean -t0 -DwarningAsError=true BBWT/notes/Sparse.lean
```

* Two exceptions through 40 gave 123,400 labelled cuts and 83,820 pairs. Three through 12 gave 87,312 labelled cuts and 592,656 pairs. The early seeded rank tests gave 5,400 checks. The independent [graph](sparse_graph.py) reproduced all twelve diameter rows through 24, with 901,032 literal cuts and 13,169,952 ordered pairs. For constant triples there are $A=(C+2[3\mid k])/3$ classes by cyclic orbit counting. The twelve types give $2A^2+22C^2$ pairs per total. For $a b^k c d$ alone the direct check through 44 covers 41,160,152 pairs. The first unique miss at 21 is $+(8,6,7)$ to $+(0,8,13)$.
* The independent [rank calculation](sparse_maps.py) merges ascending Lyndon pairs and uses common-period comparisons and affine rank vectors. All 6,556 cells matched both samplers, 23,760 origin and unit evaluations per transform. Ignoring equal-row order, singleton contributions or the zero-offset term changed 200, 3,844 or 3,852 cells respectively. The 24 raw transition maps agreed as sets of integer sextuples before target saturation. Both relation checks depend on isl.
* The [group test](sparse_groups.py) exhausts 65,536 four-by-four incidence matrices and samples 5,000 more with 17 centers, seed 601421. Skipping the exclusion branch when inclusion was possible broke 27,380 exhaustive cases.
* The [signed-cut test](../BBWT/notes/diameter_check.py) compared all 63,756 cuts and 1,027,180 membership queries through 20, including zero bulk. Omitting the high-letter tie adjustment changed 30,932 cuts. It also checked 80 random states with seed 22137 and both parities at eight totals through 101. At 96 it found all 80 predicted four-call pairs and 130 three-call pairs in the tested region.
* The new [Lean file](../BBWT/notes/Sparse.lean) built independently against Std. The separation, short paths and parameter bounds use only propext, classical choice and quotient soundness. There are no placeholders. The six cut translations, counting, global covers and all original sparse diameter claims remain outside that formalization.

A finite three-exception graph has $\Theta(k^2)$ vertices and $\Theta(k^3)$ cut evaluations. The bitsets alone take $\Theta(k^4)$ bits. A round of unions takes $O(k^3\lceil k^2/W\rceil)$ word operations at word width $W$, apart from graph construction and indexing. A bound on paid calls gives no constant runtime guarantee.


## Priority and significance

* [Badkobeh, Bannai and Köppl, SPIRE 2024](https://arxiv.org/abs/2406.16475) pp. 7–9, [journal extension with I, July 2026](https://doi.org/10.1007/s00224-025-10235-w) pp. 11–14 and the [2025 survey, §5.5](https://doi.org/10.4230/OASIcs.Manzini.2) study reachability. [Shen, November 26 2026, Theorems 3 and 4](https://github.com/huberyshen1/bbwt-reachability/blob/1ce64b75276779de5cc824f6cdb5d9a98160c55e/en/manuscript.md#L171-L275) gives additional singleton cases. With $x<p<y$ and output positions $u,v$ of $x,y$, Shen's inverse formulas already give source gap $i=k-h$ when $u<v$, and $i=n-u$, $h=i+v-1$ otherwise, where $h$ is the output gap. This implies the whole mixed-case diameter. His fixed-source shift experiments use different costs, as does [Köppl's code](https://github.com/koeppl/bbwtreachability/blob/ce33e96fe69ceed21ac400acd17edecbd291d2e9/findlexsmaller.py#L11-L34).
* [Zheng, December 12 2026](https://doi.org/10.5281/zenodo.25117531), Theorem 1 and §7. General reachability already implies polynomial forward diameter for **fixed** $q$. Temporarily distinguish $q$ exceptions, anchor one and count at most $(k+q-1)!/k!$ classes. A shortest path uses no repeated class. The general question varies $q$. The new quantitative issues are uniform constants, exact thresholds and a positive fraction of pairs attaining four.
* [Ghuman, Giaquinta and Tarhio, 2014](https://www.stringology.org/cgi-bin/getfile.cgi?c=-&n=16&t=pdf&y=2014#page=7), §5 pp. 174–175, and [2019 journal, Lemma 9 and Corollary 1](https://doi.org/10.3390/a12060124) already show the run-splitting property. Credit added to the draft. The rank calculation is a further step. Abstract decidability at fixed budget is also weaker than an explicit cover. Compare [Schweikardt, Corollary 5.10](https://arxiv.org/pdf/cs/0211022#page=25) for unary counting and [Ginsburg and Spanier, Theorem 1.3](https://www.csa.iisc.ac.in/~deepakd/atc-common/ginsburg-spanier-PJM-1966.pdf#page=4) for semilinearity.
* Search terms included BBWT, Scottified transform, Parikh vector, Schreier graph, rotations, parity, directed diameter, run-length Lyndon factorization and powers. Reviewed primary texts, public repositories, earlier OpenAlex and DataCite citation results and the [Stuttgart thesis](https://doi.org/10.18419/opus-2718) on BWTP. No matching four-call maximum or parity result found. Recent unindexed manuscripts and alternative terminology remain limitations.

| Result | Mathematical and resource verdict | Experimental and Lean status | Recommendation |
| --- | --- | --- | --- |
| Two exceptions | Exact hand argument, elementary cut choices | Direct tests, informal | Include as setup. Mixed case follows from Shen. |
| Six and five calls | Valid conditional on symbolic checks. Superseded by four | Reproduced, informal | Keep as history. The elementary three-call lower bound remains useful. |
| Sharp maximum over twelve types | Exact with trusted integer sets. Constant paid calls | Both engines for sample generation and independent maps, no formal cover | Revise with a small independent upper-bound certificate. High interest within this restricted family. |
| Parity and positive density | Hand proof, three or four explicit cuts. Elementary sum counts distinct pairs | Arithmetic checked in Lean, word translation tested | Strongest self-contained contribution. Prepare with the diameter theorem. Priority open. |

**Remaining issues in order.** First certify the upper covers. Next formalize the word-to-gap correspondence. Then measure the exact limiting fraction, since the current expression only counts one region. The maximum in the revised note ranges over all order types. A fixed binary alphabet at $k=1$ has only one class for each admissible multiset with three exceptions and hence diameter zero.
