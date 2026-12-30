# Fixed BBWT paths, arithmetic descriptions and extreme ranks

31 December 2026. Compare [frozen presburger.md](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes/presburger.md) (P) with [later slice.md](https://github.com/stoniah/parry-string-attractors/blob/79d43ad2d33d57af8a65559aa00843b4e445eef7/BBWT/notes/slice.md) (S), absent at the freeze. [Corrections, extensions and checkers](https://github.com/stoniah/parry-string-attractors/commit/26f275127fbe8b5086b5598b95a5827ab05128f9) follow the [four-exception audit](four.md).

## Initial verdicts

* The statement-only reviewer derived forward closure and the inverse obstruction independently. Counting LF visits to long gaps suggested a larger polynomial class including BIBI.
* The proof reviewer accepted both drafts under representative rotations and ranked inputs. The rotation headline admits a false reading. The polynomial procedure needs indexed cuts and branch comparisons retained.
* The source reviewer identified prior results for each ingredient of closure, the two-run LF calculation, integer solutions and particular paths with stable prefixes. The stronger contribution is enumeration as the suffix length varies.
* Separate challenges to the extensions confirmed the bounds below. One exposed a loose inverse coefficient estimate, repaired using $e_i\le i-1$. Others independently checked the marked graph, inverse choices, digit reduction and discrete balancing argument. These are model-based reviews.

**Public correction.** P11 says variable offset. P41 actually quantifies $0\le c\le n$. For unrestricted $c$, the first symbol of a rotation of $ba^{n-1}$ tests $n\mid c$. A common eventual period $P$ in $c$ would fail at $n=P+1$. The [clarified theorem](../BBWT/notes/presburger.md) retains all the path applications.

## Dependency and verdict table

| Claim | Mathematical check | Complexity and evidence | Lean | Originality, interest and action |
| --- | --- | --- | --- | --- |
| P23–41 forward closure | Maximal Lyndon intervals coincide with CFL factors by overlap and uniqueness. Four substrings suffice to compare $uv,vu$. Equal periodic rows emit equal last letters. Count one earlier start, keeping endpoints inside the predicate. | Effective first-order construction, no size guarantee. 29,524 ternary words including empty. | No formula translation. | Short synthesis of known ingredients. Retain with attribution. |
| P55–65 inverse obstruction | Stable inverse LF for $b^x a^y$ shifts by $x$. One cycle iff coprime. A common period in $y$ fails at $x=P+1$. | All 4,096 positive pairs through 64 reproduced. | Inversion theory only. | Elementary logical consequence. Present with closure. |
| P43–53 paths | Reverse the final inverse segment and compare lengths and letters. For fixed exception count use a finite disjunction of gap tuples, with repeated letters allowed. Swapping arguments defines inverse edges. Quantifying fixed-length paths and endpoints yields the diameter predicate. | Effective ultimate periodicity for one free multiplicity. No unrestricted distance algorithm follows. | Informal. | Direct corollaries. Useful for quantitative work. |
| S §§1–2 | Prefix-code tokens preserve comparisons, shorter internal runs increase the key. Ranks count all greater depths plus tied continuations. The [D/Q formulas](../BBWT/notes/descent.md#proof-of-periodicity) handle the optional inverse on each side. Compare every cyclic alignment. | At most $k+1$ variables, fixed alphabet ranks in the input, all coefficients polynomial in $q$ for fixed $k$. Row and chain counts below. | Informal. | Useful BBWT-specific reduction. Keep. |
| S §§3–4 | Intersect the pointed cone with unit coordinate sum. Determinants bound integral rays. Remove integer multiples only on the zero homogenizing face. The bounds $v\le m$ exclude zero strides. Repeated prefix residues give a bounded base in the same branch. | With $D=k+2$, $H=O_k(q^{D^2})$, $M=O_k(q^{2D^2})$. Expanded search covers $M(M+q)^k$ cut sequences before alignments. Paired trials and at most $(H+1)^D$ directions per success still give polynomial time and space. | [Projection.lean](../BBWT/notes/Projection.lean) proves shortening and progression from a bounded base and closure under adding the listed strides. Cone and path mapping informal. | Standard small-solution machinery. Enumerating all suffixes without enumerating all weak orders is the useful part. |
| [Extended patterns](../BBWT/notes/branch.md) | Split into halves avoiding consecutive inverses. Deleting a sorted gap cannot increase changes of linear part, inserting adds at most two. Preserve order among retained ties. Inverse differences introduce variables only for active gaps. Replay indexed cuts even on periodic words. | Polynomial for fixed pattern, repeated high letters allowed. Enormous exponent. Local and replay tests below. | Same projection lemma only. | Stronger synthesis. Present all 15 covered length-four patterns. Leave IIBB open. |
| [All four-exception ranks](../BBWT/notes/extreme.md) | Discrete crossing, universal digits then adaptive cuts, two marked graph searches and reverse reachability. Depends on the [interior cover](four.md) and maximum-rank bridge. | At most 25, 12, 12, 12, 27 calls in rank order. Finite programs and measured sizes below. | No uniform formal bound. | Highest interest. Seek independent certificates and tighten the gap from five to 27. |

## Evidence

Python 3.11.12, Apple Clang 21.0.0, Lean 4.19.0. The frozen inversion module built cleanly. The new isolated projection check uses only propositional extensionality, choice and quotient soundness. Membership inclusion permits arbitrary repetitions, justified because each removed copy represents a reusable recession direction. The complete project suite passed.

~~~sh
lake build BBWT.Inversion
lean -DwarningAsError=true BBWT/notes/Projection.lean
python3 -B BBWT/notes/check_logic.py
for f in gap_rank_check projection mixed_paths branch_check branch_replay extreme_rows; do
  python3 -B Audit2026/$f.py || exit 1
done
# Each mutant should fail an assertion
for m in slack tie vanish; do python3 -B Audit2026/branch_check.py "$m" && exit 1; done
~~~

* Seed 920004 gave 30,114 forward, 18,566 D and 30,219 Q checks. Reversed token order, missing ties and lost trailing copies all failed. The [cone oracle](projection.py) checked 877,572 projected values across 13,452 small cones. Taking $M=H$, discarding directions, using period one or retaining only the first base each failed.
* The [independent LF approach](mixed_paths.py) checked 9,832 ternary words and 320 random words, plus 120 longer IB and 120 BIBI trials, seed 92147. [Branch checks](branch_check.py), seed 2707841, covered 10,080 paths, 51,004 operations and 1,289 extensions by seven strides. Omitting homogeneous comparisons, tie breaking or variables whose value happened to vanish failed. [Indexed replay](branch_replay.py) covered 329,550 paths for all 15 patterns at $q\le3,m\le3$ over two high letters. Of 160,738 returns, 1,100 had a periodic meeting word. These tests do not enumerate through the theoretical $M$.
* Run the [extreme-rank commands](../BBWT/notes/extreme.md#reproduction-and-limits) too. Two digit programs agree on 1,366,396 triples. The first 420,070 suffice for the new proof. [Direct rows](extreme_rows.py) verified 38,016 words and rejected a wrong singleton gap on 20,208. The literal minimum bridge checks 1,974,024 linear inputs and the small cases 13,818,168 cuts. The independent inverse script examined 814,536 choices and 5,000 simultaneous lifts with seed 310121.
* A preliminary program reset the final minimum to the first token. For $bacdp^{35}$ its predicted padded image was $dpbacp^{35}$, whereas $pbacdp^{35}$ gives $dbpacp^{35}$ after moving singleton rows to the end. [Corrected closure](../BBWT/notes/minimum.cpp) retains the last record. Reducing the inverse cutoff from four to three also fails, on order $abcd$, gaps $(3,0,0,1)$ versus $(9,0,0,1)$ and trailing split three in gap zero.

## Priority and objections

[Goč, Saari and Shallit, 2012, Theorem 7 and Corollaries 1–2](https://arxiv.org/pdf/1207.5124v3#page=4) and [Goč's 2013 thesis, Theorem 60](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/eb1efddc-34ba-4dcb-a588-d8b677ed8f9b/content#page=127) provide logical Lyndon tests. Combine [Dolce, Restivo and Reutenauer, 2018, Lemma 11](https://people.fjfi.cvut.cz/dolcefra/papers/OnGeneralizedLyndonWords.pdf#page=5) with [Schweikardt, 2002, Corollary 5.10](https://arxiv.org/pdf/cs/0211022#page=25) for ranks. Compare [Kufleitner, 2009, Theorem 8](https://arxiv.org/pdf/0908.0239v1#page=7) and [Simpson and Puglisi, 2008, Theorem 2.5](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Volume_15/PDF/v15i1r83.pdf#page=3) for inversion and binary structure. [Chistikov and Haase, 2016, Proposition 3](https://doi.org/10.4230/LIPIcs.ICALP.2016.128) already gives polynomial-magnitude semilinear descriptions in fixed dimension under the coefficient bounds.

The [2024 preprint, Lemma 2](https://arxiv.org/pdf/2406.16475v2#page=7) became [journal Lemma 4, 3 July 2026](https://doi.org/10.1007/s00224-025-10235-w). It covers some one-inverse descents for all multiplicities. [Zheng, 12 December 2026, Lemmas 4–5 p. 4](https://doi.org/10.5281/zenodo.25117531) lifts particular suffix transitions, including BII and BBI with stable lower prefixes. Theorem 2 allows both directions. Compare [concrete reachability code](https://github.com/koeppl/bbwtreachability) and the [earlier source comparison](four.md). Searches covered controlled rotations, stable prefixes, fixed-budget reachability, semilinear sets, unary counting and iterative bijective BWT. No equivalent exact enumeration or all-rank directed constant surfaced. Priority remains open.

The largest verification risk is the interior integer-set cover. Next is the informal translation to fixed-dimensional branches. Independent certificates and a symbolic implementation would address these respectively. The pattern IIBB can create arbitrarily many active gaps on both sides, a failure of this method alone.
