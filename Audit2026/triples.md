# Referee report on period-doubling triples · 31 December 2026

[Frozen manuscripts](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/PeriodDoubling) · [Line-by-line dependencies](tr-proof.md) · [Primary sources](tr-priority.md) · [Subsequent revision, proofs and tests](https://github.com/stoniah/parry-string-attractors/commit/562802243aeb59e02ecabe8a21db9c862f0a4cea)

**Revise and combine.** I would defend the extremal counts, the transition with extension length and the interaction classification as computer-assisted mathematics. Lead with the [all-factor classification](period.md), unique maximizer and growth law. The [new split theorem](../PeriodDoubling/peaks.md) gives an extremal application. Give the explicit algorithm as supporting material. Its asymptotic existence follows by combining earlier results. I found one false implementation sentence and no counterexample to the numerical theorems.

The three original drafts and their counting code agree with the pre-review head [0b6d8a7](https://github.com/stoniah/parry-string-attractors/tree/0b6d8a71b2a1d42e97baa96c070e3eac1143977b). The earlier pair review changed a dependency's documentation and added a projection theorem. All original line references use the frozen revision. The reviews use separate model instances. They are internal checks.

## Independent first verdicts

* The statement-only reviewer derived the extension proof below and enumerated the families through $h=16$ before seeing the manuscript. This pass did not supply an all-scale derivation of the recurrences or the complexity bound.
* The proof reviewer accepted the finite proofs conditional on the [listed reductions](tr-proof.md), rejected a literal claim about short words and checked the passage from one finite grid to all scales. The independent support oracle also attacked the implementation.
* The source reviewer identified a direct generic route to the operation count via [Schaeffer–Shallit, Thm 17](https://arxiv.org/pdf/2012.06840v6) and [Charlier–Rampersad–Shallit, Thm 14](https://arxiv.org/pdf/1102.3698). This does not identify the sharp constants, exceptional seeds, spectra or optimal splits. See the [reduction and version history](tr-priority.md).
* A fresh reviewer tested the alternative proof and the new peaks independently, supplied a direct top argument and extended the budget range by one. Another checked the final formula and the 32-letter repair. At deficit $r=h+1$ an axis split misses **both** final rows of the eligibility matrix. For instance at $h=4$ the pair $(3,2)$ is lost alongside $(4,2)$. We made this extra loss explicit. It strengthens the strict comparison.

## What survives

Here $h=2^k$, $M=2h-2$, $n$ is the factor length and $x,y$ denote extensions. The row numbering and exact coefficient tables are those of the linked theorems. The [proof report](tr-proof.md) maps each step to the original source lines.

| Claim | Mathematics and dependencies | Resource verdict | Experimental evidence | Lean coverage | Originality and scientific weight |
|---|---|---|---|---|---|
| [Extension and maximum](../PeriodDoubling/triples.md) | Extension follows independently below. The dyadic lift, top cells, child multiplicities, annihilator and strict deletion witness give a unique winner at length $28h-3$ in $[16h,32h)$. Global comparison uses completeness and the pair bound. | Fixed 364-state recurrence or five changing integers. $O(k+1)$ word operations and bounded working words. | Full sets through 16, extrema through 64 and original larger counts through 128. | General extension implication only. Earlier work supplies size and pair lemmas. | Strong quantitative follow-up. Highlight the $\Theta(n\log^2 n)$ maximum and give the recurrence as evidence. |
| [Flanks Thm 1](../PeriodDoubling/flanks.md) | Correct after the short-word wording change. Needs the pair dispatcher, confinement, top partition and local transitions. | $O(1+\log n)$ index and count operations, $O(1)$ working words with large constants. No bit bound independent of start encoding. | Support comparisons and differential tests below. | No verified implementation. | Low novelty for existence. Keep constructive details. |
| Flanks Thm 2 | Unique core in every row by the one-letter gains and extension. Row 1 has the least count among the three-mark words. | Fixed recurrence and terminal column. | 2,156 reachable states checked, independent endpoint counts. | No count theorem. | Useful quantitative refinement. |
| Flanks Thm 3 | Uniform $\Theta(hk+(x+y)k^2)$ as $k$ grows. Requires the leading-cell reduction, one partial child per cut and a separate core lower bound. | Asymptotic count, no separate query claim. | 276,920 threshold checks. Tests cannot establish the uniform error. | Informal. | High explanatory value. The transition occurs around $h/k$. |
| [Interaction Thm 1](../PeriodDoubling/interaction.md) | One-end dependence except for the two listed rules. Joint weak order, boundary transfer and monotonicity needed. | Fixed finite check. Listing all triples is a different cost. | Full membership profiles and support tests. | Local boundary inequality only. | Strong structural result. Keep the explicit comparisons. |
| Interaction Thm 2 | Mixed signs and positivity follow from the rules and six witnesses. | Up to four count calls to evaluate. | Direct differences throughout each small square. | Conditional additivity, local sign and positivity lemmas. | Elementary consequences of the classification. |
| Interaction Thm 3 | Both joint counts follow from the corner recurrence, extrema and digit argument. | Fixed formulas with index-sized arithmetic. | 5,327 corner states and direct profile counts. | No formal recurrence or digit proof. | Specific counts potentially distinct. Existence of recurrences follows generically. |
| [New peaks](../PeriodDoubling/peaks.md) | Global and first positive maxima and upper budgets follow from the profile rules, full short rows and the lone partner of $h$. | $O(k+1)$ word operations for the stated budgets. The dense test is a separate calculation. | Literal counts through 8, second oracle through 16, conditional matrix checks through 1,024. | Global maximum and uniqueness from the profile list and witnesses. | Application to a question raised here. No precedence claim. Retain as a partial solution. |

## An alternative proof of extension

A marked set attracts a word if every distinct nonempty substring has some occurrence meeting it. Keep absolute marks fixed. In rows 1 through 4 take $m=4,2,4,8$ respectively, $c$ the seed length, and $d=c-1-m$. Consider the core prefix of length $mh+1$. Its only nonnegative occurrence shifts, even allowing the longest right extension, are $0,dh$.

Indeed every length-four factor contains a one. Comparing two copies forces equal parity of starts. Projecting the even samples and complementing preserves equality. Repeating forces alignment modulo $h$, since the shortest length before a required projection is $2m+1\ge5$. At the seed level the right extension exposes at most one more letter, a zero. The prefixes `00100`, `101`, `10101`, `001000100` occur in their respective seeds with that extra letter only at shifts $\{0,12\},\{0,14\},\{0,16\},\{0,16\}$. The indicated later copy lifts exactly since nonmultiples of $h$ agree. Both core starts $ph,(p+d)h$ are multiples of $2h$, so the copies also agree for the entire $2h-2$ letters on their left by valuation.

Extend to the left from $x$ to $x'$. Write a new substring in core coordinates as $[-r,q]$, $x<r\le x'$. If $q\le mh$, shifting by $dh$ places a copy wholly inside the old word. Otherwise take a marked occurrence of the tail $[-x,q]$ beginning at the **old left endpoint** in the reference occurrence. Its shift is nonnegative. It contains the prefix block, forcing shift 0 or $dh$. Both choices extend left to the whole substring inside the enlarged word and keep the mark. The longest words are palindromes by seed symmetry and valuation between samples. Reflection handles the right flank. This proves inclusion for **all** attracting sets. A separate argument is needed to show the longest word's minimum triples avoid both flanks.

In [Peak.lean](../PeriodDoubling/Peak.lean), `Extension.extend` uses half-open intervals. Its `l,L,s,b,d,R` are the new start, old start, core start, block length $mh+1$, shift $dh$ and exclusive right boundary. The mark predicate is arbitrary. The two-shift premise, matching context, reflection and substitution facts above are external. The proof does not assume minimality or a bound on the number of marks.

## Objections ranked

1. **Proof confidence.** The most consequential residual risk is the finite-to-infinite transition. An omitted comparison at the top or a lost multiplicity after sorting could break the profile or count results downstream. The [explicit residue comparison and transition audit](tr-proof.md) addresses both. A kernel-checked reduction and checked certificate of the reachable states would further reduce this risk. The extension proof above bypasses one finite calculation.
2. **Priority.** The generic algorithm is a direct consequence of known machinery. [Banbara et al., Thm 30 and Appendix A](https://arxiv.org/pdf/2602.16152v3) concern complete iterates and prefixes. No match for these internal-factor formulas surfaced. The [Romana thesis](https://hdl.handle.net/10447/595273) remains a source to inspect before submission.
3. **Corrected wording.** The [frozen Theorem 1](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/PeriodDoubling/flanks.md#L26) fails at `minimum_count(1,2)`, which constructs `01`. The reduction can sample the entire word at lengths 16–31. At most $\lceil n/h\rceil\le32$ samples suffice for $n\ge16$. Shorter cases are bounded too. The amendment changes no exponent.

## Reproduction

Python 3.11.12 with assertions, Lean 4.19.0 (6caaee842e94). Run from the revision containing this report. Use a fresh directory for the original sources, with no inherited Lean objects.

~~~sh
set -eu
d=$(mktemp -d)
git archive 8b4ed35e61150421ddb1f35dd9f5d742b9e74452 PeriodDoubling | tar -xf - -C "$d"
cp PeriodDoubling/Peak.lean "$d/PeriodDoubling/"
(
    cd "$d"
    lean -DwarningAsError=true -o PeriodDoubling/Interaction.olean PeriodDoubling/Interaction.lean
    LEAN_PATH=. lean -DwarningAsError=true PeriodDoubling/Peak.lean
    for f in triple_counts flank_check interaction
    do
        python3 -B "PeriodDoubling/$f.py" --extended
    done
    python3 -B PeriodDoubling/triple_counts.py --large
)
PYTHONPATH="$d/PeriodDoubling" python3 -B Audit2026/tr_support.py
PYTHONPATH="$d/PeriodDoubling" python3 -B Audit2026/tr_cross.py
PYTHONPATH=PeriodDoubling python3 -B Audit2026/tr_oracle.py
PYTHONPATH=PeriodDoubling python3 -B Audit2026/tr_mutations.py
python3 -B Audit2026/tr_matrix.py
python3 -B PeriodDoubling/peaks.py
sh check.sh
~~~

* The frozen `Interaction.lean` imports Std. The six queried theorems are `additive`, `rowFour`, `diagonalSigns`, `witness`, `positive` and `transfer`. The new file imports only that module. The three queried results are `extend`, `peak` and `uniquePeak`. Isolated builds and the full project suite passed. All nine reports list `propext`, `Classical.choice` and `Quot.sound`. Neither file introduces axioms or contains proof placeholders. There is no end-to-end formal count.
* The original checks passed on 1,136 three-mark words through $h=8$, plus the documented larger regressions. Repeating a count in multiple scripts does not increase independent coverage. The [support comparison](tr_support.py) used seed 31129, detected an inclusive-endpoint mutation in all 1,340 top cases, and compared 4,064 finer levels. See the [breakdown](tr-proof.md#additional-reproducible-support-audit).
* The [independent oracle](tr_oracle.py) builds a suffix automaton. In each class all words have the same occurrence ends. The shortest word's occurrence union is contained in every other one, so only its mask is needed. Branch on a smallest unhit mask and exclude previous choices in later branches. Intersect the remaining masks for the last mark. This enumerates minimum sets up to size three. Comparing with all literal substrings and all candidate sets agreed on 479 words through length 24. Across the four families this checked all 4,980 flank cases and 47,880 longest-word triple profiles through $h=16$, then the cores and longest words for $h=32,64$. Counts are per row and scale. The oracle computes sets before comparing the proposed formulas.
* [Cross-checks](tr_cross.py) compared index answers on 3,195 distinct words through length 63. A prefix of length $4H$ for the next weakly larger power of two $H$ covers all of them by the [short-start reduction](tr-priority.md). Seed 274312 supplied 160 windows of lengths 64–256 with starts drawn from 256 bits, including reversal and complementation checks on exact sets. A further 48 exceptional cases through $h=64$ and their reflected counts passed. [Five mutations](tr_mutations.py) changed a coverage length, strictness in both profile rules and two coefficients. All were detected, including the length error at `01`.
* [Literal checks](../PeriodDoubling/peaks.py) verified the 283 small row 2 words and the repeat conditions for 52 longest words through $h=4096$. [Finer-grid matrix checks](tr_matrix.py) covered every upper-budget split for $k=2,\ldots,10$, conditional on the top and profile reduction. They use dense bit sets. None of these test costs is evidence for logarithmic query time.

**Queue.** Find the optimum in the remaining intermediate budgets, study the magnitude in row 4, and formalize the support reduction. Move the independent audit on to Parry words.
