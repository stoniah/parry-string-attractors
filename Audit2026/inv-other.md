# Reconciliation of compressed indexes and attractors · 31 December 2026

**51 result rows, 51 unique inventory matches, no missing topic.** This compares the [frozen README, lines 33–60](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/README.md#L33-L60) (R) and [frozen RESEARCH, lines 34–56](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/RESEARCH.md#L34-L56) (Q) with [inventory](inventory.md) lines 31–58 and 82–104 at [6e7ed34](https://github.com/stoniah/parry-string-attractors/tree/6e7ed3476e64d47a2cc8f63e789d204e012478f4). Q57 is a plan for future searches. Several Q rows contain additional assertions in the question column. Cross-references below cover those explicitly.

This is a review of coverage. I compared the statements, source locations and dated reports, checked the inventory titles, targets and local report files, and independently checked Q38’s extra example below. Experimental and Lean verdicts elsewhere are the reports’ evidence. This pass did not rerun their builds, all test suites or source searches. The links point to the existing detailed verdicts and reproductions. All source lines refer to the frozen revision unless identified as later.

## Corrections that matter most

1. **Keep the two original proof failures visible.** [Parry stopping case](pa-proof.md#reproducible-failure-and-proposed-repair), lines 9–11, affects R58–59 and Q34–35. The forbidden sole leading-zero hit on the final 01 of 101001 is replaced by the copy at 2–3. The prefix theorem R60 is independent. [Binary runners-up](uni-proof.md#two-missing-cases-in-the-binary-proof), lines 7–13, affects R48 and Q39. The bound $2uv$ misses one-transition words such as 0011, and the length $3h+2$ argument omits a tie in the numerical bound. The repairs support the tables. Neither failed inference supplies a counterexample to its final theorem.
2. **Restore the original construction costs before quoting improved ones.** [Separate report](separate.md) lines 82–84 gives the later bounds. With $L=\log(N+2)$ and $B=2^{\lceil r/2\rceil}$, the frozen [fixed-document theorem](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/ExactLength/separate.md#L5-L17) uses expected $O_d(EL)$ time, $O_d(EL)$ working and $O_d(E)$ retained words. Its faster proof at line 39 needs terminal reranking and production interning. The direct frozen code costs expected $O_d(EL^2)$. The frozen [prescribed theorem](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/ExactLength/prescribed.md#L7-L25) uses expected $O(EL^2+EB)$ time, $O(EL+EB)$ working and $O(EB)$ retained words. At lines 83–93 for $q$ selected EBF lengths, replace $EB$ in the first two bounds by $q+E\min(q,\sigma)$ and retain $O(1+z_{\rm total})$ words. [Later alternating construction](https://github.com/stoniah/parry-string-attractors/commit/9008521e0625c08f289d2e117ca6df62cfa7fd06) lowers naming to expected $O(EL)$ time and $O(E)$ work space. The RAM worst-case lookup promise still needs static dictionaries.
3. **Narrow the quantifiers.** In R38–42 and Q43–46, Q48 the membership vector has a positive bit. A zero bit means failure of the local predicate, which can occur even for an absent nonminimal word. Read “every EBF target” with the nonempty condition of [explicit.md lines 9–23](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/ExactLength/explicit.md#L9-L23). Literally unrestricted, on one document over a nonempty alphabet every word longer than the document fails the EBF test, giving infinitely many zero-mask answers across lengths. The frozen implementation rejects empty positives at explicit.py 152–154. The later README line 52 includes the qualifier. For R49 and Q37, state **nonunary interval** in the pair API. For example, the standard word 01 has a first-letter interval with a singleton optimum. The paper handles it separately and pairs.py 228–232, 260–261 rejects unary input. This also applies to the summary at 6e7ed34, README line 65.
4. **Budget formal work at shared dependencies.** Prove extraction of the CDAWG paths and their floors first for the indexes. Prove the trimmed gap equivalence on words for the Sturmian family and the stopping cases for Parry. Check finite period-doubling state reduction and multiplicities before treating all-scale extrema as kernel-certified. For transversals, the occurrence-to-grammar implication and the occurrence-to-tag correspondence for arbitrary marks are distinct missing bridges.

## Compressed index claims

Output is by constant-size descriptors. Spelling incurs additional cost. Graph preprocessing starts with valid supplied graphs. The single-word retained-size theorem also allows a slow build. Here $e$ denotes one graph, $E$ the sum of input graph sizes.

| Frozen rows | Scope, evidence and decision |
| --- | --- |
| R37, Q42 | [Exact](exact.md) 21, 32–35, 44–47, 78–82. Retain lengths at least two, $O(1+e_{\min})$ words, $O(1+z)$ query and constant workspace. Soft paths, productive groups and clipped Cartesian traversal remain informal. The frozen reporter has no count method and uses ordinary dictionaries. The optional count is a paper corollary. “Through ten” means 142,418 equality patterns including empty across lengths 0–10, then both orientations and modes (check.py 31–40, 63–67 and Transversals/basis_check.py 15–20). [SPIRE and IWOCA comparison](exact-priority.md) 5–7 makes the growing-alphabet compressed version the relevant claim. |
| R38, Q42–43 | [Joint](exact.md) 22–26, 34–40, 78–82. Retain expected linear build and linear space for fixed document count from joint edges, constant count and output-linear report. Symmetric difference uses two nonzero masks. One prescribed MAW mask uses packed bits and the original $O(eB)$ bound. A link-recovery defect would undermine the fast builds. The general MAW scan objection and conditional barrier have [prior formal work](exact-priority.md) 10–13. Separate from the EBF claim and later delay or circuit refinements. |
| R39–40, Q44–45 | [Separate inputs](separate.md) 14–40, 70–84. Retain with costs above, arbitrary input orientations, common center identification and hole handling. Packed negatives for all lengths, arbitrary negatives for preselected EBF lengths. Tests include 1,471,812 independent count/report comparisons and continuation mutants. Local Lean implications leave global naming, extraction and resources informal. [Source coverage](separate-priority.md) leaves priority open. |
| R41, Q46 | [Barrier](separate.md) 14–23, 38–39, 72–76, 85. Conditional on log-dimensional two-list OV, uniform deterministic worst-case, growing alphabet, actual forward separate or joint graphs, one positive and logarithmically many negatives, all lengths. The exact-length consequence needs both exponent savings in ebf_ov.md 9. Optimized Python removed the root insertion at ebf_ov.py 132. Ordinary tests and the proof survive. Lean does not build the graph or prove the reduction. |
| R42, Q48 | [Explicit](explicit.md) 20–31, 39–41, 62–66. Retain deterministic polynomial-integer-alphabet construction, linear for $r\le2\log_2 p+O(1)$ and for nonzero EBF targets. The latter and the all-positive case are [near corollaries](explicit-priority.md) 15–17. The negative veto accounting is the stronger contribution. Local Lean. Large extra-letter range overflow repaired. Keep the later circuit transfer separate. |
| R43, Q47 | [Product](product.md) 18–24, 54–62, 68–77. Retain separated collections and $16st$ marked, $80st+4$ plain with the external single-deletion result, and binary quadratic examples. An issue in that external transfer leaves marked and direct lower witnesses. The graph counts and forest sum remain informal. Edge bounds give no construction algorithm. Revisit graph-union precedents before submission. |

## Transversals

| Frozen rows | Scope, evidence and decision |
| --- | --- |
| R33, Q39 | [Maximum](sturmian.md) 34–36, 50–52, 89–91 plus [stability](universal.md) 18 and [original proof check](uni-proof.md) 19–21. Retain all $n\ge k\ge1$ with exactly $k$ letters, including short ties. Independent small enumeration and a second derivation support it. The separate probability estimate assumes independent uniform choices and minimum frequency at least two. The earlier “stability still open” at sturmian.md 52 was superseded. Lean gives a periodic criterion and numerical steps. |
| R34, Q40 | [Recognition](universal.md) 21–23, 66–69 and [proof](uni-proof.md) 28–35. Retain the canonical certifying parser and run test. Deterministic linear time needs dense integer symbols and unit-cost run lengths. Ordinary hashing gives expected time under its cost assumption. The direct and accelerated older tests have different costs. Local coverage lemmas, no full formal parser. |
| R35, Q40 | [Basis](basis.md) 17–19, 50–52. Retain linear explicit listing of every occurrence interval of every containment-minimal failure, both sharp extrema and the small regimes in basis.md 7–23. The repeated-chain classification and extraction remain informal. The multiplication defect below concerns R36 only. This basis alone cannot verify a specified transversal, as 010001 shows in basis.md 37. |
| R36, Q41 | [Rare words](basis.md) 20, 26. Retain the endpoint/drop criterion on a **preannotated** graph with suffix links and hard Weiner letters. Frozen rare.md 12, 38 allows too narrow an arithmetic interpretation. On aaaabacada, $4\cdot4$ overflows four bits. Use wider arithmetic or the revised one-drop test. Literal graph tests, no formal correspondence. |
| R44, Q41 and Q49 | [Circuit](occurrences.md) 5–10, 29 and [proof](oc-proof.md) 11–22. Retain all four arithmetic maps on the designated edge words. With links, linear deterministic construction. For bare arcs allow expected linear dictionary time or a deterministic logarithmic factor. The indicator bound needs padded length at empty input. Matrix and inheritance mutants supplement hand proofs. No formal circuit. Minimal failures are leftmost intervals and frequencies. |
| R45, Q41 | [Shortest](compact.md) 5, 18–22, 41–44. All shortest distinct descriptors, one bad transversal and per-letter choice counts for the leftmost such failure only. Deterministic linear on dense topological padded graph. The private routine failure on 0101 did not invalidate public outputs. Independent graph checks and local arithmetic Lean. |
| R46, Q50 | [Arbitrary sets](marked.md) 11–14, 24–25, 45–55. Retain $O(e+g\log(n+2))$ per streamed set and linear space after $O(e\log(e+1))$ preparation, linear given ordered incoming arcs. Original AVL costs $O(e\log(n+2))$ preparation and words and $O((e+g)\log(n+2))$ per set. Balanced implementation and expansion lemma are later. Exhaustive masks share a builder, complemented by independent end sets. Recheck final DCC text. |
| R47, Q51 | [Counts](counts.md) 19–22, 29–31, 55–57. Retain fixed-alphabet leading terms and four-letter divisor formula up to renaming. The 44 polynomial classes have total multiplicity 232. Empty case repaired. The positive-alphabet formulas survive. Independent fingerprints and enumerations supplement the original one-sided checks. Rank hypothesis, grammar existence and asymptotics remain informal. |
| R48, Q39 | [Runner-up](universal.md) 19–20, 25, 66–69. Retain both tables after the repairs above, $n\ge8$ or equal multiplicity $m\ge2$. The 831,894 unrestricted candidates include pruning. Only 17,863 were scored in the independent replay. Local periodic sufficiency in Lean. |

## Other attractor families

| Frozen rows | Scope, evidence and decision |
| --- | --- |
| R49–50, Q37–38 | [Sturmian](sturmian.md) 16–19, 27–31, 46–47, 87–91. Retain unit-cost directive indexing, at most 25 states per level, eleven reduced graphs, four rectangles sharp and linear preparation with constant delay after the signature-order fix. An allowed set-order change loses (1,5) on 00101001. Independent checks and 2,928 finite cases. The Fibonacci comparison reused a published automaton. Lean proves local inequalities. Avoid first-algorithm claims. |
| R51, Q37 | [Products and extrema](sturmian.md) 32–34, 48–50. Retain the two-product count with exceptional depth-five correction and separate short bases. The two residue classes cover all binary lengths. Direct small checks, no full formal formula. General maximum above supersedes the two residues. |
| R52, Q36 | [Expansion](sturmian.md) 33, 49. Retain stabilization and counts for both letters present, no 11, specified endpoint delimiters and positive depth. This uses a separate permission rule. 01 gives 9 versus 10 when reversing parameters 2 and 3. Linear-depth arithmetic follows four initial counts. Literal base computation can dominate. Informal. |
| R53, Q52 | [Prefixes](period.md) 20, 29, 35–39. Present as an extraction from a prior automaton. The comparison covers all 82 product states. Lean covers increasing pairs and minimum size at length at least two. The six-at-$2^s-1$ corollary for $s\ge4$ is separate arithmetic. Length one uses a singleton. |
| R54, Q53 | [Factors](period.md) 21–22, 30–39. Retain sharp simultaneous three marks in Lean. The four-seed classification and maximum of 44 pairs depend on finite tables, with a later formal one-step projection. Failure of completeness would affect the global counts below while leaving family-local calculations available. |
| R55, Q54 | [Triples](triples.md) 22, 43–45, 75–79 and [reduction](tr-proof.md) 9–23. Retain as computer-assisted. The four formulas include the first-row conjecture (triples.py 66), extension and strict loss give a unique winner at $28h-3$ in $[16h,32h)$ for dyadic $h\ge1$, hence the up-to-length order $\Theta(n\log^2 n)$. The 364-state recurrence is outside Lean. |
| R56–57, Q54–56 | [Flanks and interactions](triples.md) 23–28, 43–45, 75–79. Retain logarithmic index operations, core minimum $\Theta(n\log n)$ among three-mark factors, uniform leading term, additivity in rows 1 and 3 and both exact mixed counts. Short inputs can be fully sampled. Tests include 4,980 flank cases. Only local implications in Lean. Prior automata machinery already gives a generic count algorithm. |
| R58–59, Q34–35 | [Parry](parry.md) 24–27, 32–35, 66–68. Retain shared three marks and ordinary worst case after repair. The explicit-factor linear algorithm need not minimize. First non-unit gap threshold $2q+3$ changes to $2q+2$ after initial unit differences. Exhaustive small directives and lifted checks support the two classifications. Gap-coordinate lemmas leave the induction and shortest exclusions informal. |
| R60, Q34 | [Prefixes](parry.md) 11–14, 22–23, 34, 66–67. Retain exact minimum and positions for varying directives, one mark through the first long run and two thereafter. Independent prefix checks and end-to-end Lean. Prior work covers important special cases. Resolve the 2025 thesis before a priority claim. |

## Extra check on Q38

The question column says five different partner sets occur without balance. The [frozen witness](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/Sturmian/partners.md#L27) is tested at partner_check.py 96. Independently unioning positions over all copies gave 67 distinct factors, 12 attracting pairs and five nonempty neighborhoods. The same counts hold after exchanging the alphabet and tracked side. Keeping just the first copy per factor gives no pair. The example contains both 000 and 101, so it leaves the eleven balanced graphs intact. Unboundedness remains open.

Run from the repository root with Python 3.11.12. This check is deterministic.

```sh
python3 -B - <<'PY'
from pathlib import Path
from subprocess import check_output
import re
x = '8b4ed35e61150421ddb1f35dd9f5d742b9e74452'
iv = Path('Audit2026/inventory.md').read_text().splitlines()
for name, lo, hi in [('README.md',33,60), ('RESEARCH.md',34,56)]:
    lines = check_output(['git','show',x+':'+name],text=True).splitlines()
    for i in range(lo,hi+1):
        m = re.search(r'\[(.*?)\]\(([^)]*)\)', lines[i-1])
        row, = [v for v in iv if f'[{name} {i}]' in v]
        assert '['+m[1]+']' in row and x+'/'+m[2] in row
        refs = re.findall(r'\]\((?!http)([^)]*)\)',row)
        assert refs and all((Path('Audit2026')/r).is_file() for r in refs)
    print(name,hi-lo+1)
def check(w, left, first=False):
    hits = {}
    for i in range(len(w)):
        for j in range(i+1,len(w)+1):
            if first and w[i:j] in hits:
                continue
            hits.setdefault(w[i:j],set()).update(range(i+1,j+1))
    rows = [tuple(j for j,b in enumerate(w,1) if b!=left and
                  all(i in h or j in h for h in hits.values()))
            for i,a in enumerate(w,1) if a==left]
    return len(hits),sum(map(len,rows)),len(set(rows)-{()})
w = '000101000101000'
assert check(w,'0') == check(w.translate(str.maketrans('01','10')),'1') == (67,12,5)
assert check(w,'0',True) == (67,0,0)
PY
```
