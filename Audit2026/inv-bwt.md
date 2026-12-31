# BWT coverage reconciliation · 31 December 2026

**All 47 topic entries resolve. One explicit subclaim lacked its own verdict.** The source-order example at R15 passes the separate check below. The unqualified lower bound at A30/R29 is false. The precise theorem in the linked manuscript already has the missing hypothesis. Several other entries require proof repairs, implementation qualifications or narrower attribution.

A and R are line numbers in the frozen [README](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/README.md#L9-L32) and [RESEARCH](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/RESEARCH.md#L11-L33). Report line numbers below refer to [audit snapshot 6e7ed347](https://github.com/stoniah/parry-string-attractors/tree/6e7ed3476e64d47a2cc8f63e789d204e012478f4/Audit2026). I compared each topic, primary target and source anchor with [inventory](inventory.md) lines 7–30 and 59–81. This pass reconciles the evidence in those reports. Only the checks at the end were newly run here. The earlier Lean builds, experiments and priority searches retain their original scope.

## First corrections and open risks

1. **Correct the headline.** [Four exceptions, lines 5, 20–24](four.md) gives the counterexamples to A30/R29. For one exception and five copies of the largest letter the diameter is zero. For two distinct exceptions and eight such copies it is one. Retain the frozen lower bound of $q$ calls only for $q\ge3$ distinct exceptions below the bulk letter and $k\ge q^2+4$, as in [collisions.md line 51](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes/collisions.md#L51). The later $q^2+1$ threshold is separate.
2. **Carry the external correction through all four uses.** [Marks, lines 7–24 and 30–36](marks.md) identifies the failed scan on `ab` at $\tau=1$ in the cited v1, and supplies a replacement. Proposition 9.7 feeds Lemmas 10.9–10.10 and Propositions 10.11 and 10.15. This matters for A18/R22, A19/R23, A20/R24 **and the time to find the decorated script** in A22/R26. Keep the symbolic time bounds with that correction and the finite-history argument in [priority, lines 17–21](priority.md). The measured models rebuild or scan. A backend tracing every update, read rollback, allocation, refresh and peak space remains the highest engineering priority. The distance, norm and OMv proofs do not use that backend.
3. **Separate trusted computations from verified implications.** The three-exception all-length upper bound and the four-exception interior cover depend on integer-set operations shared by separate generators. Seek portable certificates checked without isl. This risk carries to later all-rank bounds using the interior cover. It leaves the single five-step witness and the finite table independent. See [sparse, lines 59–65](sparse.md) and [four, lines 29–35](four.md).
4. **Preserve later repairs in citations.** The clipping gap R76 in [rotations, lines 33–35](rotations.md) reaches the BBWT substring run indexes. The prefix pool defect in [edits, lines 16–22](edits.md) reaches the BBWT sliding variation proof. Two erroneous binary-witness assertions survive in the frozen [batch proof](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/DynamicBWT/batch.md#L158-L162). [Sensitivity, lines 34–37](sensitivity.md) records both failures. The underlying extremal orders survived these repairs. The largest remaining proof targets are the periodic rank correction, physical marker classification and the translation of actual merges into packing inequalities.

## Claim map

Use $L_x=\log_2(2x)$. The status column separates the strongest supported claim from limits on its evidence. Follow the cited report for the individual mathematical, resource, experimental, formal and priority verdicts.

| Frozen lines | Report and lines | Defensible reading and recommendation |
|---|---|---|
| A20 · R24 | [Joint index 47–84, 101–108](README.md), [prior art 7–21, 38–48](priority.md) | Revise. Ordered polynomial integer alphabet, capacity $N$, unique least sentinel, near-linear capacity space. Normalize disjoint pieces or charge empty descriptors. Worst-case $\widetilde O(\sqrt{nk})$ including moves. Cache exact $r,\delta$. Empty input has no maximizing length. The coordinate scan suffices. The adaptive minimum requires a separate support tree. Lean covers modal loss for shift-invariant systems. A stronger constant follows separately from known entropy inequalities. LF interpretation, discovery, replay, time and space remain informal. Hexagon metadata resolves the identifier collision only. |
| A21 · R25 | [Sensitivity 16–18, 47–50](sensitivity.md) | Retain $\Theta(\sqrt{nL_n})$ static and $\Theta(\sqrt n)$ single-edit support and absolute sum. Static upper has prior sources. The cut query returns strips in $O(\sqrt m L_n^3)$ after $O(nL_n^2)$ build, $O(nL_n)$ words. Charge spelling witnesses separately. |
| A22 · R26 | [Sensitivity 11, 19–21, 51–56](sensitivity.md), [evidence 50–56](sensitivity-evidence.md) | Revise. For $1\le p\le\infty$, sandwich each norm between maximum magnitude and total absolute sum. Both worst cases have order $F$ defined in the report. At a prescribed depth the matching lower bound needs $256(2+\lfloor\log_2 n\rfloor)\le m\le n/64$ for coordinate $m+1$. The decorated script is a separate algorithm. Counting changed indices was open in the frozen row and addressed later by spread. |
| A10–11 · R11–12 | [Rotations 15–21, 41–53](rotations.md), [evidence 11–13, 44–47](rotation-evidence.md) | Retain $O(n^{5/3}L_n^4)$ for partitions independently. With trailing copies repaired, $O(n^{3/2}L_n^5)$ for all rotation counts, including powers. Substring index build $O(nL_n^3)$, space $O(nL_n^2)$, queries through $O(L_n^8)$. Tight lifetime order concerns the accounting. The later two-stack sweep is distinct. Credit the height-dependent journal sweep and see the [superseding priority assessment](rotation-priority-update.md). |
| A12–13 · R13–14 | [Static runs 20–27, 35–40, 69–74](static-runs.md) | Retain with clipping repair and distinct terminal. Whole count or view opening costs $O(\sqrt m L_m^5)$ for BBWT and $O(\sqrt m L_m^4)$ for ordinary conventions. Fixed width builds in $O(nL_w^3)$ with $O(nL_w^2)$ words. Only after opening do clipped count and run selection cost $O(L_w)$ and $O(L_w^2)$ respectively. Direct selection remains a separate candidate. |
| A26 · R27 | [Static runs 28–31, 75](static-runs.md), [priority](static-priority.md) | Retain two-count binary Lyndon reduction for all three transforms including additive-error and rectangular variants in the stated ranges. Charge opening. The barrier assumes deterministic combinatorial BMM and closure of the composition. No fixed-width consequence. |
| A16 · R20 | [Dynamic BBWT 26–30](dynamic-bbwt.md), [evidence 40, 59, 69](dynamic-evidence.md) | Retain implicit deque result. $O(L_N^3)$ worst-case per end edit, $O(L_N^5)$ per operation, $O(NL_N)$ words on preallocated RAM. Old views expire. Python dictionaries and local schedule lemmas do not certify these costs. |
| A17 · R21 | [Dynamic BBWT 34–38](dynamic-bbwt.md), [evidence 48–51, 60–63, 71](dynamic-evidence.md) | Retain conditional binary fixed-length substitution bounds with polynomial preprocessing. Deterministic exact amortization or worst-case time with fixed-sequence error amplification. Access, bit rank, bit select and strict source rank require $u+2q\ge1$. Original whole run count gives only $\max(u,q)\ge1/3$. LF decoding and simultaneous probes came later. Sharp factor-block count maximizes jointly over word and threshold. |
| A18–19 · R22–23 | [Dynamic BBWT 42–58](dynamic-bbwt.md), [evidence 42–44, 61–62, 82–84](dynamic-evidence.md) | Retain as paper reductions under corrected oracle. Polylogarithmic finite interval suffix selection is distinct from periodic selection. $1\le U\le n$, near-linear build and words, $\widetilde O(U)$ update, $\widetilde O(1+\sqrt{m/U})$ query. Exponent match at $m=n$ for shared row operations. No scalar run upper match. |
| A25 · R15 | [Sensitivity 15, 43–46](sensitivity.md), [evidence 7–18, 50–56](sensitivity-evidence.md) | Retain sharp ordinary distance and absolute run change, including linear binary Lyndon change at $k\asymp n/\log n$. Large witnesses partly symbolic. Source-order alignment is independent, checked below. |
| A24 · R16 | [Edits 34–36, 51–52](edits.md) | Retain additive order $J(n)=n/\sqrt{1+\log_\sigma n}$ for BBWT one edit, rotations and comparison to ordinary transforms. Shared-tail classification remains informal. No ratio claim. |
| A23 · R17 | [Edits 16–26, 37–38](edits.md), [priority 9](edit-evidence.md) | Main window theorem survives. Revise prefix corollary. Binary prepend order $J(n)$, append order $\sqrt n$. The append lower bound follows from earlier last-deletion work. |
| A14 · R18 | [Edits 39–40, 54–55](edits.md) | Retain prefix order $n^{3/2}$ and period-three examples. For $b\ge1$ slides of sufficiently large width $w$, ordinary order $b\sqrt w$, BBWT order $b\sqrt w+J(w)$ after prefix repair. Zero slides cost zero. |
| A15 · R19 | [Edits 41–44, 56–57](edits.md) | Retain cumulative suffix orders $n,n^{4/3},n^{3/2}$ for sentinel, bijective and circular. BBWT explicit updater $O(n^{4/3}L_n^5)$ total and $O(nL_n)$ words with balanced maps and streamed scripts. Python hashes and conditional Lean spacing lemmas leave scheduling and packing obligations. |
| A9 · R28 | [Diameter 20–24, 42–48, 69](diameter.md) | Retain $4(n-k)$ paid calls in either direction with rotations free. Concrete Lean paths. Quadratic construction assumes a linear primitive. Credit Zheng for reachability. Forward polynomial path length stays open. |
| A27 · R31 | [Descent 22–28, 61–62](descent.md) | Retain length-26 counterexample to strict two-way descent within two calls. The finite Lean check uses native computation. Infinite three-call family informal. |
| A28–29 · R28 | [Sparse 22–29, 75–82](sparse.md) | Two exceptions exact by hand. Three exceptions computer-assisted maximum across twelve types, equal to four at 21, 22 and every $k\ge25$. Individual contents can have smaller diameters. |
| A30–31 · R29–30 | [Four 5, 20–24, 29–33](four.md) | Narrow the lower bound as above. Five paid calls for one pair is Lean-checked with native computation. Diameters through 35 are finite computations. Twelve calls for interior ranks uses the symbolic cover. Gap transform and inverse use $O(1+q\log(q+1))$ operations and $O(1+q)$ words with unit-cost count arithmetic and division. |
| A32 · R32 | [Logic 12–20, 46–52](logic.md) | Retain forward closure, inverse obstruction and fixed-budget decision statement. Require $0\le c\le n$ for the variable cut. Unrestricted offset on a length-$n$ word would test divisibility. No formal translation. |
| R33 | [Exposure 3–25, 39–48](exposure.md), [sources 7–11](zh-prior.md) | Open question about undirected auxiliary edges on linear vertices. Both marked directions matter. The ternary search through 13 and later binary and single-maximum-run bounds do not prove a general constant. Lean covers fixed rows. Zheng's supplementary archive remains unavailable. |

Historical status lines need dating. [Sensitivity line 23](sensitivity.md) predates [edits](edits.md). [Dynamic BBWT line 60](dynamic-bbwt.md) predates [static runs](static-runs.md). [Four line 45](four.md) predates [logic line 24](logic.md). The [queue](queue.md) preserves the later revisions.

## R15 · one invariant match after one insertion

[The frozen secondary claim](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes/multiple-edits.md#L27-L31) needs a distinct verdict. [The main evidence, line 11](sensitivity-evidence.md) distinguishes the two problems but stops at ordinary subsequences. [Belazzougui et al., conclusion, p. 10](https://arxiv.org/pdf/1404.4814#page=10) ([v2, 9 May 2014](https://arxiv.org/abs/1404.4814)) ask about controlling both quantities by input edits. [Farruggia et al., Relative Suffix Trees, Definition 3.1 and footnote 9, p. 6](https://users.dcc.uchile.cl/~gnavarro/ps/tcj18.pdf#page=6) require the same pairwise suffix-array order at matched BWT positions and exclude the terminal. Their p. 8 discussion of exchanging two blocks treats another operation.

**Retain as a short example.** Let $m\ge1$ and $\bot<a<b$. On $a^m\bot$ the suffix starts in zero-based sorted order are $m,m-1,\ldots,0$. On $a^m b\bot$ they are $m+1,0,1,\ldots,m$. The columns are $a^m\bot$ and $b\bot a^m$. Their ordinary LCS has length $m$, since matching the sentinel excludes every $a$. The only eligible invariant matches are letters $a$. Every pair of those in the first column has decreasing starts and every pair in the second increasing starts. Thus the maximum invariant length is exactly one. This establishes the strongest possible loss of nonterminal matches for an insertion into a nonempty string, since at least one original letter always survives.

This is a hand proof, with no algorithmic complexity claim or Lean coverage found. The contrast is useful in interpreting edit sensitivity. A focused search for BWT-invariant subsequences, one insertion and relative FM-indexes located the question and definition. Priority for the particular example remains unestablished.

### Reproduce this reconciliation

Run from the root with CPython 3.11.12 and both revisions available. The first check compares 24 plus 23 locators. The second sorts suffixes directly on 256 pairs. Through $m=10$ it enumerates all nonterminal subsequences on both sides. Ignoring source order returns $m$ and fails the invariant assertion already at two. Self-alignment retains every letter. There is no random seed.

```sh
python3 -B - <<'PY'
import re, subprocess
from itertools import combinations

h = '8b4ed35e61150421ddb1f35dd9f5d742b9e74452'
a = '6e7ed3476e64d47a2cc8f63e789d204e012478f4'
def load(rev, path):
    return subprocess.check_output(['git', 'show', rev+':'+path], text=True).splitlines()
inv = load(a, 'Audit2026/inventory.md')
for f, s, t, shift in [('README.md', 9, 32, -2), ('RESEARCH.md', 11, 33, 48)]:
    rows = load(h, f)
    for j in range(s, t+1):
        entry = inv[j+shift-1]
        assert f'{f} {j}]' in entry and f'/{h}/{f}#L{j})' in entry
        name, path = re.findall(r'\[([^]]+)\]\(([^)]+)\)', rows[j-1])[0]
        assert f'[{name}]' in entry and path+')' in entry
        target = re.findall(r'\[([^]]+)\]\(([^)]+)\)', entry)[-1][1]
        assert load(a, 'Audit2026/'+target)
    print(f, t-s+1, 'OK')

def rows(s):
    w = s+'$'
    return [(w[i-1], i) for i in sorted(range(len(w)), key=lambda i:w[i:])]
def signatures(x, k, strict):
    return {(''.join(z[0] for z in a),
             tuple(i<j for i,j in combinations([z[1] for z in a], 2)) if strict else ())
            for a in combinations(x, k) if all(z[0]!='$' for z in a)}
def best(x, y, strict):
    return max(k for k in range(len(x)) if signatures(x,k,strict) & signatures(y,k,strict))
for m in range(1,257):
    x, y = rows('a'*m), rows('a'*m+'b')
    assert x == [('a',i) for i in range(m,0,-1)] + [('$',0)]
    assert y == [('b',m+1),('$',0)] + [('a',i) for i in range(1,m+1)]
    if m <= 10:
        assert best(x,y,True) == 1 and best(x,y,False) == m
        assert best(x,x,True) == m
print(256, 'pairs OK')
PY
```
