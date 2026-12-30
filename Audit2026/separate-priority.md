# Literature review of the separate CDAWG results

31 December 2026 (+05) · Revision `8b4ed35e61150421ddb1f35dd9f5d742b9e74452` · Independent literature pass

## Initial verdict

The strongest candidate contribution is comparison of independently oriented compressed inputs without building a generalized text index or enumerating all local answers. The prescribed membership predicate and even the application to symmetric difference are prior work. There is also a distinct candidate lower bound for compressed EBFs. The OV conjecture supplies only the hardness hypothesis. I have yet to identify a directly competing construction. The result on preselected EBF lengths looks like an application of path enumeration plus equality of center names. Priority remains open.

## Primary sources and direct-combination checks

Page numbers refer to the linked PDFs. Version-specific observations about arXiv do not extend automatically to other editions.

| Earlier result | Scope and implication for these drafts |
| --- | --- |
| [Charalampopoulos, Crochemore & Pissis, SPIRE 2018, Thm 6, PDF p. 5](https://kclpure.kcl.ac.uk/portal/files/99484331/extended_special_factors.pdf#page=5) | Single explicit integer-alphabet word. Linear construction and storage, exact-length MAW count in constant time or reporting in O(1+z). Thm 3 recalls linear listing of extended special factors, so storing EBF lists by length also suffices on explicit input. Neither the query interface alone nor grouping by middle is new. |
| [Okabe et al., SPIRE 2023](https://doi.org/10.1007/978-3-031-43980-3_27), [v1 July 5, v2 July 29](https://arxiv.org/abs/2307.01967v2), [Thm 2 and Cor. 1, p. 10](https://arxiv.org/pdf/2307.01967v2#page=10) | Explicit documents. A prescribed nonzero bit vector specifies exact MAW membership. Two texts admit O(n+z) listing, including symmetric difference. The general claim in [§6, Thm 3, pp. 11–12](https://arxiv.org/pdf/2307.01967v2#page=12) needs correction as detailed below. |
| [Inenaga et al., IWOCA 2024](https://doi.org/10.1007/978-3-031-63021-7_25), [v1 Feb 28, v2 Apr 29, v3 May 19](https://arxiv.org/abs/2402.18090v3), [§§2–4, pp. 3–10](https://arxiv.org/pdf/2402.18090v3#page=3) | The EBF definition matches on real symbols. A positive-frequency minimal rare word additionally needs both particular arms to be more frequent than the cell in a padded text. Thms 1, 3 and 4 provide single-text reporting in O(e_min) space for all lengths or one-sided thresholds. [§6 p. 11](https://arxiv.org/pdf/2402.18090v3#page=11) explicitly asks about exact length and extending MAW symmetric difference. Subtracting two output lists can cost much more than the answer. Their query theorem does not supply preprocessing from edge initials and lengths alone. |
| [Inenaga & Kosolobov, Oct 21 2024, Thms 1–2, p. 2](https://arxiv.org/pdf/2410.15958#page=2) | The ratio of opposite edge counts can grow as Θ(√n). Even storing the two directions of each input is expensive. The explicit local extension-table approach suggested by the 2018 construction and IWOCA Lemma 5 pays for both directions. Its favorable constant-alphabet case is a weak novelty target. |
| [Béal & Crochemore, Thm 6, p. 14:8](https://drops.dagstuhl.de/storage/01oasics/oasics-vol132-grossis-festschrift/OASIcs.Grossi.14/OASIcs.Grossi.14.pdf#page=8) and [Oliveira & Meidanis, SPIRE, Nov 5 2026, pp. 240–254, publisher abstract only](https://doi.org/10.1007/978-3-032-42866-0_18) | Specific words are MAWs of a reference occurring in the query. The latter gives linear query-text time with reference CDAWG space. A MAW of one text can be absent and nonminimal in another. For example, `aa` is a MAW of `ab` and absent from `b`, where `a` is absent too. This pair belongs to the difference but fails the occurrence test. |

**Reusable algorithms.** The grammar for reaching labels has strong precedent in [IWOCA §3, Lemma 3, pp. 4–5](https://arxiv.org/pdf/2402.18090v3#page=4). [Jeż, v4 June 25 2013](https://arxiv.org/abs/1111.3244v4) supplies the recompression framework. [Tomohiro I, v2 Nov 21 2016, Thm 2, p. 2](https://arxiv.org/pdf/1611.05359v2#page=2) gives logarithmic LCE and one-symbol extraction on a length-U SLP output after O(g log(U/g)) construction and O(g+z_LZ log(U/z_LZ)) space with standard rounded logs. For g=O(E), U≤EN and z_LZ≤O(g), this supports the fixed-d comparison argument in separate.md §1. It still requires a linear number of comparisons to save one logarithm. The ordering of individual lists and the common-forest overlay are separate obligations.

## What fails in the explicit multiple-text precedent

In Okabe et al. v2, §6, p. 12, the united skip list selects columns present in every positive. When a cell is missing from the generalized graph, a negative can still contain both arms, making the word a MAW there. Testing all negatives by one word operation accelerates each comparison. The proof lacks a bound on the number of failed comparisons.

Independent diagnostic for target 100. Let P consist of m distinct letters in order, m≥3. Use P, P followed by its first letter, and P preceded by its second letter. The positive has only absent pairs as nonsingleton MAWs since its letters are unique. Each negative adds one distinct pair, so the real answer is empty. The scan for empty middle visits m rows and m positive columns. At least m²−m−1 pairs are absent everywhere and discarded. If distinct last markers are treated as part of the text, the only new positive answers are the 2m absent pairs involving its own marker. This preserves the quadratic gap. This refutes the scan cost even for three strings. An alternative algorithm at fixed document count remains possible.

Recheck with CPython 3.11.12 using `python3 -B`. No project imports, randomness or intermediate files.

```python
def maws(s):
    f = {s[i:j] for i in range(len(s)+1) for j in range(i,len(s)+1)}
    return {w+(x,) for w in f if w for x in set(s)
            if w+(x,) not in f and w[1:]+(x,) in f}
for m in [3,4,8,16,24,32]:
    P = tuple(range(m))
    T = (P,P+(0,),(1,)+P)
    for k in (0,1):
        U = [t+(m+i,)*k for i,t in enumerate(T)]
        A,B,C = map(maws,U)
        pairs = sum(all((u,v) not in set(zip(t,t[1:])) for t in U)
                    for u in P for v in P)
        assert pairs == m*m-m-1 and len(A-B-C) == 2*m*k
```

All 12 checks passed. This checks mathematical answer sizes and discarded candidate counts, without instrumenting an implementation.

**Earlier refutation and conditional barrier.** Google DeepMind's Formal Papers repository [already records both results on Dec 5 2026](https://github.com/google-deepmind/formal-papers-2023/blob/757f8f1280e364a93317eb28f361555e720e9dca/arxiv/2307.01967/README.md#L32-L52). The [§6 scan theorem](https://github.com/google-deepmind/formal-papers-2023/blob/757f8f1280e364a93317eb28f361555e720e9dca/arxiv/2307.01967/Papers/arxiv_2307_01967/GeneralKTheory.lean#L528-L544) uses its own family. The [OV reduction](https://github.com/google-deepmind/formal-papers-2023/blob/757f8f1280e364a93317eb28f361555e720e9dca/arxiv/2307.01967/Papers/arxiv_2307_01967/OVReduction.lean#L681-L685) encodes every qualifying pair as a length-three MAW. Its [conditional theorem](https://github.com/google-deepmind/formal-papers-2023/blob/757f8f1280e364a93317eb28f361555e720e9dca/arxiv/2307.01967/Papers/arxiv_2307_01967/WordRAM/OVBarrierProg.lean#L1191-L1241) concerns a specific uniform deterministic Word-RAM hypothesis. The [Dec 8 README](https://github.com/google-deepmind/formal-papers-2023/blob/09f408b0d6873cef9935e7c48e509897f2ad6c49/arxiv/2307.01967/README.md#L63-L104) distinguishes the zero- and one-negative cases. I read the linked source declarations and commit history without rebuilding this external Lean project. The failure for three strings is unconditional for that scan. The broader hardness claim needs growing document count and a conjecture.

## Recommendations

* **separate.md.** Lead with independent orientations and the sum of input sizes. For example, listing the two local MAW sets costs quadratic time for two identical strings with distinct letters, even though their difference is empty. This excludes those simple combinations, without proving priority. Restrict the symmetric-difference claim to two documents or expressly define the predicate on more documents.
* **prescribed.md.** The positive count, filled paths, suppression of spurious negative bits and compact list products are the interesting combination. The selected EBF length variant follows fairly directly once the local paths and equal-name machinery exist. For fixed d, building every prescribed index separately recovers simultaneous masks with d-dependent constants but incurs the extra construction logarithm at the frozen revision. The alternating-pass revision removes this overhead. Avoid claiming a new membership predicate or an optimal exponent in r.
* **ebf_ov.md.** Cite [Kane & Williams, Sept 15 2017, Conj. 1.1 p. 2](https://arxiv.org/pdf/1709.05294v1#page=2) with the draft’s two-list and deterministic qualifications. The earlier MAW reduction needs absent cells. Complementing the membership bit also accepts nonminimal absent words and present non-EBFs, so this does not yield EBF hardness. The proposed separate or joint graph construction must realize many different lengths with near-linear compressed size. Replacing the supplied CDAWG by a short grammar would leave a gap. The stronger scientific point is the contrast between one preselected length and fast queries at every length.

**Search scope.** Web, arXiv full-text search, references and subsequent citations, GitHub source histories and [Gao's 2018 thesis, §2.6, pp. 17–19](https://kclpure.kcl.ac.uk/portal/files/103926817/2018_Gao_Jia_1335028_ethesis.pdf#page=32) on explicit suffix arrays. Search terms included generalized minimal absent words, minimal forbidden words, antidictionaries, specific words, extended special and bispecial factors, CDAWG, grammar compression, symmetric difference, orthogonal vectors and errata. A [public announcement of grammar-compressed single-text MAWs](https://www.linkedin.com/posts/olafylimanov_theoreticalcomputerscience-stringology-activity-7482686147459026944-7pkN) surfaced without a checkable manuscript in this pass. Obtain that text and the full SPIRE 2026 chapter before a priority claim. No source checked here establishes worldwide novelty.
