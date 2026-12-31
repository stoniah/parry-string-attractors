# Independent prior-art check of the compact transversal claim

2026-12-31 UTC. Statement-only pass on the supplied claim about a two-sentinel CDAWG with unsorted arcs supplying destination, first letter and length. I did not consult the manuscript or earlier reviews. The scope is literature and direct implications. Correctness, Lean and implementation require separate checks.

**Decision on novelty.** Narrow to the deterministic linear-in-edges computation from this sparse input, particularly the classification of all tied shortest failures and the exact complementary position counts and marks for one of them. I found substantial prior results on the constituent parts. I found no checked source proving the complete conjunction. Priority remains open. If the time bound holds, this looks like a specialized compressed-algorithms contribution. A reusable reconstruction primitive would broaden its significance.

## What prior results give

| Source and pinpoint | Actual input and result | Consequence for this claim |
|---|---|---|
| Kempa, Policriti, Prezza and Rotenberg, [ESA 2018, Lemmas 16–17 and Theorem 18, pp. 52:7–8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.52/LIPIcs.ESA.2018.52.pdf#page=7) | Explicit string, supplied position set, length bound. Linear-time verification in one of their space tradeoffs. Tests suffix-tree edge representatives. | Set k to n for full verification. Quantifying over transversals by enumeration gives no compressed time guarantee. |
| Béal, Crochemore and Romana, [v1 10 Sep 2025, v2 9 Oct 2026](https://arxiv.org/abs/2509.08503), [v2 §3, Lemma 2 and Propositions 3–4, pp. 5–8](https://arxiv.org/pdf/2509.08503v2#page=5) | DAWG with prefix states and suffix links, fixed marks. Compare the minimum distance to a preceding mark against the **shortest** representative length. Linear in text length given the automaton and attributes. | The shortest-class reduction is established. Changing the quantifier over marks requires a new calculation. The 2026 revision postdates DCC. |
| Faro, Köppl and Marino, [DCC 24–27 Mar 2026, proceedings start p. 391](https://datacompressionconference.org/Programs/DCC2026Program.pdf#page=9), [author copy §§4–5, pp. 5–7](https://koeppl.github.io/bin/paper/dcc26attractor.m.pdf#page=5), [DOI](https://doi.org/10.1109/DCC66757.2026.00047) | A supplied pattern attractor is tested on windows. §4 explicitly inspects every character and charges O(m) time, using e for nodes there. §5 Theorem 1 uses e for maximum edges across windows. | Prior CDAWG verification language must be acknowledged. Neither the fixed-set problem nor its claimed bound gives the present result. Avoid dependence on their propagation step, discussed below. |
| Faro, Marino and Pavone, [7 Oct 2026, v1, Definition 3.1 and Proposition 3.2, p. 7](https://arxiv.org/pdf/2610.10950v1#page=7) | Arbitrary finite words admit a reduction to hitting the inclusion-minimal occurrence coverages. Their explicit classification concerns Thue–Morse words. | The universal decision criterion below follows at once. The general reduction supplies no O(e) construction or shortest-length promise. |
| Inenaga, Mieno, Arimura, Funakoshi and Fujishige, [v1 28 Feb, v2 29 Apr, v3 19 May 2024](https://arxiv.org/abs/2402.18090), [v3 Lemmas 7–8, pp. 10–11](https://arxiv.org/pdf/2402.18090v3#page=10), [Lemma 3 and §3, pp. 5–6](https://arxiv.org/pdf/2402.18090v3#page=5) | At most e_min occurring nontrivial minimal rare words (MRWs), each represented by an edge, using the shortest parent string and the first letter. Output-sensitive enumeration from prepared storage. Their extraction method uses suffix links and a grammar. | This bounds the candidate family directly. An output-time guarantee after preprocessing does not bound preprocessing from the bare graph. Descriptor output and literal extraction have distinct costs. |
| Arimura et al., [4 Aug 2023, v1, pp. 3 and 6, Lemma 3.1](https://arxiv.org/pdf/2308.02269v1#page=6) | Linear preprocessing for path lengths, shortest first symbol and number of paths to sink. Their model includes suffix links, and their incoming-edge sorting discussion invokes additional access. | Frequencies and leftmost positions given the candidate arc are standard path statistics. The reconstruction of suffix links remains a separate question. |
| Belazzougui and Cunial, [CPM 2017, Properties 2–3 and representation discussion, pp. 7:5–7:7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol078-cpm2017/LIPIcs.CPM.2017.7/LIPIcs.CPM.2017.7.pdf#page=5) | Incoming subintervals partition a CDAWG class. Reverse traversal in a particular incoming order enumerates suffixes in text order. First symbol and extension length are established arc fields. Their augmented representation also stores navigation data. | The order exists mathematically. An algorithm needing this order must construct it within the claimed bound or bypass it. |

## Direct implications and challenges

For each real letter a write A(a) for its positions and C(x) for the union of occurrence intervals of x. A transversal avoiding x exists precisely when every A(a) has an element outside C(x). The choices are independent, so the count is the product of the complement sizes. From Proposition 3.2 above all transversals succeed exactly when the inclusion-minimal coverages equal the family of letter classes. Indeed, each minimal coverage must then contain some whole class and hence equal it, and every letter class contains a minimal coverage. This argument alone gives neither the length-minimizing representatives nor the compressed counts.

If a shortest bad word of length at least two has the same frequency as its one-letter truncation at either end, every occurrence of that truncation extends to an occurrence of the word. Its coverage is a subset, contradicting shortestness using the same missing marks. Length one is impossible. Thus shortest bad words are occurring MRWs. Padding preserves frequencies for real factors. Only real candidates should be tested. Lemma 7 above now limits the possibilities and gives an elementary superset even without links. For each arc u to v try the shortest path to u followed by the arc's first letter. The path length plus one gives the candidate length. In the compact suffix automaton every such occurrence continues along the remainder of the arc, and continuations correspond to paths from v to sink. Hence the number of these paths gives frequency, and the maximum remaining path length plus arc length plus the shortest distance to u gives the longest matching suffix length, determining the leftmost start after the sentinel offset. These are topological dynamic programs. **The nontrivial gap in this proposed prior-art combination is testing coverage and producing counts/marks within the same budget.**

Two reproducible checks, using one-based positions.

* In aabb with marks {1,4}, aab crosses mark 1 but ab has only the occurrence [2,3]. Both have end-position set {3}. This falsifies the general suffix-coverage implication and the existential interval test as phrased in §§3–4 of the DCC author manuscript. It does not refute every possible fixed-set CDAWG algorithm.
* In 00010 the shortest bad factor 00 starts at 1 and 2. Its coverage contains three zeros, leaving position 5 and the one at 4. Multiplying frequency by the number of zeros in the factor would predict zero allowed zeros. This case was found by a definition-based search under Python 3.11.12 through binary words in length and lexicographic order, stopping at the first shortest bad factor with overlapping copies. The case is a test of a shortcut, not a finding about the audited implementation.

Reproduce the overlap example in Python 3.11.12 with the following equivalent bounded search.

```python
from itertools import product
for n in range(2, 6):
    for w in product('01', repeat=n):
        classes = [{i for i, x in enumerate(w) if x == a} for a in set(w)]
        for d in range(2, n + 1):
            occ = {}
            for i in range(n - d + 1):
                occ.setdefault(w[i:i + d], []).append(i)
            bad = False
            for x, starts in occ.items():
                cover = set().union(*(range(i, i + d) for i in starts))
                if any(A <= cover for A in classes):
                    continue
                bad = True
                if any(j - i < d for i, j in zip(starts, starts[1:])):
                    print(''.join(w), ''.join(x), [i + 1 for i in starts])
                    raise SystemExit
            if bad:
                break
```

### Suffix links and scope of the search

[Senft's 2013 doctoral thesis, Claim 2.22, PDF p. 28 and Ch. 5](https://dspace.cuni.cz/bitstream/handle/20.500.11956/52913/140028117.pdf?isAllowed=y&sequence=1#page=28) describes where explicit links lead and how to simulate implicit links during text construction. [Tsuruzono, Arimura and Inenaga, 2 Jul 2026, v1, Lemma 4 p. 8 and Theorem 1 p. 12](https://arxiv.org/pdf/2607.01636v1#page=8) traverse Weiner links using a compressed suffix tree in a construction from BWT runs. Neither gives a direct linear-time suffix-link recovery theorem from the specified bare graph. I found no clear precedence for that exact reconstruction. A proof using incoming order needs to account for lengths as large as n even if the letters are dense. A counting sort on all lengths would cost O(n+e). This is a question to check in the proof, not an asserted flaw.

The [StringAttractors repository's advertised verifier and enumerator](https://github.com/toshikisaitoh/StringAttractors/blob/main/README.md) concern explicit inputs and counting/enumerating attractors. Even such a count could decide universality by comparing the number of attractors of size equal to the alphabet cardinality with the product of letter frequencies. It would not give counts missing one particular shortest word. Only the documentation was accessible here. The source revision and execution are unverified. Search terms included minimal coverage certificates, critical factors, shortest representative, universal letter choices, one occurrence per letter, minimal rare words, suffix links, Weiner links, CDAWG grammar, conversion and incoming order. This bounded search supports a narrow distinction from the works above. Global priority and a systematic forward-citation search remain open.
