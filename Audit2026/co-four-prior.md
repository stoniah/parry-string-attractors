# Four witnesses for globally shortest failures · 31 December 2026

**Priority verdict.** I found no earlier sharp four-transversal theorem or linear construction in the sources checked. The credible contribution is the word-specific reduction to a sparse conflict graph, including why the first occurrence of a letter matters. Credit the coloring method separately. This is a bounded search, not evidence of worldwide priority.

| Earlier work | Comparison |
|---|---|
| [Kempa et al., ESA 2018, Thm. 18, p. 52:8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol112-esa2018/LIPIcs.ESA.2018.52/LIPIcs.ESA.2018.52.pdf#page=8) and [Mantaci et al., 2019, §5, PDF p. 6](https://ceur-ws.org/Vol-2504/paper8.pdf#page=6) | The first tests one supplied set through length k. The second studies words admitting an alphabet-size attractor. Neither chooses a bounded family of failing sets covering every shortest missable type. |
| [Meagher, PhD thesis, 2005, ch. 5, p. 65](https://www.site.uottawa.ca/~lucia/grads/karen/KarenThesis.pdf#page=76) | Graph covering arrays demand all symbol pairs at adjacent coordinates. Here each target prescribes allowed sets of positions for individual letters. |
| [Damaschke and Muhammad, 2013, Thm. 2, author PDF pp. 5–6](https://www.cse.chalmers.se/~ptr/gtstr.pdf#page=5) and [Hallé, La Chance and Gaboury, 2015, §3, Fig. 2, Thm. 3 and Cor. 1](https://doi.org/10.1007/978-3-319-25945-1_4) | Covering partial assignments by complete tests via conflict coloring is established. Pairwise compatibility suffices for conjunctions of fixed values. The latter paper explicitly warns of failure for general conditions. |
| [Matula and Beck, 1983, pp. 417–427](https://doi.org/10.1145/2402.322385) | Once 3-degeneracy is proved, low-degree deletion and reverse greedy four-coloring in linear time are standard. Maximum degree four alone would allow a five-clique. |

**Why the combination is insufficient.** In `010203123`, the globally shortest failures `01`, `02`, `03` are pairwise jointly missable. Choose the 0 at the remaining block and mark the final 123. All three together cover every 0. A graph encoding only actual pairwise incompatibilities thus loses constraints. A proof must justify additional conflicts or another way to guarantee a common choice. It must also justify interior-letter choices and exclusion of a degree-four core.

**Sharpness check.** In `01213230`, the unique bigrams `12`, `21`, `32`, `23` are individually missable. The first pair forces opposite choices of 1, the last pair forces opposite choices of 3, and the two pairs force opposite choices of 2. Hence four separate witnesses are necessary. The zero-based rows (in letter order) `(0,1,2,4)`, `(0,1,2,6)`, `(0,1,5,4)`, `(7,3,5,4)` suffice for all seven bigrams.

Search terms included alphabet-size and minimum attractors, shortest uncovered factors, transversals, forbidden transitions, graph covering arrays, group testing, partial vectors and existential test constraints. The result merits presentation as a sharp application alongside the shortest-factor algorithm, conditional on its proof and the sparse reduction.
