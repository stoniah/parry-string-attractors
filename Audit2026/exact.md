# Exact lengths and joint document masks · referee report

31 December 2026 · [Frozen source](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/ExactLength) · [Changes](https://github.com/stoniah/parry-string-attractors/commit/fd1096244d26168362722ff3f3399930825b07bc) · [Stronger statements and proofs](../ExactLength/adaptive.md) · [Queue](queue.md)

**Revise and pursue the compressed upper bounds.** The most interesting result is now the expected linear construction for all membership masks when the observed alphabet is bounded and the number of documents can grow within a word. The power-set scan disappears. For a growing alphabet, the exact-length solution uses the smaller orientation and avoids expanding a potentially quadratic set of pairs. For one MAW mask a recent circuit theorem improves the exponential factor substantially. All of these statements assume a supplied graph for fast preprocessing. The single-word retention theorem alone needs no graph input.

## Independent initial records

These were separate model reviews, with the first assessments recorded before comparison.

* **Statement first.** Derived a tree of primary paths with colored leaves for secondary incoming blocks. Left colors at a center are the distinct subtree colors, with masks obtained by union. Virtual trees per color compress the propagation to paths. This supported the expected-time result and suggested charging per distinct mask. The initial predecessor lookup for document markers needed a repair by a descending block scan. Deterministic linear construction was left open.
* **Proof and cost.** Defended the original three index bounds conditional on the RAM and valid graph. Found the Python equality problem and an unstated topological numbering precondition. Checked the OV encoding independently of its Lean statements.
* **Prior art.** Identified SPIRE 2018 before reading the draft. Flagged prior code for the negative result, then traced it to 5 December. Two further reviewers attacked the changed path grouping, delay and target table independently. Neither found an output or cost counterexample. These reviews do not constitute external peer review.

## Decisions by theorem

Here $e$ is joint graph size except in the single-word row. Time includes expected construction from that graph where specified. Space is in words. Queries use static dictionaries. Evidence identifiers below refer to reproducible runs.

| Statement | Mathematics | Cost verdict | Tests | Lean | Originality and importance | Action |
|---|---|---|---|---|---|---|
| Single word, exact MAW and EBF length at least two | Defend with ordinary alphabet equality | $O(1+e_{\min})$ retained, $O(1+z)$ query, constant workspace and optional constant count | S, I | Informal | Moderate for unbounded alphabets, close to IWOCA decomposition | Revise |
| All nonzero joint masks, including singletons and symmetric difference | Defend | Original $O(e3^d)$ valid, improved $O(e+\sum_X\rho_X\lambda_X)$ time and space | G, J, A | Informal | Strongest candidate for compressed preprocessing, priority open | Pursue |
| One nonempty MAW target fixed before indexing | Defend | Original $O(e2^{\lceil r/2\rceil})$, now $O(e3^{\lceil r/4\rceil})$ implemented, $O(e1.2^r)$ via Ye | J, T | Four-bit lists and shared tuples only | Useful application, prior partitions dominate the small table asymptotically | Separate practical and theorem versions |
| Constant delay, all preceding queries | Defend after changing the traversal | Worst case including start and end, constant auxiliary words, unordered descriptors | A, T | Informal | Technique known, useful query refinement | Include as corollary |
| Failure of the specified general-mask scan | Defend under the marker convention below | Quadratic discarded work even with zero answers | O | No local proof | Prior refutation | Cite only |
| OV obstruction, even at length two | Defend as a conditional result | Uniform deterministic fixed exponent savings excluded under low-dimensional OVC | O | Structural core only | Prior barrier, length-two variant of secondary interest | Narrow |

## Dependencies checked against original line numbers

| Claim and location | Critical check |
|---|---|
| S, README.md 15–35 | Two incompatible witnesses force a maximal repeat, allowing boundary contexts. A nonempty repeated center has a real right extension. One extra right boundary per such center and two root edges preserve the orientation bound. Deleting the first letter of a nonshortest label preserves its end set even through subsequent extensions, impossible for a row over a center. Thus explicit rows inject into vertices and each implicit row begins its edge at the shortest tail label. Comparable charges on one edge include all intermediate centers with real continuation. A fixed row can continue into at most one child. |
| S, README.md 37–67 and index.py 10–213 | Break depth ties by list index. Clipping nearest-smaller neighbors to the requested interval gives the Cartesian subtree. Of two interior neighbors the larger key is the parent. RMQ on each side gives children, and the incoming edge determines the return action. A threshold failure prunes. Only productive lengths, centers, intervals and groups are stored. Two real left extensions cannot both occur only at the final position. This pays for every visited EBF center. Slow construction and retained space are distinct. |
| G, Transversals/compact.py 28–57 and containment.py 11–40 | Equal right languages identify end sets by remaining lengths. Labels are nested suffixes with no intermediate lengths missing. Incoming intervals partition by determinism. For shortest $P_v=aY$, $Y$ is the longest label of its state, else all $Y$ would be preceded by $a$. Extend $P_v$ along an arbitrary edge to $w$. If the result is shortest at $w$, deleting $a$ reaches the longest label of its suffix link, so inherit that anchor. Otherwise deleting $a$ reaches the preceding incoming interval's maximum, so use its tail as anchor. The link of $v$ is an explicit primary ancestor of the anchor at depth $m_v-1$. The sink minimum is one, excluding inheritance there. Reverse DAG order and a depth dictionary suffice. |
| J, collection.md 30–60 and collection.py 32–165 | Each descending sink block covers consecutive starts inside one real tail occurrence, except root singletons. Only root delimiters advance the document, including empty documents. Union masks in reverse order. For edge length $t>1$ from $u$, the allowable center lengths are $m_u$ through $m_u+t-2$. The preceding interval or suffix-link parent gives the deepest proper center prefix. Exclude the link of $u$ and higher ancestors. A delimiter-initial edge out of internal $u$ fails this cut before looking up its real mask. A final forced delimiter produces one empty explicit row. The unique locus makes the enumeration injective. |
| J, collection.md 64–74 and collection.py 167–245 | Subtract paths starting at the child to count crossings. Two occurrences suffice in testing repeated document bits. Present entries follow the same order as the column buckets. At most one extra gap per bucket beyond present cells. Summing $2^{\lvert L\rvert}$ over masks gives $3^d$. The [replacement](../ExactLength/adaptive.md) runs gaps down columns and merges only positive child counts. Enlarging an enclosing interval cannot introduce passing objects outside the subtree. A failed descendant never revives above. |
| T, collection.md 76–92 and target.py 15–104 | Either balanced halves or an exact partition yields one common key for a compatible pair. A present cell must still be inspected even if its raw intersection exceeds the target. For an eligible path with a negative bit the forced column shares that bit. The equal-target case skips its continuation separately. Bottom minus excluded-ancestor counts on a subtree agree with the floor test. Snapshot only populated column keys. Sorted holes charge once per compatible present cell. |
| O, masks.md 7–29 | With spacer above all ordinary letters and markers last, each tested row has $i$ rejected candidates before its first match. The replacement last document $m$ removes even a possible terminal transition at row 1. In the OV reduction guards block the spacer and same-side missing pairs. Distinct indices in the positive text exclude longer answers. Every orthogonal pair gives the reverse bigram and also the forward one except across the junction. Total length before padding is $4m+D(D+1)/2+2s$ for $s$ set bits. The extra all-spacer documents add polylogarithmic length. A timeout past the guaranteed zero-output budget implies YES. |

A failure of G would remove the fast joint build claims, leaving the single-word space proof. Failure of the partition transfer would leave the original split. Failure of alternating output would leave the total query guarantee. No claim is made here for separate graph inputs, spelling time, arbitrary-precision masks in constant time, or a randomized OV lower bound.

## Corrections and unresolved issues in descending order

1. **High editorial risk.** An unqualified exact-length novelty claim fails. The comparison below narrows the candidate contribution. For the strongest target exponent, a direct proof or independent verification of Ye's preprint would increase confidence. The table version is independent.
2. **Implementation defect, repaired.** Let `x = float("nan")` and treat repeated references to that object as one letter as Python containers do. On `(0,x)` the frozen reporter can emit the present pair. Repairing only the skip test still fails on `(0,x,x)` at a child comparison. Match identity in both places and specify ordinary equality and consistent hashes. Arbitrary pathological comparison functions are outside the model. The abstract theorem survives.
3. **Interface, repaired.** Interchanging internal IDs of the padded unary text `#aaa$` produced a TypeError. The class now checks topological numbering. A standard linear renumbering suffices. Extra singleton codes can coincide numerically with internal delimiter codes. They refer to disjoint input and output namespaces.
4. **Open implementation gap.** Python dictionaries do not provide the theoretical worst-case query guarantee. A RAM implementation needs static perfect hashing and packed iteration, with randomized build. A measured implementation of those primitives would settle engineering claims. No performance inference from rebuilding a trie is warranted.

## Reproduction

Run at [fd10962](https://github.com/stoniah/parry-string-attractors/tree/fd1096244d26168362722ff3f3399930825b07bc) from the root with CPython 3.11.12 and Lean 4.19.0.

```sh
export PYTHONPATH=.
python3 -B Audit2026/exact_graph.py
python3 -B Audit2026/exact_interface.py
python3 -B Audit2026/exact_all.py all delay mutate
python3 -B Audit2026/exact_target.py
python3 -B ExactLength/check.py --extended
python3 -B ExactLength/charge.py
python3 -B ExactLength/collection_check.py --extended
python3 -B ExactLength/masks_check.py
lean -DwarningAsError=true ExactLength/Tiles.lean
```

To repeat the frozen checks in isolation, set `root=$PWD` and run the following. Repeat the last four Python commands for S, J and O in the extraction too.

```sh
tmp=$(mktemp -d)
git archive 8b4ed35e61150421ddb1f35dd9f5d742b9e74452 ExactLength Transversals | tar -x -C "$tmp"
cd "$tmp"
PYTHONPATH=. python3 -BP "$root/Audit2026/exact_interface.py" --original
lean -DwarningAsError=true -o Orthogonal.olean ExactLength/Orthogonal.lean
printf '%s\n' 'import Orthogonal' '#print axioms MaskOV.uniqueOverlap' '#print axioms MaskOV.selection' '#print axioms MaskOV.backwards' '#print axioms MaskOV.nonempty' > Probe.lean
LEAN_PATH=. lean Probe.lean
```

* **S, J, O.** Frozen and revised checks passed 79,824 small and 2,000 random range tests, 142,418 words in both orientations and modes, 26,443 charge checks, then 26,443 / 46,113 / 7,067 one-, two- and three-document collections plus random cases. The 2,079-edge Zimin instance returned 1, 1 and 77,592 for documents of length $3\cdot 2^{60}-1$. The OV oracle tested 8,208 instances. Both scan guards yielded 28, 120, 496 and 2,016 discarded comparisons.
* **I, G.** 6,560 word-orientations over zero and two distinct NaN objects gave 6,280 MAW and 2,892 EBF discrepancies before repair, zero afterward. Literal end-set graph construction, seed 30122026, covered all binary words up to seven split into one to three parts, plus 400 random collections. Checked 9,871 graphs, 31,905 internal vertices and 140,931 edges. Dropping anchor inheritance, shifting the neighbor and replacing shortest depth by longest were all detected.
* **A.** Seed 1039441. An independent minimized suffix trie and literal per-document factor sets tested 11,323 ordered binary collections through total length six, 267 random or structured cases and 16 further families including 31–64 documents. Both orientations, shuffled rows and delimiters, two extra letters, exact and unrestricted lengths, counts, duplicates and spelled results. Checked 1,257,770 + 99,764 + 6,056 queries, sampling absent masks at large $d$. In the latter two batches observed 101,439 + 31,784 column scans, exactly the independently computed sum of degree times distinct row masks. Child merges and explicit cell visits stayed within their charges. In 1,607,764 clipped walks the maximum blank run was six and the terminal maximum four. Six grouping mutants and an entry-only walk were detected. The last still produced correct results but incurred 63 trailing blanks on 64 increasing keys.
* **T.** Seed 231207. A second trie and literal oracle checked 545 collections, 12,066 prescribed indexes and 129,234 queries. Exhausted 349,525 spaced mask pairs for zero through nine negative bits. Counted 1,118,178 copies and 8,345 common-key lookups. Removing holes emitted 00 on 00. Removing forced exclusion emitted 01 on 01. Dropping stop subtraction gave count five instead of four on 001 and 0012 at mask 2 despite correct reporting.
* **Formal scope.** The frozen Orthogonal lemmas assume separated coordinate documents and use membership as bits. Only `propext` was reported. They omit serialization, singleton handling and the conditional time argument. The new [Tiles.lean](../ExactLength/Tiles.lean) checks the finite table and inducts on arbitrary lists of block pairs using `propext` and `Quot.sound`, with no placeholders or native decision oracle. Neither verifies Python, packing, paths, RMQ or the whole index. Optional discovery with Z3 4.15.4 via `python3 Audit2026/tile_search.py 4 3` reproduces the table independently of the Lean proof.

## Priority and direct consequences

[Primary-source comparison](exact-priority.md) gives theorem locations, version dates, citation and code history and remaining uncertainty. In particular alternating traversal is standard, and prior circuit bounds already beat the four-bit exponent. The open question for priority is the combination with compressed construction and productive exact-length queries.
