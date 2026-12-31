# Referee audit · 30 December 2026

[Original revision](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452) · [Repair and verification code](https://github.com/stoniah/parry-string-attractors/commit/78889797440935cab1f21f0a93c2a23590d19182) · [Literature comparison](priority.md) · [Inventory](inventory.md) · [Queue](queue.md)

**31 December.** [Dynamic interfaces, earlier slot transfer, sparse tangent search and identical hulls](interfaces.md).

**31 December.** [Fixed-weight profiles, least periods and an independent count of excess copies](weight.md).

**31 December.** [Counting distinct profiles, rational ties and a priority correction](profiles.md). The earlier single-edit profile manuscript changes the originality assessment below.

**31 December follow-up.** [BBWT rotations and substring queries](rotations.md) · [Reproduction and prior work](rotation-evidence.md) · [Priority correction](rotation-priority-update.md) · [Four-thirds proof review](rotation/README.md) · [Bounded histories and maximizing lengths](epochs.md)

[BW-distance, breakpoints and many edits](sensitivity.md) · [Sensitivity sources and tests](sensitivity-evidence.md)

[Dynamic BBWT review](dynamic-bbwt.md) · [Verification and priority](dynamic-evidence.md) · [Correction to a scan in the ordinary suffix oracle](marks.md)

[Two-way diameter, Lean and multiplicity bounds](diameter.md) · [Ternary descent, periodicity and directed separations](descent.md)

[Edit sensitivity and paths](edits.md) · [Sources and checks](edit-evidence.md)

[Static run counting and matrix products](static-runs.md) · [Prior art](static-priority.md)

[Sparse forward diameter, parity and positive density](sparse.md)

[Four exceptions, gap codes and the maximum-rank bound](four.md)

[Fixed paths and all four-exception ranks](logic.md)

[Exact lengths and joint masks](exact.md) · [Prior work](exact-priority.md)

[Explicit document vectors and covers](explicit.md) · [Earlier work](explicit-priority.md)

[CDAWG products and unequal sizes](product.md) · [Earlier work](product-priority.md)

[Separate inputs, prescribed membership and EBF hardness](separate.md) · [Earlier work](separate-priority.md)

[Sturmian factors and extremal counts](sturmian.md) · [Earlier work and alternative indexing argument](sturmian-priority.md)

[Period-doubling prefixes, factors and pair distribution](period.md) · [Proof review](pd-proof.md) · [Priority and automaton extraction](pd-priority.md)

[Period-doubling triple counts, flanks and split maxima](triples.md) · [Proof review](tr-proof.md) · [Prior work and automatic counting](tr-priority.md)

[Parry prefixes, factors and pair counts](parry.md) · [Proof review](pa-proof.md) · [Priority](pa-priority.md)

[Universal success, binary repairs and ternary second scores](universal.md) · [Proof review](uni-proof.md) · [Priority](uni-priority.md)

[Minimal failures, appends and stream memory](basis.md) · [Prior work](bas-priority.md)

[Universal word counts and secondary terms](counts.md) · [Proof review](sh-proof.md) · [Priority](sh-priority.md)

## 1. What survives

**Revise and narrow the originality claim.** I would defend the joint maintenance theorem in the [revised manuscript](../DynamicBWT/README.md) as a deterministic data structure existence result, conditional on the published suffix array primitive. I found an empty-input defect, a batch encoding loophole and a gap in the explanation of the external interface. None changes the headline exponent after the repairs below. There is no measured sublinear implementation here. The reviews involved separate model instances, not outside peer review.

For a text of capacity $N$ over a polynomial-size ordered integer alphabet, use a unique least sentinel and sufficiently large logarithmic machine words. Near-linear setup and space suffice to maintain the BWT order, run count, length profile and normalized maximum. With $n$ one plus the larger text length, the worst-case update bound is $\widetilde O(\sqrt{nk})$ for a normalized disjoint-piece batch of cost $k$, including moves with no charge by moved length. The result gives cached $r$ and $\delta$, polylogarithmic queries for a length, letter access, rank, select or a run by number, and $O(r)$ reporting. Exact maximizing length is supplied only for nonempty input. The [original statement and encoding](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/DynamicBWT/README.md#L7-L19) should be read with those qualifications.

| Claim | Mathematics | Time and space | Experiments | Lean | Originality and scientific value |
| --- | --- | --- | --- | --- | --- |
| Context prediction on cycles | Pass, including multiplicity and arbitrary wrapping | Counting lemma, no search algorithm implied | Exhaustive small multisets represented by cuts, plus adversarial cycles | [Full modal bound in a shift-invariant row model](Context.lean) | A stronger constant follows from known entropy inequalities. A useful tool, weak as a standalone novelty claim. |
| LF boundary and gap identity | Pass including the out-of-range continuation | $O(r)$ events before consolidation | Direct factors and every depth compared | [Conditional algebra](../DynamicBWT/Profile.lean) | Static equivalence to PLCP intervals. Its use for local changes is more interesting. |
| Joint index with coordinate scan | Pass after the encoding and interface clarifications | Square-root batch theorem as above. Capacity space, no compressed-space guarantee | Checked records, scripts, ratios and slot changes. Backend performance untested | Only components | Reassess the charged batch guarantee separately. A [prior manuscript](profiles.md#additional-priority-correction) already includes internal moves for profiles. |
| Adaptive index | Pass as a hand proof | $\widetilde O(\min_{D\ge1}(kD+e_D))$ with the slope tree. The scan does not give this refinement. | Checked chosen scales and support values | A comparison of two lines only | Useful refinement. Prior online convex hull approaches reduce the novelty of the maximum step. |
| Single-substitution example, original §6 | Count and parity pass | Obstruction to enumerating every changed signed coordinate only | Original extended checks rerun | Parity conditional on formula | Informative limitation. No general lower bound for scalar queries. |

## 2. Defects and strongest objections

1. **High importance for the stated model, repaired.** [Original §3](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/DynamicBWT/README.md#L57-L71) asks for LCE and near-linear space beyond the explicit SA and ISA statement of Theorem 10.16. Finite-lifetime Proposition 10.15 counts queries too. The repair supplies reversible inverse-rank probes and bounds every legal execution branch. Independent skeptical review checked the reduction after the initial verdicts. The external data structure remains a cited theorem. A faithful implementation or formal refinement proof would test the remaining engineering risk.
2. **Medium, repaired.** An input list of arbitrarily many empty literals can have $k=1$ on empty text. Without a normalized encoding even distinguishing this from one nonempty literal can require reading the whole list. The theorem now requires nonempty literal chunks or charges separately for processing empty descriptors. The compressed batch result assumes this description is given. Constructing it from a long edit history has its own cost.
3. **Low, reproduced and fixed.** At the frozen revision `Index('', capacity=10)` gives output `$`, one run, $\delta=0$, witness 1. The same happens after deleting the entire text. There is no admissible positive length. The original [test line 37](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/DynamicBWT/check.py#L37) used the zero-extended count at the claimed length, masking the defect. The repaired model returns `None`, and both test suites now check the domain.

The strongest remaining objection is priority for the combined data structure. The elementary estimate, basic BWT queries and static profile representation already follow from prior work. The [source review](priority.md) identifies precisely what is left. The [earlier single-edit and move result](profiles.md#additional-priority-correction) narrows the comparison to additional operations and bounds. An optimized prototype would improve credibility but cannot establish priority.

## 3. Dependency audit

Line numbers refer to the frozen [dynamic note](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/DynamicBWT/README.md) and [implementation](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/DynamicBWT/index.py).

| Step | Check and consequence |
| --- | --- |
| [Periodic lemma, lines 38–46](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/BBWT/notes/optimal.md#L38-L46), dynamic 61–69 | Label a state by its emitted letter and take its successor along its own cycle. Shifting the whole list permutes its occurrences, even for equal cycles. Read the next $d$ letters after the state. Refining on the right permits the old guess. Extending on the left selects a positive submass, at most half if the realized letter was not selected. A tie is harmless. Summing log drops over the permuted states telescopes. The median argument costs a factor two by strict majority or at least half the group already lost. No irreducibility premise. |
| LF, 30–55 | The unique sentinel prevents two different rotations agreeing through a wrap. Removing a common first letter of an adjacent pair gives consecutive occurrences of that label in the last column, and conversely. Exactly the adjacent equal-label preimages cancel, giving the stated recurrence. Independently, within any prefix interval of $s$ rows and $q$ labels, subtracting $s-1$ adjacent pairs from $s-q$ consecutive equal-label pairs gives $1-q$. This explains the same signed threshold counts. Only one length-$j$ word uses the sentinel for $1\le j\le m$. At $j=0$ the algebraic formula has value one. Use the specified continuation and clamp direct out-of-range queries. |
| Mixed groups, 71 and 88–96 | A deep boundary lies in exactly one contiguous mixed bucket. Every transition touches a nonmodal slot, so at most $2e_D$ are reported. Prune subtrees by maximum, group the reported points in order and binary search the full prefix interval once per bucket. Sum run lengths by label including both clipped ends. Enumerate only nonmodal stretches. Failure after $2kD+1$ boundaries or $kD+1$ exceptions is sound. Doubling costs a geometric sum, and failure at $D/2$ bounds all smaller choices from below by monotone loss. Large homogeneous groups cause no scan in the claimed structure. |
| Rows and moves, 73–86, code 217–288 | Remove the first start and last $D-1$ starts of each retained block, every unmatched start, the sentinel and old exceptions on both sides. Every survivor keeps its predecessor and its first $D$ letters. For each sorted context one label remains, with identical multiplicity. Corresponding slots need not retain their source. Delete in decreasing old ranks, insert in increasing final ranks. Short blocks are wholly removed. Block handles prevent coordinate updates proportional to the moved length. |
| Dirty records, 98–118, code 149–182 | A predecessor can change only at the immediate successor or next equal label, apart from the edited slot. A never-dirtied gap still spans a different letter immediately after all deletions. If its endpoints then shared a context, every interior slot would have that context and the same surviving label, a contradiction. Both boundary and gap LCPs are thus determined before depth $D$. In `aaabaaa` to `aabbaaa` at depth one, the same endpoint slots have gap depths two then one. Checking only the final predecessor link fails. When the last intervening slot disappears the right endpoint is dirtied. |
| Navigation, 98–107, 155–157 | Subtree run counts combine by subtracting one for touching equal end labels. Descending with that same boundary correction locates a run by number. Parent pointers compare surviving sequence positions for each per-letter balanced tree. Rank comparisons may cost another log. A split or merge changes a constant number of linked run nodes. No need to rewrite a pointer on every slot of a split run. |
| Simple maximum, 124–134 | Deep gaps inject by right endpoint into deep boundaries. There are at most $D+4e_D$ coordinates. Choose $D$ of order $\sqrt{m\log(2m)}$. On a linear piece the ratio is $a+b/j$, monotone or constant. Check endpoints and clamp to valid lengths. This alone proves the headline maximum bound. |
| Adaptive maximum, 136–153 | Every left candidate has a strictly smaller index than every right candidate. For increasing integer slope the difference of the two maxima increases strictly, by bounding each change using its extreme index. The first winning integer is a valid bridge for all queries. Signed event mass stays $O(N)$ even between stages, so ordinates, shifts and thresholds are polynomial. Binary search for each bridge costs $O(\log^2(2N))$ per level with child support queries. For the final witness, distinct fractions with denominators at most $N$ are separated by at least $1/N^2$. Resolution $1/(2N^2)$ is sufficient. |
| External oracle and space, 59, 157 | See the [revised reduction](../DynamicBWT/README.md#3-finding-a-short-edit-script-for-the-output) and [space argument](../DynamicBWT/README.md#overall-resources). Inserting at the later endpoint plus the prefix length leaves both tested prefixes intact, even with overlap. Opposite probes reverse the rank comparison exactly on equality. Count all writes including allocation state. At most $5N$ permanent operations plus three temporary ones occur on a path. Two ordinary ropes, one frozen and replayed, avoid a bulk persistent snapshot release. |
| Binary staircase, 159–180 | Nonempty zero flanks can recur at an isolated one iff $a\le i$ and $j-1-a\le3(h-i)$ for some $1\le i<h$. Taking $i=a$ is best and yields the displayed floor in the stated range. The endpoint words and the all-zero word already occur. Parity alternation affects the representation even if its maximum stays fixed. |

The blind derivation used the shift permutation and the entropy chain rule before seeing the manuscript. It independently reconstructed the two pair types and proposed a hull for the maximum. A second reviewer inspected the actual local invalidations and slope tree. Both flagged the need for precise oracle accounting. The literature pass independently identified the stronger entropy constant. A fresh reviewer attacked the probe and lifetime repairs. A separate Lean reviewer checked the generality of the new statement. No reviewer checked a fast production implementation.

## 4. Reproduction

Use a full Git checkout with the original commit available. At the [repair revision](https://github.com/stoniah/parry-string-attractors/tree/78889797440935cab1f21f0a93c2a23590d19182) run from the root with CPython 3.11.12 and Lean 4.19.0, compiler commit `6caaee842e94`.

```sh
python3 -B Audit2026/oracle.py --original --extended
python3 -B Audit2026/oracle.py --extended
python3 -B DynamicBWT/check.py --extended
lean -t0 -DwarningAsError=true Audit2026/Context.lean
base=8b4ed35e61150421ddb1f35dd9f5d742b9e74452
scratch=$(mktemp -d)
git archive "$base" DynamicBWT BBWT/notes/Optimal.lean | tar -xf - -C "$scratch"
(cd "$scratch" && lean -t0 -DwarningAsError=true BBWT/notes/Optimal.lean && lean -t0 -DwarningAsError=true DynamicBWT/Profile.lean && python3 -B DynamicBWT/check.py --extended)
```

[The independent oracle](oracle.py) computes expected records by sorting full rotations and finding the previous occurrence of each output letter. It counts factors with sets. It loads only the target model from Git or the working tree. Both runs gave the same tallies except the expected empty-witness difference.

* All binary inputs through length seven and ternary through four, with all adjacent nonempty block swaps and insertions and substitutions using `a` and `b`, plus all deletions. Metamorphic checks cover reversal, letter renaming and the lower bound on doubling the text. Seed 374280 controls 400 additional rearrangements on periodic, clustered or random starting strings, including singleton partitions.
* 20,707 states, 20,331 edits including 11,171 block moves, 226,602 queried lengths, 124,242 support values, 1,128 adaptive comparisons and twelve empty states. The original extended suite separately reproduced 23,386 states, 22,767 edits and 154,689 queried lengths both before and after the correction.
* 10,926 cycle partitions including duplicates and nonprimitive cycles, with 167,590 depths. Tested alternating tie rules and the factor-two inequality by integer powers. Separately checked 262,148 probe comparisons including 109,912 overlaps.
* Six deliberately broken versions of the pinned implementation were detected. Omitting gap creation fails on inserting `b` inside `aa`. Omitting next-equal invalidation fails on appending `a` to `bab`. Omitting immediate-neighbor invalidation fails on appending `b` to `ab`. Keeping all exceptions fails on appending `b` to `abb`. Reversing the moment sign on prepending `b` to `a` escaped the initial end-result checks but fails a direct support query. Unit slope resolution survived the first small search. On `abbbaaabbbbbababa` it chooses $13/5$ instead of $8/3$.

**Formal boundary.** Clean builds of all three Lean files passed. The original `minority` assumed positive shrinking masses, halving and refinement. The new `AuditContext.modalBound` proves them from a finite state list whose image under shift is a permutation, with natural-number labels and any modal predictor. `existsModal` supplies one. A word partition is encoded by states at every letter and cyclic successor inside each block. This encoding and median sorting are informal. The proof uses only `propext`, `Classical.choice` and `Quot.sound` in its axiom report. [Profile.lean](../DynamicBWT/Profile.lean) assumes the two multiset permutations and distinct-count identity. Its bridge and staircase theorems are local arithmetic. There is no end-to-end Lean proof of the LF interpretation, dynamic update or asymptotic bounds.

[Compressed shortest certificates and four simultaneous witnesses](compact.md) · [Proof ledger](co-proof.md) · [Extension review](co-extend.md)

[Edge occurrence review, inverse growth and interval queries](occurrences.md)

[Arbitrary marks, linear-size balancing and bounded mark deletions](marked.md)

[Zheng's exposure question and two restricted bounds](exposure.md)

[Seven minima](seven.md) · [Repeated minimum runs](minimum-runs.md) · [Exposure through six minima](blocks.md) · [Largest rows and parity](tail.md) · [One-edge certificates](slots.md) · [BWT reconciliation](inv-bwt.md) · [Compressed indexes and attractors reconciliation](inv-other.md)
