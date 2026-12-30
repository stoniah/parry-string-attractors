# Rotation audit evidence · 31 December 2026

[Verdicts and dependencies](rotations.md) · [Frozen source](https://github.com/stoniah/parry-string-attractors/tree/8b4ed35e61150421ddb1f35dd9f5d742b9e74452) · [Repair and verification source](https://github.com/stoniah/parry-string-attractors/commit/32f5cfcdabea86c62154b826ead4a7532fb22bf7)

## Priority comparison

Searches on 30 December UTC covered optimal BBWT rotation, best conjugate, cyclic shift, run and cluster minimization, Lyndon-tree height, global eBWT, internal Lyndon factorization, pre-Lyndon words, periodic rank, wavelet suffix trees, substring BBWT access, BWT of powers, and batch BBWT construction. We checked versions, related papers, references, a thesis and public code. Negative search evidence is incomplete.

| Work | What overlaps and what remains |
| --- | --- |
| [Badkobeh, Bannai and Köppl, arXiv v1 June 24 and v2 August 19, 2024](https://arxiv.org/abs/2406.16475), [§4 pp. 6–7](https://arxiv.org/pdf/2406.16475#page=6) | Theorem 3 states the linear-time factorization **sizes** result. The proof splits a Lyndon word. The nearby subquadratic comparison concerns LZ77. The [2025 survey, §5.5 and open questions](https://koeppl.github.io/bin/paper/festschrift25bbwt.pdf#page=18) asks about minimizing over rotations for primitive input. |
| [Badkobeh, Bannai, I and Köppl, July 3, 2026, Theory of Computing Systems 70, 42, §4 Theorems 3–4](https://link.springer.com/article/10.1007/s00224-025-10235-w) | Strongest overlap. For maximum left/right Lyndon-tree height $h$, maintain changed entries in $O(nh\log n)$ time and $O(n)$ space, or track an active subsequence of a global eBWT in $O(nh\log\log n)$ time and $O(nh)$ space. The proof explicitly associates insertion and deletion times with factors. Even strictly increasing letters can have linear height. The new method stores only the cheaper lifetimes and ranks exceptional letters instead of paying by the total row history. |
| [Apuzzo thesis, chapter 4](https://github.com/TheFabbest/Lyndon-Factorization-of-Conjugates/blob/4f6e03b4e8eacfea07388abe02fe93c7bdac88f8/_chapters/4-open-questions.tex#L7-L55), January 2026, [Rust sweep, December 22](https://github.com/TheFabbest/opt-bbwt/blob/d9928a1a15f2f7cf79a9452a7d216945b319a7e0/opt-bbwt/src/optimal_bbwt/chain.rs#L1126-L1144) | Reusing order and predicting clusters are precedented. The [code documentation](https://github.com/TheFabbest/opt-bbwt/tree/d9928a1a15f2f7cf79a9452a7d216945b319a7e0#optimal-bbwt-and-conjugate-selection) acknowledges quadratic cases. A primitive-root minimizer answers a different question for powers, illustrated by `aabb` in F §4. |
| [Urabe et al., CPM 2018, p. 19:6, Lemmas 10–11](https://drops.dagstuhl.de/storage/00lipics/lipics-vol105-cpm2018/LIPIcs.CPM.2018.19/LIPIcs.CPM.2018.19.pdf#page=6) and [Amir et al., July 2020, §9.1 Lemmas 22–24](https://link.springer.com/article/10.1007/s00453-020-00744-0) | The decomposition into an initial power and a proper prefix is explicit. Internal factor queries already combine suffix factorization, clipping and recursion. Also [Kociumaka 2016, §3.1 and Corollary 6.1](https://arxiv.org/pdf/1601.08051#page=5) gives significant suffixes and grouped factorization. The proposed additional step is ranking and selecting **periodic rows across factors**. |
| [Babenko et al., SODA 2015, §§3.5.1–3](https://www.mimuw.edu.pl/~kociumaka/files/soda2015b.pdf), [Bannai et al., Information and Computation 2024, §4.5](https://koeppl.github.io/bin/paper/infcomp24bbwt.m.pdf#page=27), [Köppl and I, November 2026](https://arxiv.org/abs/2611.02969) | Finite suffix selection and output-sensitive substring RLBWT with sentinel, indexing a fixed BBWT, and batch construction of a transform, respectively. Neither the order of finite suffixes nor rank on one fixed transform directly supplies the periodic multiset of every substring. |
| [Biagi et al., TCS 1027, online November 2024, Lemma 1](https://iris.univr.it/retrieve/232f5f3e-c471-468a-91b5-94d997fda02e/1-s2.0-S0304397524006212-main.pdf#page=3) | Combining the duplicate and subsequence properties with the Lyndon cut immediately gives F §4. No separate priority claim. |

The full journal version materially changes the comparison. Neither height dependence nor clipping alone provides the sparse correction. We found no earlier matching uniform bound or arbitrary-substring BBWT operation set in these sources. The research contribution to test with outside reviewers is the combination.

## Reproduction

Run in a checkout containing the audit and its Git history. Use Python 3.11.12 with assertions enabled and Lean 4.19.0 (release 6caaee842e94). The audit used a clean archive and direct Lean calls with only `Std` imported.

```sh
set -eu
d=$(mktemp -d)
git archive 8b4ed35e61150421ddb1f35dd9f5d742b9e74452 BBWT lean-toolchain | tar -xf - -C "$d"
cp Audit2026/Trailing.lean "$d/"
(
  cd "$d"
  lean --version
  lean -t0 -DwarningAsError=true BBWT/notes/Optimal.lean
  lean -t0 -DwarningAsError=true BBWT/notes/RotationIndex.lean
  lean -t0 -DwarningAsError=true Trailing.lean
  python3 -B BBWT/notes/optimal_check.py --extended
  python3 -B BBWT/notes/rotation_index_check.py --extended
)
python3 -B Audit2026/rotation_oracle.py "$d/BBWT/notes"
python3 -B Audit2026/rotation_fast_check.py --extended
sh check.sh
```

* **Original checks rerun.** O reported 19,394 inputs and 145,722 shifts, 3,000 partition states, 95,794 exhaustive and 48,750 seeded ranks. R reported 6,689 inputs and 46,130 shifts, 3,048 views and 7,051 rows in its exhaustive view checks, plus 201 structured and seeded words. These are counts from their drivers, including repeated words across alphabets.
* **Independent [oracle](rotation_oracle.py), seed 20261231.** Peel the least finite suffix, expand rotations to the least common multiple of the two periods, sort and count directly. The oracle never calls the tested functions to form expected answers. Binary through length 7, ternary through 4, ten structured words, 36 seeded larger inputs. Across 420 cases and 4,416 shifts both profiles passed, including forced rebuilds, one-block updates, shifts of the input and order-preserving renaming. Checked 4,416 lifetime records, 6,954 substring views, 18,684 output slots, 427,293 interval ranks and 1,140 partition states with oversized and disconnected edits. Three mutations detected. Counting ties on `a`, losing the offset on `aa` and reusing a stale full key on `aababb` at cut five all fail. The last mutation gives five runs instead of three.
* **[Direct sweep checks](rotation_fast_check.py), seed 3102026.** Binary through length 9 and ternary through 6, eight structured and 40 seeded cases. All 2,162 cases, 16,517 shifts, 108,399 source ranks, 72,957 rectangles, 379,388 periodic comparisons, 287,424 endpoint counts and 164 power cases passed. Moving either endpoint threshold back one fails on `ab` at cut 1 or `abb` at cut 2 respectively.
* **Costs separately.** With the final default budget, $a^{510}bc$ used 36 blocks, 39,466 descriptors and 467 exact ranks. $a^{127}ba^{126}c$ used 18 blocks, 9,827 descriptors and 464 exact ranks. $(aabb)^{128}$ used 40 blocks and 22,132 descriptors without an exact rank call. These traces check code paths. The bound comes from the proof, with no speed comparison to optimized sweep code.
* **Lean boundary.** O's `minority` assumes shrink and refinement. `prependChain` assumes a recurrence. R's `lifetimeBound` assumes ordered active intervals fit. `difference` and `tieOffset` are arithmetic. The [previous modal proof](Context.lean) handles shift-invariant multisets. [Trailing.lean](Trailing.lean) uses actual lexicographic lists of letter ranks. It derives `firstTouch`, `leastSuffix` and `trailing` from Lyndon suffix order and factor inequalities. It neither assumes that the copy fits one factor nor proves CFL existence, LCE computation, progression search, selection, the algorithm or resources. All three builds passed. Printed axioms were subsets of `propext`, `Classical.choice` and `Quot.sound`, with no placeholders.
