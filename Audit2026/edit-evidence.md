# Reproducing the edit and path audit · 31 December 2026

[Findings and dependency table](edits.md) · [Repair and checks](https://github.com/stoniah/parry-string-attractors/commit/d7b57ec9a2c7bf0a52faa43995fb3c8c47fb86ad)

## Sources and priority

Checked 30 December UTC. Searches covered BBWT and bijective transform sensitivity, additive versus multiplicative changes, conjugates, last deletion, block insertion, append, online construction, reversed factors, sliding windows, prefix stability, common subsequences, relative compressed indexing and multi-string BWT. The search included web and arXiv results, references in primary papers and the following comparisons.

* [Jeon and Köppl, 25 March 2025, §7, Lemma 37 and Theorem 10](https://www.mdpi.com/2227-7390/13/7/1070) give $6k-12$ and $8k-17$ for a binary family before and after last deletion. Reverse for append. Duplicate the resulting singleton smallest letter for the alternative final symbol, and prefix arbitrary copies of the largest letter for length padding. These operations preserve the gap up to one. The logarithmic sentence after Theorem 10 conflicts with the formulas. Theorem 12 treats a third letter. At $k=6$ we independently reconstructed Lemma 36's length-66 word. Original, truncation, duplicate and third-letter outputs have 24, 31, 31 and 34 runs respectively. The last differs from 36 predicted by Theorem 12. The formulas match for $7\le k\le16$ here. A finite discrepancy leaves the asymptotic precedent intact.
* [Badkobeh, Bannai and Köppl, 2024, Lemma 1 and Theorems 1–2, pp. 3–5](https://arxiv.org/pdf/2406.16475) and [Bannai, Köppl and Lipták, 2025, §§5.3–5.4](https://drops.dagstuhl.de/storage/01oasics/oasics-vol131-manzinis-festschrift/html/OASIcs.Manzini.2/OASIcs.Manzini.2.html) treat compression relations and ratios. Passage through a least rotation is known. Additive B1 does not settle a worst ratio.
* [Inenaga, Hexagon v2, 22 December 2026, Lemma 4 p. 7, Theorem 14 and Eq. (15) pp. 16–18](https://hexagonmath.org/pdf/2612.04353v2#page=16) gives ordinary single-edit survival with a refinement in the initial run count. The retrieved PDF had SHA-256 `b4eae39600536a023d872143746571d5073002b7410a5ece1a1d547826626cf2`. [Version and provenance record](priority.md#hexagon-provenance-and-scope) distinguishes v1 Theorem 18 and the unrelated [arXiv record](https://arxiv.org/abs/2612.04353). The ordinary slide upper bound follows by two edits. Individual estimates do not supply a repeated lower bound.
* **Direct consequence check.** For ordinary U, reverse $P$ to $W$ and discard the first start. A possible different-label inversion in any continuation forces the pair of mismatch indices $\ell_s,s+\ell_s$ in Eq. (15), with $\ell_s$ the LCP with the suffix at offset $s$. Cover every such pair, even unrealized ones. Delete indices below $h=\lceil\sqrt p\rceil$, group the remaining offsets in spans of $h$, and apply Lemma 4 for at most three indices per group. This costs $O(h+p/h)$ once for all extensions. The ordinary statement is therefore close prior work. For BBWT the fresh maximum and clipping still have to account for exact external cycles. Even there the mismatch approach looks adaptable by reversing each helper and grouping offsets. We give a self-contained reduction to the weighted estimate instead.
* [Giuliani et al., June 2025 revision, Props. 32 and 40](https://arxiv.org/pdf/2404.10426#page=22) already give ordinary square-root examples. See the [earlier comparison](sensitivity-evidence.md) including the [thesis](https://iris.univr.it/handle/11562/1105526), [relative indexing](https://pmc.ncbi.nlm.nih.gov/articles/PMC5956352/) and code. The present pass located the thesis record without a fresh full-text review.
* [Online RLBWT, 2017, p. 2](https://arxiv.org/pdf/1704.05233#page=2) supplies the sentinel update. [Online BBWT indexing, 2019, p. 3](https://koeppl.github.io/bin/paper/cpm19indexing.pdf#page=3) processes factors. [Köppl and I, November 2026, Theorem 3.2 and Example 3.3, pp. 3–4](https://arxiv.org/pdf/2611.02969#page=4) explicitly distinguish intermediate transforms from suffix BBWTs. Also checked [BBWT construction code](https://github.com/mmpiatkowski/bbwt). No direct match surfaced for the full additive scale, cumulative path orders in BBWT or the exact per-letter script budget. Priority remains unresolved.

## Checks

Python 3.11.12 and Lean 4.19.0, release 6caaee842e94. Run from a checkout containing both revisions.

```sh
set -eu
d=$(mktemp -d)
git archive 8b4ed35e61150421ddb1f35dd9f5d742b9e74452 BBWT lean-toolchain | tar -x -C "$d"
(
  cd "$d"
  for f in BijectiveSensitivity EditWindow Oscillation SuffixPaths; do
    lean -t0 -DwarningAsError=true "BBWT/notes/$f.lean"
  done
  for f in bijective_check edit_window_check oscillation_check suffix_paths_check prepend_check; do
    python3 -B "BBWT/notes/$f.py"
  done
)
sh check.sh
python3 -B -m Audit2026.selector_check
```

The four frozen files import Std. Clean runs and the full project suite passed. No placeholders or new axioms found in the four files. Their printed dependencies are subsets of propext and Quot.sound. The literal example needs neither. [Universal.lean](Universal.lean) also uses Classical.choice. It proves equality of projected spellings for sorted permutations satisfying the short-edge and far-modal hypotheses. No proof derives the complete selector or asymptotic theorems from the transform definitions.

* Frozen drivers reproduced 6,596 sweep trials, 99 quartets and 154 windows per convention, 7,923 packing words with 1,722 reports and 1,169 crossings, and 29,347 online updates. The shared-tail prototype uses character codes for digits and cannot exercise unbounded alphabets. The deepest examples checked are smaller than the asymptotic construction's minimum depth.
* [First oracle](edit_check.py), least suffix peeling and literal periodic keys. Binary prefixes through 8 with binary continuations through 4, every pair of sites through length 6, and 100 larger words of lengths 10–94, seed 310122. It checked 49,023 continuation and 46,528 replacement projections, 450 prescribed-length losses, 8,688 script replays, 1,142 reports and 1,202 close-end pairs on one cycle. Two pairs had distinct ends, including `00112100012112101` reduced from seed 8171. It checks alphabet relabeling, finite-key and unrestricted-ID mutations, sentinel placements and filtered binary and ternary gains.
* [Second oracle](envelope_check.py), longest Lyndon prefix and enlarged old-cycle pool. 64,386 binary and 43,680 ternary extension pairs, 1,000 randomized pairs at seed 17091, 405 padded phase drops, ID reversals and the original pool mutant.
* [Third oracle](selector_check.py), adjacent Lyndon merges. 122,760 extension comparisons, 143,758 replacements, 7,500 randomized and periodic comparisons at seed 170903, 86,955 emitted-position checks and 500,995 depth cases. Restoring start zero and treating starts as predecessor positions both fail.

These are countable checks with overlapping inputs. The literal sorts and enlarged-pool simulation supply no timing evidence for the efficient algorithms.
