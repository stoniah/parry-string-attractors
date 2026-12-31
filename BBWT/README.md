# Linear two-way diameter for the bijective Burrows–Wheeler transform

[Four-page research note](output/pdf/linear.pdf) · [LaTeX source](linear.tex) · [Lean theorems](Inversion.lean) · [Axiom audit](../BBWTAudit.lean) · [Path constructor](linear.py) · [Tests](verify_linear.py)

**Research draft, 30 December 2026.** Developed with OpenAI Codex. The results have not undergone independent peer review.

Let $B$ be the bijective Burrows–Wheeler transform, $I=B^{-1}$ and $R$ a one-position right shift. Each transform costs one, while rotations are free. Let $n$ be the length of a nonempty word, and let its least letter $a$ occur $k$ times.

* Sorting takes at most $2(n-k)$ transforms.
* Any two anagrams are connected by at most $4(n-k)$ transforms. The bound is uniform over all ordered alphabets. The construction produces explicit moves deterministically. With a linear-time BBWT implementation the full path can be found in $O(n^2)$ time on a ranked integer alphabet.
* The dependence on $n-k$ is optimal up to constants in the worst case when $n-k\ge 2$. Take all letters above the minimum to be distinct. The note gives the counting argument.
* Using only $B$ and $R$, two words are mutually reachable exactly when they are anagrams. Substituting forward powers for inverse steps can be expensive. The linear bound concerns two-way cost.

**31 December update.** A [multiplicity-sensitive bound](jumps.md) gives $O(q(1+\log(n/q)))$ two-way cost for $q>0$ letters outside the most frequent symbol. See the [Lean recurrence](Jump.lean) and [independent audit](../Audit2026/diameter.md).

For [Zheng's auxiliary graph](notes/exposure.md) we obtain distance at most three to exposure for a binary high alphabet and four when the maximum forms one run. The unrestricted question remains open here.

See the [follow-up results](notes/README.md) on two-step descent, restricted forward diameter and definability of bounded paths.

## The proof in brief

Rotate to put a minimum first. Suppose the current word is $avS$, where $S$ is the length-$t$ suffix of the sorted target. Start with $t=0$. Let $x>a$ be the next letter to place immediately to the left of $S$. Write $T=xS$.

Shift the leading $a$ to the end and invert the last column $L=vSa$. In the sorted first column the tail is $xS$. Stable occurrence matching sends each of the last $t$ rows to its predecessor in row number, including when $x$ equals the first letter of $S$. The row that maps to row $n$ has letter $a$. The resulting cycle segment spells $a\,\mathrm{reverse}(T)$. All rows of the segment after that $a$ carry strictly larger letters. None can start the cycle in its canonical reading. The segment therefore occurs as an ordinary substring of $I(L)$.

Cut immediately after this $a$, then rotate to start at the descending block. The word is now $\mathrm{reverse}(T)U$ with $U$ ending in $a$. The descending block supplies singleton Lyndon factors with the largest letters, so the forward transform is $B(U)T$. Its first letter is $a$. Each round has added a letter to the suffix, using two whole-word transforms. There are at most $n-k$ rounds. Reverse the second sorting path to join any two anagrams.

On the finite set of anagrams the transform is a permutation. If the orbit of a word under $B$ has period $q$, then $I$ at that word is $B^{q-1}$. This proves the forward claim.

## What was already known

Badkobeh, Bannai, I and Köppl posed the problem as [Conjecture 1 in Section 5](https://link.springer.com/article/10.1007/s00224-025-10235-w). The [survey of Bannai, Köppl and Lipták](https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.Manzini.2) describes inversion in Section 2, linear-time construction in Theorem 5, and reachability in Conjecture 21.

Yitao Zheng's [12 December 2026 preprint](https://doi.org/10.5281/zenodo.25117531) already proves reachability for every alphabet in Theorem 1. His Theorems 2 and 11 bound two-way diameter for a bounded number of repeated interior letters and give a randomized polynomial expected-time algorithm for a compact path description. His Section 7 asks for deterministic polynomial-time construction for fixed alphabets and an expanded two-way polynomial bound with exponent independent of alphabet size.

**Attribution clarification.** Zheng's Equation (1) on p. 3 implies both elementary letter identities. His Proposition 10 on p. 7 already uses the descending inverse cycle for one marker and a fully sorted higher word. The step here works with an arbitrary unsorted remainder and ties across the partial suffix boundary. The volume lower bound extends his all-distinct count.

The descending construction addresses both of those questions. We found no prior statement of this uniform linear bound in the searches on 30 December 2026. The checks included the [Zenodo record](https://zenodo.org/records/25117531), OpenAlex citations of the conference paper, journal article, survey and preprint, DataCite title searches, arXiv and Crossref searches, and public GitHub and web searches for BBWT reachability, rotations, anagrams and diameter. Recent work may be absent from these indexes. Priority remains unconfirmed. This construction bypasses Zheng's auxiliary graph and does not settle the suggested constant distance bound in that graph or a polynomial bound on forward-only paths.

[Erjun Shen’s draft](https://github.com/huberyshen1/bbwt-reachability) treats ternary words with a singleton letter and verifies parts of its argument in Lean. The [SPARK development by kanigsson](https://github.com/kanigsson/BWT) proves inverse laws for its supported BBWT inputs. We make no priority claim for the inversion result.

## Lean proof and audit

From the repository root, use Lean 4.19.0 with its standard library.

```sh
lake build BBWT
lake env lean -t0 -DwarningAsError=true BBWTAudit.lean
```

The main declarations in namespace `LinearBBWT` are [sortingBound](../BBWT.lean), [linearDiameter and forwardIff](Inversion.lean). They take words represented by lists of natural letter ranks. The hypotheses on the diameter theorem say that the words are permutations of one another and that the stated letter belongs to the first word and is its minimum. The forward equivalence includes the empty word. Neither theorem assumes any properties of BBWT.

| Module | What is proved |
| --- | --- |
| [Linear](Linear.lean) | The suffix construction under the explicit `Facts` interface, path reversal, and reduction to forward moves. |
| [Books](Books.lean) | The uniqueness of an ordered decomposition into cycles and adjacency of a noninitial row to its LF predecessor. |
| [Lyndon](Lyndon.lean) | Lexicographic order on infinite repetitions, the concatenation lemma and existence of a nonincreasing Lyndon factorization. |
| [Rotations](Rotations.lean) | Periodic rows for every factor, tie-breaking by copy number, predecessor sorting and the concrete forward transform. |
| [Column](Column.lean) | The stable rank formula and the unique recovery of the original text from a valid last column. |
| [Inversion](Inversion.lean) | Both inverse laws, the first-letter rule, the singleton-maximum rule and the row hypotheses. The theorem `bbwtFacts` supplies the entire interface. |
| [Definition](Definition.lean) | Equivalence of the suffix and rotation predicates, literal rotations, invariance of the last letter in ties, and independence of the chosen valid factorization. |

The specification uses classical choice to select a factorization and a preimage. Existence and independence are proved. The cycle reading of the inverse is justified for every last column by `decode` and `decoded_unique`. The axiom reports for the final results contain only `propext`, `Classical.choice` and `Quot.sound`. The complexity analysis, counting lower bound and correctness of the separate Python implementation are outside the Lean formalization.

## Proof audit

* **Ties at the boundary.** If the next letter equals the first letter of the suffix, stable matching still uses the last occurrences. The earlier copies in the middle word occur to its left. See the worked example on page 2.
* **A possible cut in the cycle.** Each row of the descending block has a strictly larger letter than the row immediately preceding the block. The cycle cannot start inside the block. Any literal occurrence works for the cut.
* **Largest letters are essential.** For `acb`, a sorted suffix `b` does not consist of the largest letters. Trying to extend it by `c` would require `abc` inside the inverse of `cba`, which is `bac`. Stripping a nonmaximal initial letter also fails on `abc`.
* **The cost convention matters.** A rotation has zero cost in `Path`. The separate `Forward` relation permits one-position right shifts and forward BBWT only. No polynomial length claim is made for `Forward`.

## Run the construction

Run the Python commands from this BBWT directory. Use Python 3.10 or later with assertions enabled. No third-party packages are needed for the constructor or checks.

```sh
python3 linear.py aabbcdc
python3 linear.py aabbcdc cbdacba
python3 linear.py abcb abbc --forward
```

With a single word the target is its sorted rearrangement. Each output row gives the operation and resulting word. R6 denotes six right shifts. In the Python list returned by `path_between(x,y)` an integer is a signed right shift. The program uses Duval factorization and directly sorts periodic rotations for ease of inspection. Its running time can exceed the theoretical bound for a linear-time BBWT implementation. Forward expansion can be very long even on short inputs.

The four-letter example runs through these states after each pair of transforms.

```text
aabbcdc  ->  acbbacd  ->  abbaccd  ->  ababccd  ->  aabbccd
```

The guaranteed construction need not give the shortest path. Another path for this particular input uses only R6, B, R5, B, R4.

## Reproduce the checks

```sh
python3 verify_linear.py --max-length 9 --local-length 10
python3 check_facts.py
python3 stress.py
```

For a quicker test use `python3 verify_linear.py --max-length 6 --local-length 7 --random 100`. The Python test programs import the independent forward transform in [verify.py](verify.py). It removes least suffixes and compares periodic rows using prefixes of length $2n$. The Fine–Wilf theorem makes this sufficient. It checks inverse steps by transforming their outputs forward.

| Check | Passed |
| --- | ---: |
| All order patterns through length 9, including the empty word | 7,685,706 |
| Among them, four letters with both interior letters repeated | 108,904 |
| Paths to the reversed word expanded into forward moves, through length 6 | 5,317 |
| Legal intermediate stages over four letters through length 10 | 539,248 |
| All eligible cuts across those stages | 665,026 |
| Seeded random anagram pairs | 1,500 |
| Separate audit of the BBWT properties through length 8 | 598,445 |
| All ordered pairs of ternary anagrams through length 7 | 313,408 |

An order pattern represents all words obtained by strictly increasing renaming. Counts by length are checked against the recurrence obtained by choosing the nonempty set of positions of the minimum. These finite checks support the implementation. The proofs use no enumeration.

## Typesetting

To rebuild the main PDF, install Tectonic, ReportLab and pypdf and run `python3 typeset.py`. The mathematical content is entirely in [linear.tex](linear.tex). The Python script adds a running footer and page numbers.
