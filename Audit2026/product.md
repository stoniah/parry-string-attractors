# CDAWG products and unbalanced inputs · 31 December 2026

Frozen [product proof](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/ExactLength/product.md) and [growing alphabet](https://github.com/stoniah/parry-string-attractors/blob/8b4ed35e61150421ddb1f35dd9f5d742b9e74452/ExactLength/join.md) at `8b4ed35e61150421ddb1f35dd9f5d742b9e74452`, unchanged at `c7bbc750fb483ba6e13cd4ab23083715ddc16405`. [Later work](https://github.com/stoniah/parry-string-attractors/commit/28adfdb73a8ff09035630736a8793dda1b16e8ee) includes two clarifications and stronger statements. [Sources, dates, competing implications and search limits](product-priority.md).

All counts use the minimal compact automaton for nonempty suffixes after two distinct fresh outer letters are added. $e$ counts edges, $s$ takes the cheaper direction, $s=s(A),t=s(B)$. Separators are fresh, distinct and internal. Only input documents and plain outputs in the binary constructions are binary.

## Initial independent records

* **Statement first.** The blind pass reconstructed the degree rule and suffix-antichain excess by recursive left extension. Its first bound was $\sum e_i+2\sum_{i<j}s_i s_j$, giving $3st$ for the marked minimum and a conditional plain result. A further accounting gave $2st$. The initial verdict excluded the exact examples and external deletion theorem.
* **Proof and resources.** The line review accepted the frozen upper and lower claims with the external single-edit lemma. It asked for the $j=m$ three-run detail and explicit boundary conventions. It also noticed that the reverse gap proof need only count gaps at nonempty labels. No construction bound follows.
* **Prior work.** Before reading the proofs the search found a direct reversal-based derivation of the growing-alphabet minimum-only separation and an immediate marked-to-plain transfer. It found no full antecedent in the checked sources. [Details](product-priority.md).
* **New proofs.** Separate reviews attacked the unbalanced construction, the initial constant reduction and finally the joint assignment at a fixed predecessor. The first supplied a shorter necessity proof and direct local witnesses. The second ruled out collisions between root and residual assignments. The third confirmed the coefficient and found a spare unit even with empty inputs. The arithmetic and two mutations below were checked again before integration.

## Dependencies checked

| Claim and baseline lines | Required step and referee check |
| --- | --- |
| Product 7–39, join 25–27 | With a unique terminal the right language determines end positions by continuation lengths. Equal ends give suffix-comparable labels. The longest label branches left whenever the class branches right, since a unique predecessor would extend it and a unique initial marker cannot precede two occurrences. The converse follows by truncation. Suppress unary states. The empty label has degree $\sigma+2$. Reversing gives start classes. A common start class cannot contain a proper suffix pair by the latest start. |
| Product 41–51 | Disjoint intervals in the reversal have nonempty common prefix within each interval. Each change of preceding letter at an adjacent pair charges the unique child gap at their longest common prefix. This supplies the cheaper-direction bound. The recursive proof in [sharp](../ExactLength/sharp.md#counting-excess-degrees) independently avoids suffix order. |
| Product 53–69 | Common words with no common predecessor form a suffix antichain, closed under common right extensions. Roots of length at least two yield a local missing two-sided extension with both truncations present. Distinct end classes pay for branching vertices. The leaf identity gives both stated bounds on distinct maximal common words, including zero common alphabet. This counts words, regardless of occurrence pairs. |
| Product 71–84 | Local payments cover only the corresponding successors. An unpaid branching contributor has a unique predecessor. If shared, the other document must have a left fork. Start classes are suffix antichains. Residual singletons cannot share a successor, giving the prefix-antichain case or a forest leaf. The stated $14st$ budget follows. |
| Product 86–88 | For **each edge**, split occurrences by whether they have its successor. Across the two nonempty parts some predecessors must differ. A witness in one document would already pay. Boundary renaming is injective separately per side, even for nonadjacent documents. This proves the sum bound, including empty documents. Orient the larger minimum cheaply. The other graph costs at most $t^2$ for $s\ge t$. The $16st$ estimate follows. [CPM 2026, Theorem 1 and §7 Lemma 26](https://drops.dagstuhl.de/storage/00lipics/lipics-vol369-cpm2026/html/LIPIcs.CPM.2026.8/LIPIcs.CPM.2026.8.html) gives $5e+4$ for the individual deletion with unique terminal. Pad first. This dependency is checked as an external theorem. |
| Product 90–128 | For $m\ge2$ short powers and two-run interiors have the displayed contexts. At the rim of the plain join only the two extreme mixed words survive. For three runs with $j=m$ only one alignment is available in the first document and both possible plain alignments have successor zero. For $j<m$ both thresholds must be attained and exceeded. A repeated pair of full interior runs can only be $0^m1^m$, with incomparable flanks giving exactly the one four-run plain repeat. Summing and reversing gives $7m-3,4m^2+m+1,4m^2+6m-6$ locally, plain, marked. At $m=2$ these are 11, 19, 22. |
| Join 17–48 | Unique markers prevent crossing repeats, distinct neighbors isolate $z$. A valley has equal flanks to branch. A peak containing the double maximum must be the full copy. The remaining monotone words gain missing contexts upon joining. The two last rows exchange totals under reversal. [Unequal copy counts](../ExactLength/scale.md#growing-alphabets) specialize to $7m,6m+1,m^2+12m-1$ for the first, second and marked graph. |
| [New upper proof](../ExactLength/sharp.md) | Subtract one per nonempty branching class from the degree budgets. Count all union excesses over the forest, then jointly bound roots and residual words. Use the tighter $u-a$ budget only for the chosen cheap direction. For $v\ge4$ the coefficient $v-4$ permits maximizing at $u/2$. For smaller $v$ use the alphabet budget. The odd unit survives even at two empty inputs with $3=2\cdot2-1$. Deletion gives $5st-1$. |
| [New scale theorem](../ExactLength/scale.md) | For $p\to\infty,\ q\ge p$ the bound $M_{A\#B}\le M_B+4|A|$ and acyclic path counting force $\log q=O(p)$. The mirrored suffix blocks need disjoint tags. At a single $d$ the off-by-one case $h=j+1$ uses right forks in the seed. The code controls **local** growth by decoding between the extreme ones, including empty decoding. Explicit binary contexts prove both lower bounds without circularity. For the upper use the sum of local costs and the pair term. The square of the sum alone would be insufficient. |

## Independent evidence

Python 3.11.12, assertions enabled, Lean 4.19.0. In a clean export of the baseline run the first two commands and the following Lean build. For the later files use the publication tree. Directly running `sh check.sh` also passed, including the added Lean file and default sizes. The two extended size tests were run separately.

```sh
python3 -B ExactLength/product_check.py --extended
python3 -B ExactLength/join_check.py --extended
mkdir -p build/ExactLength
export LEAN_PATH=build
lean -DwarningAsError=true -o build/ExactLength/Contexts.olean ExactLength/Contexts.lean
lean -DwarningAsError=true -o build/ExactLength/Product.olean ExactLength/Product.lean
( echo 'import ExactLength.Product'
  for n in suffixChain prefixRigid crossing noLeftSuffix noLeftUnique rootCharge inside zeros grid distinct
  do echo "#print axioms JointProduct.$n"
  done ) > Probe.lean
lean Probe.lean
# Use the later Grid.lean with the unchanged dependencies.
lean -DwarningAsError=true ExactLength/Grid.lean
export PYTHONHASHSEED=0
python3 -B Audit2026/product_charges.py
python3 -B Audit2026/product_spare.py
python3 -B Audit2026/product_pairs.py
python3 -B Audit2026/scale_oracle.py
python3 -B ExactLength/scale.py --extended
```

* Baseline reruns checked 46,113 pairs through total length eight modulo renaming and 1,000 collections of two to six documents (seed 23049). The complementary stairs had 56 scales through 180, minimized tries through seven and explicit node sets through ten. The growing alphabet had 52 parameters through 200 and tries through eight.
* [Context accounting](product_charges.py) reconstructed the assignments for all ordered binary pairs through length seven per word, ternary through five and 3,000 random pairs of lengths 1–40 (seed 31122026). Across 200,521 cases there were 651,988 nonlocal edges, 305,987 roots and 71,252 residual words. Dropping the forest factor two failed 75,431 times, already at two identical one-letter inputs.
* [Independent worst assignments](product_spare.py) used the same exhaustive ranges plus 1,000 random pairs (seed 513829), maximizing over fixed predecessors. Its 198,521 cases overlap the preceding tests. [Right-language quotient](product_pairs.py) used all 3,375 binary triples of lengths zero through three, then 500 random collections of one to eight documents and their reversals (seed 83913). All 19,208 extra edges had pair witnesses. This check constructs the actual quotient of an explicit trie.
* [Suffix-order oracle](scale_oracle.py) checked 1,022 morphism inputs against literal occurrences, 3,969 pairs for necessity, 126 growing-alphabet joins and 4,254 grid memberships in 536 joins with reversal checks. It includes all binary seeds of lengths 2–6 at $p=2,3$, four iterations at two parameters and 12 larger random cases (seed 43719). Swapping the lengths for $d$ and tagged $a$ preserves injectivity but loses both plain grid witnesses for $Z=aba,p=2$.
* [Size experiments](../ExactLength/scale.py) use the repository counter as an additional check. All 900 growing-alphabet parameter pairs passed. At $p=8,q=256,n=375$ the inputs have 178 and 3,212 edges in both directions. The marked counts were 9,296 and 9,317, plain 9,295 and 9,316. These finite checks cannot establish uniformity of constants.

**Two tempting false steps.** At $A=aababb,B=aabbaba,X=ab$, the pairs around $X$ are $(a,a),(b,b)$ versus $(a,b),(b,a)$. Choosing a different predecessor per child could assign both roots to $A$ despite capacity one. At $A=aab,B=babaa$ the second graph has degrees totaling 9 forward and 8 backward. Assigning roots $aa,ab$ via $d=a$ and residual $b$ via representative $ba$ costs three there, above the cheap budget $v-b=2$. These are counterexamples to mutated arguments. Neither invalidates the stated result.

**Lean scope.** The original [Product](../ExactLength/Product.lean) checks class rigidity, root and local grid implications. Its gap is Boolean, so a literal fresh separator remains informal. In [Grid](../ExactLength/Grid.lean) take $z=E(Z)$ and rows $v$ obtained from $E(S_i)$ by removing the last three zeros for $1\le i<n$. Each is preceded by at least two zeros in $z$ and the first code begins with a one followed by three zeros. The gap absorbs the terminal one and block zero of the second document. The function $g$ supplies the rest of each tagged block after its initial one. Distinct rows and the suffix hypotheses are supplied by hand. The theorems `grid`, `unique` and `count` prove membership as two-sided forks, no duplicates and length of this actual list. `incompatible` and `spare` formalize the local exclusions in the new upper proof. Imports through Contexts, no placeholders found. Printed axioms lie within propext, Quot.sound and Classical.choice. No graph cardinality, edit theorem or asymptotic statement is formalized end to end.

## Verdicts and priority of objections

| Result | Mathematics | Time and space | Experiments | Lean | Originality | Importance and action |
| --- | --- | --- | --- | --- | --- | --- |
| Maximal common word count | Pass | Counts distinct words | Forest checks | Local | Priority unclear | Useful lemma, retain |
| Marked and multi-document product | Pass including strengthened bounds | Edge count only | Charges and language quotient pass | Partial | No matching result located | High, consolidate |
| Plain upper | Conditional on published deletion theorem | Edge count only | Direct counts pass | External dependency informal | Immediate transfer | Corollary |
| Balanced binary examples | Pass including exact counts | Both input orientations small | Tries and larger sizes pass | Plain grid | Related run grids known | Strong tightness example |
| Growing alphabet | Pass for both directions | Explicit sizes | Two counters pass | None for table | Minimum-only consequence already implicit | Keep exact family, narrow novelty |
| Unequal binary scales | Pass as a hand proof | Size orders only, no merge algorithm | Independent checks pass | Conditional witness list | No match found in preliminary search | Strongest new result, revise for submission |

1. **Highest research risk.** A prior equivalent result for compact substring graphs or collections could affect priority. The reversal shortcut already rules out relying on the weakest separation. Follow citation chains on compact graph union and alphabet reduction before submission.
2. **Proof scope.** A reviewer could question the binary parsing or forest arithmetic. The independent tests and proofs above address both. Formalize the suffix list instantiation and then the forest sum to raise assurance. A failure of the code transfer would leave the balanced binary and growing-alphabet examples intact. A failure of the external edit estimate would affect plain upper bounds and plain-only necessity, leaving the marked theorem and direct lower witnesses intact.
3. **Application.** Explicitly constructing the joint index within the size bound remains open. Counting edges alone gives no preprocessing time or bit-space guarantee. Next [queue](queue.md) item concerns separate input indexes.
