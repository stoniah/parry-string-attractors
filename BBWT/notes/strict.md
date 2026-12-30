# Eleven forward transforms for one inverse move

31 December 2026 · Research draft · [Audit and priority](../../Audit2026/descent.md) · [Exhaustive search](strict.cpp) · [A polynomial description for bounded paths](slice.md)

Count forward BBWT applications $B$ between rotation classes. All cyclic rotations are free. The two-way model also allows $I=B^{-1}$ at unit cost. **Strict descent** from a least representative means reaching *any* word lexicographically smaller. All letters below have their ordinary increasing order.

## Exact finite separations

**Proposition.** Each row gives the minimum number of transforms to descend from $x$. In both cases the destination must be $y$.

| $x$ | $y$ | Forward | Two-way |
| --- | --- | ---: | ---: |
| `aaaaabbbbbccccddddede` | `aaaaabbbbbccccdddddee` | 9 | 1 |
| `aabbbbcccdddeeefffgfg` | `aabbbbcccdddeeeffffgg` | 11 | 1 |

All four words have length 21. The only possible beginning with the full initial run of `a` in a rotation of either $x$ is the displayed beginning. Thus descent costs at least one. Both operations preserve content. In each row $y$ is sorted and $x$ is its immediate lexicographic successor among linear anagrams. In fact the longest nonincreasing suffix of $y$ consists of its two copies of the largest letter. Exchange the preceding letter with one of those two and sort the remainder. This gives $x$, so only $y$ is smaller. Rotating $x$ left by 20 and applying $I$ gives $y$ exactly.

For the forward upper bounds, each pair $(i,j)$ means rotate left by $i$, apply $B$, then rotate left by $j$. For the first row use

```
(1,2) (3,0) (15,4) (13,17) (12,12) (11,19) (6,5) (1,17) (5,0)
```

and for the second use

```
(1,2) (7,2) (7,2) (14,3) (1,0) (16,13) (5,14) (4,14) (7,0) (12,15) (0,4)
```

For the computational lower bounds put $F_0=\{x\}$ and $R_0=\{y\}$. From $F_j$ retain every word and add the least rotations of $B$ applied to every cut of every word. For $R_j$ do the same with $I$. By bijectivity and the availability of free rotations these give the closed balls of radius $j+1$ from the source and **into** the target. Every path of length at most $2j$ can be split after $j$ steps or at its end if shorter. Conversely a common element concatenates two paths of lengths at most $j$.

| Radius | From first $x$ | Into first $y$ | From second $x$ | Into second $y$ |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 1 | 1 |
| 1 | 22 | 20 | 22 | 20 |
| 2 | 463 | 419 | 463 | 419 |
| 3 | 9,724 | 8,798 | 9,724 | 8,798 |
| 4 | 204,202 | 184,757 | 204,205 | 184,757 |
| 5 | — | — | 4,288,302 | 3,879,895 |

The final two balls for each row are disjoint, excluding costs at most eight and ten respectively. This proves a finite lower bound of eleven on the largest directed diameter at length 21. It gives no upper bound for that diameter. It also leaves open whether the forward cost of strict descent, or of simulating a single inverse edge, can be unbounded.

## Verification

Run from the root with assertions enabled.

```sh
c++ -O3 -std=c++17 BBWT/notes/strict.cpp -o strict-check
./strict-check
python3 -B Audit2026/descent_check.py
```

[Nine.lean](Nine.lean) independently certifies the forward lower and upper bounds in the first row. The theorem `nine` quantifies over all words below the source. It uses `Five.Walk bbwt`, so both transform constructors act forward. The search validates membership of every collected predecessor in its lookup table and checks misses using the same table. Even extra positive hits could only reject a certificate. The finite computations use `native_decide` and trust `Lean.ofReduceBool`. The eleven-call example is computational and has no corresponding Lean certificate yet. For the larger formal check run the following separately from the short tests.

```sh
lake build BBWT
mkdir -p .lake/build/lib/lean/BBWT/notes
for f in Descent Five; do
  lake env lean -t0 -DwarningAsError=true -o ".lake/build/lib/lean/BBWT/notes/$f.olean" "BBWT/notes/$f.lean"
done
lake env lean -t0 -DwarningAsError=true BBWT/notes/Nine.lean
```

The optional argument `--paths` skips the large balls and checks only the targets, inverse moves and upper bounds. The C++ search encodes exactly 21 three-bit letters, keeping all leading zeroes by fixing the length. It sorts and compares complete codes. Duval factorization supplies the rows, and comparing two periodic rows through the sum of their lengths suffices by Fine–Wilf. Equal rows emit identical letters. The inverse traverses LF in order of increasing cycle minimum, records the last-column letters and reverses the combined string. The implementation uses full enumeration. There is no claim of efficient asymptotic search.

### Shorter examples with more than one destination

The Python check also gives these finite forward costs.

| $x$ | Earlier anagrams | Radius | From $x$ | Into all earlier words | First intersection after one more forward move |
| --- | ---: | ---: | ---: | ---: | ---: |
| `aaaaaaabbbbbcccb` | 3 | 2 | 272 | 653 | 5 |
| `aaabbbbcdddc` | 3 | 2 | 144 | 344 | 5 |
| `aaabbbbbcccddddddc` | 6 | 3 | 6,172 | 30,204 | 7 |

Here $x=P v^s u$ with $u<v$ and $P u v^s$ sorted. Any earlier word has to agree with the whole prefix $P$, which always takes a least remaining letter. The earlier words are exactly $P v^i u v^{s-i}$ for $0\le i<s$. The two closed balls at the stated radius are disjoint and one further forward expansion meets the reverse ball. Testing only the sorted word could overestimate the cost. The first example is ternary and in the obstruction family of [Shen's conjecture](descent.md), which permits both directions. Its forward cost five alone says nothing about the two-move conjecture.
