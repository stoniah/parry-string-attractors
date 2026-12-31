# Fixed-weight and periodic profile audit · 31 December 2026

[New draft](../DynamicBWT/weight.md) · [Frozen counting draft](https://github.com/stoniah/parry-string-attractors/blob/ba9d81cbb0af08f53699c8252f5f03a8d5a4516f/DynamicBWT/profiles.md) · [First assessment](profiles.md)

**Decision.** Seek external review for a combined counting paper. The simple binary proof remains an independent route to the unrestricted counts even if the prescribed-weight extension fails. Neither uses the dynamic suffix oracle. The original 8b4ed35 audit predates both drafts.

## Independent passes

* A new reader of the frozen proof accepted the synchronization and found [a direct count](../DynamicBWT/profiles.md#independent-recovery-by-counting-repetitions) that dispenses with the signed second differences. Line 62's statement about branching on both sides requires the local length restriction. A single zero branches on both sides and is no whole tile. Made the qualification explicit.
* A statement-first periodic reviewer proposed encoding each bit $b$ as $b10001b$ and doubling the encoded circle inside long constant runs. This suggested a balanced primitive lift. The fixed-weight proof instead uses the original marker, with no density cost from constant-rate recoding. A separate statement-first pass found a branching-trie argument for few positive second differences, a halving charge on negative ones, and the matching elementary lower bound for sparse inputs. The simpler run count suffices in the final upper bound.
* A separate reader attacked the new table decoder. The crucial inference is local realizability. The common record stores a bijection of three edge types per state. It contains no neighbor names. Testing consecutive edge types against the record certifies the path since an Euler circuit visits the first edge and follows precisely those successors. Arbitrary tour choices without this restriction are unsafe.
* Separate checks of padding and scaling required both exterior zero segments to have length at least $J$. A bound on their sum alone does not ensure the linear factor sets include every circular factor through $J$. If only one initial zero is used, a long zero run followed by a one can be missing at the cut. The proof uses the even split. Rounding the last radix absorbs the whole jump between consecutive choices of $t$. A fresh full read found no further defect. An initial count of $\lceil n/2\rceil$ for a single one missed the equal central profiles at odd lengths, for example 001 and 010 at length three. The corrected count is $\lfloor n/2\rfloor$ for $n\ge2$.

## Dependency and evidence ledger

| Claim and dependency | Hand proof and costs | Evidence and Lean | Importance and recommendation |
|---|---|---|---|
| Unrestricted binary count, frozen §§2–5 | Pass. Direct duplicate count gives the same two-copy separation at the first differing target | [Earlier tests](profiles.md#evidence) cover signatures and full words. Formal halving only | Primary submission candidate. The earlier upper ingredients are standard |
| Weight upper and sparse lower, §§Upper bound and Few ones | Pass via restricted partitions and distinct distances. Linear spelling time for chosen gaps | Literal profiles on 98 gap sets and weight one through 40. No full formal proof | Useful bounds obtained with simple methods. Include with extension |
| Intermediate and dense weights, §§A family through Recovering a permutation | Pass conditional on the explicit edge rules and marker. Existential counting via pigeonhole. No efficient search claimed for a shared pairing class | 2,016 comparisons on shortened words plus a separate test with fixed pairings. [Lean](../DynamicBWT/Pulse.lean) checks only inversion from aggregate ramp counts | Main additional candidate. Most consequential next check is deriving those counts formally from partial tiles and circuit paths |
| Prescribed length, weight and primitivity, final two sections | Pass for sufficiently large $n$ uniformly. Constants are large. The proof provides no practical onset | Exact checks on shortened examples and independent parameter inequalities. No formal proof | Extends the count to least period exactly $n$ and both parity cases of balance. Seek independent review with the main theorem |

## Reproduction

Run from the root with CPython 3.11.12 and Lean 4.19.0.

~~~sh
python3 -B DynamicBWT/weight_check.py
lake env lean -t0 -DwarningAsError=true DynamicBWT/Pulse.lean
~~~

[Checker](../DynamicBWT/weight_check.py) enumerates all binary words through length 13, compares sorted integer windows with literal sets and checks reversal, least periods and both published sequence prefixes. It also checks a reduced four-phase construction with radices 8, 3, 3, 3. Only three tables vary and the lengths separate those three targets. Seed 9031 gives 64 primitive padded words of length 223,916 and weight 13,648. They have a common additive change through length 308 and distinct profiles. A unit stride merges permutation signals. A stretched phase lets longer interiors affect the last observation. In five paired Euler circuits with seed 9032, redirecting edges while retaining the type pairings gave exactly the predicted change. Fresh unrelated tours altered all five controls. These reduced examples exercise the mechanism. They do not sample the asymptotic parameter range.

A clean isolated build of `Pulse.recover` reported only `propext` and `Quot.sound`. It imports Std and infers equality of two finite maps from equality of their summed responses at lengths through $r+r^2$. No assumption of bijectivity is required. The binary spelling, support arguments and asymptotic inversion remain informal.

## Originality check

[Shallit, 9 March 2017, A283502](https://github.com/oeis/oeisdata/blob/571197984aeda7b8b680fe3a1f6a43f9898cd441/seq/A283/A283502.seq) counts all period-$n$ profiles through $n=23$. The example at five includes the constant word. [A282949](https://github.com/oeis/oeisdata/blob/main/seq/A282/A282949.seq) gives the finite unrestricted counts through 33. Neither entry gives the rate or prescribes weight. The [earlier comparison](profiles.md#review-and-priority) covers Vogel §7, the PLCP decomposition and the 2005 gap method. A fresh reader checked [CMU 2012](https://www.cmu.edu/math/undergrad/suami/2012/index.html) and the [2021 abstract](https://www.cmu.edu/math/undergrad/surf-sems-2021.html). The latter reports an exponential upper estimate. Its illustration supplied no checkable theorem. Searches combined factor and subword complexity, profiles, counting sequences, binary words, periodic words, Hamming weight, density, Shallit and both OEIS identifiers. No earlier matching lower bound surfaced. The sparse construction is close to known gap methods. The prescribed-weight interpolation needs a further literature check before any priority claim.
