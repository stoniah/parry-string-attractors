# Independent proof and implementation review of period-doubling pairs

31 December 2026, revision `8b4ed35e61150421ddb1f35dd9f5d742b9e74452`. The four files below and the imported `research/experiments/period_doubling.py` were compared byte for byte with that commit. Paths in the tables are relative to `PeriodDoubling/` unless indicated. Lean builds, priority and the follow-up on all minimum triples are outside this review.

**Verdict.** I find the six-row prefix characterization and its count corollary sound. For arbitrary factors, the common three-mark bound, size classification, 44-pair extremum and exceptional-word count survive review. The classification and counts rely on the finite lemma for words of lengths up to 32. The main implementation qualification is the meaning of constant time for index arithmetic. Clarify that model and retain the hand/computation distinction.

## Prefix proof

| Source | Dependency and adversarial check | Verdict |
|---|---|---|
| README.md 5–26, 32 | Both letters occur from length two on. Every row has upper coefficient below twice its lower, so at most one scale works. Removing the common power of two uniquely determines the seed. The two middle coverage ranges [8k,12k] and [12k,16k] cover every target from 8 on, with n=2 covered by row 3. The displayed n=15 and n=16 lists agree. | Pass. Membership still requires testing the interval after identifying the seed. |
| README.md 28 | If six pairs occur then row 6 has scale h and the row 2 scale lies in [28h/12, 4h]. Only 4h works, forcing 2(n+1)=32h. Substitution of the listed scales gives six distinct pairs. | Pass. |
| README.md 36–47 | Ones are even, so adjacent ones are impossible. A zero triple starting even would project to adjacent ones. A run of four zeros contains such a triple. The seven witnesses start in the first 16 letters at 3, 4, 2, 6, 8, 4, 12 respectively. Once oriented, the odd zero mark has two following zeros and either no predecessor or predecessor 1. This rules out its hitting 001 or 10101 even at a boundary. The one mark then needs two preceding zeros and must begin 10101. In 10100 it could be neither the first nor the second one. In 00100 its second successor would conflict. In either witness the zero mark can only begin the final 00, giving incompatible preceding triples. | Pass. Reversal uses closure of the seven words and the no-four-zeros property, without needing the reversed prefix to be a prefix of D. |
| README.md 51–61 | A zero in the projected substring produces a one in the image. Its relative position fixes the parity of all occurrences. An extra final zero cannot absorb an even mark, and its presence forces the end index after projection to be at most floor((n−1)/2). The remaining substring 1 uses the middle of 000. The two singleton tests require distinct marks in the shorter prefix, excluding a projected mark beyond its right endpoint. | Pass. |
| README.md 63 | Every occurrence with even sites projects to consecutive letters. Left padding fits even at projected index 1. Right padding uses the shorter prefix. An odd-only occurrence is a singleton 0 and a marked 1 below supplies it. | Pass. |
| README.md 67–69 | Direct base through 15. For n≥16 scale 1 is impossible. The even-n test at the odd midpoint 2m+1 is equivalent to containing both neighbors at a given parent scale, since all relevant endpoints are even. The sole odd lower endpoint, 5, occurs with upper endpoint 8 below the required range. Unique normalization prevents mixing rows across the two parents. | Pass. |
| README.md 71–104 | The optional agreement argument and internal example were checked below. The hand proof uses neither the automaton nor the Lean build as a premise beyond the explicit finite bases. | Prefix math passes independently of prior-art attribution. |

## Internal factors

| Source | Dependency and adversarial check | Verdict |
|---|---|---|
| factors.md 5–24, 34–49 | Interpret trims in absolute positions, ignoring marks outside each trim. If no letters survive, there are no obligations. Fixed point relations imply the same local constraints as for prefixes. The parent contains exactly the even sites divided by two. | Pass. |
| factors.md 51–59 | For a child trim s=L+a, adding a possible leading odd zero requires the first sampled site to be at least s+d. The left parent displacement is ceil((L+a+d)/2)−ceil(L/2), in {0,1}. A displacement of 1 requires L even or A=1. The floor calculation is symmetric at the right. Every chosen projected occurrence therefore lifts with both padding letters in bounds. A child of length at least 8 projects to at least four letters containing a 1 by exclusion of 0000. Marked 1 supplies the singleton zero. | Pass, including n=10 with both deletions. |
| factors.md 61–63 | The four-trim property is inherited because both flags stay set. Exhaustive search over 153 parity/filling instances for lengths 1–9 found common sets of at most three. In D[48..64] the three witnesses start at 1, at 7 and 9, and at 12, respectively. Their occurrence unions are disjoint. The displayed triple covers every substring of the untrimmed word. | Theorem 1 passes. The sharpness triple need only attract the untrimmed word. |
| factors.md 67–70 | Every length-32 factor contains the seven witnesses. Hence the prefix orientation contradiction applies to any untrimmed interval of at least that length. All shared pairs must be even in absolute indices. | Pass subject to finite coverage, reproduced below. |
| factors.md 72–76 | Let E be the first even position of I. For left deletion start the child at E, an allowed trim because E=L or A=1. The first retained parent site doubles to E+2, so the prepended zero fits. Conversely prepending forces the marked copy's first even site strictly after E. The same argument applies independently on the right. The one in the image fixes alignment. For parent substring 1 choose an interior occurrence, possible after removing both ends because at least 12 sites remain. Every marked 000 projects via its middle site and satisfies the required exclusions. | Exact shared-pair equality passes. Without the intentional padding, projected copies could use excluded sites. |
| factors.md 80 | After j steps the endpoints are floor((L−1)/2^j)+1 and floor(R/2^j). The tests for no left and no right flag inspect respectively zeros of L−1 and ones of R. The sampled length is floor(n/2^j) or ceil(n/2^j), so all preterminal lengths are at least 32 and the terminal length lies in [16,32]. | Pass, including the upper endpoint 32. |
| factors.md 82–89 | The block-pair enumeration is exhaustive because every starting offset is in one block and a window of length at most a block crosses at most one boundary. All three source pairs actually occur. The finite lemma is about one pair simultaneously serving all trims. Individual two-mark solutions alone would not imply it. For 44 pairs both flags must vanish and the reduced word has length 31. The exterior margins must each be h−1. The prescribed start 16h+1 realizes that word. Off-grid valuations are fixed by their residues. | Theorem 2 passes. If the simultaneous finite test were removed, the classification and extremal claim would lose their proof. |
| factors.md 93–95 | Without deletion a margin lies in [0,h−1]. Deletion adds h but excludes remainder h−1 because that would switch off the flag. All four seed occurrences have room on the left. A two-sided extension test suffices because each seed has a one enforcing an even absolute start, so none can be the prefix. All possible occurrences therefore have both neighbors. | Pass. This last observation also supplies the “no row starts” check implicit at line 85. |
| factors.md 97–99 | Every intermediate word contains a one fixing its absolute start parity. Iterating recovers the residue of L modulo h and the reduced word. Its length fixes the seed length, since [17,19], [21,23], [25,27] are disjoint. If one deletion is needed, two candidate starts would be adjacent, precluded by parity. The deletion flags used and start residue recover both margins. Splits of the surplus in [0,2h−2] give the claimed tent function, including h=1. Largest length is 28h−3 below 32h. | Theorem 3 passes. Counts are of distinct words. |

## Implementation and cost

| Source | Check | Verdict |
|---|---|---|
| check.py 12–50, 131–142 and ../research/experiments/period_doubling.py 7–38 | Imported direct search unions all occurrence positions for each substring. For a first mark outside such a union, every possible second mark is intersected with it. For a first mark inside, no restriction applies. Removing empty candidate sets one iteration late is harmless. `predicted` is a second formula, not independent ground truth. CLI requires assertions and needs the imported file. | Pass. |
| check.py 53–69 | The substring-set test checks all 136 pairs on the witness, separately from the imported bit sets. It also checks the stated triple. | Pass. |
| check.py 72–128, README.md 85–100 | Pinned machine has start state 0, explicit accepting flags and partial edges. Reverse preimages implement rejection for absent edges. After b bits each carry is the floor of its expression on low bits divided by 2^b. Equality residues must vanish at every step. Floor division handles negative carries. A scale with first bit at b or later would have jk≥2^(b+1)>y+1. Initial and padded representations are included. Agreement holds on all 82 reachable product states and 656 transitions. | Pass for equality to the supplied machine. Its interpretation as the published relation requires separate provenance. |
| factors.py 9–55, 125–135 | Correct valuation, scale, flags, unary handling and one-based affine offset. `reduced` is internal and assumes n≥16. | Pass. |
| factors.py 58–90 | The generator takes the seed's first sampled site at zero-based offset 2h−1. Even the longest right margin uses only a proper prefix of the last block, whose off-grid positions are independent of its final bit. The block-pair starts in `factors` are true absolute positions. | Pass. Spelling exceptional words costs at least the output length. |
| factors.py 93–122, 138–171 | Substring masks use absolute offsets within the input word even on trimmed ranges. The transposed check labels each distinct (trim, substring). The choice of any three projected positions covering all labels is justified by Theorem 1 and failure of a shared pair. The two different offsets for pairs and triples agree after converting one-based and zero-based local coordinates. | Pass. |
| factors.py 174–249, factors.md 101–112 | The finite lemma checks seed occurrence and extensions, parity witnesses, pair equivalence and the unique 44 record. The test counts are printed. Example starts and absence as a prefix are not separately asserted there. The longer direct test tries one representative occurrence per word. Its triple check tests coverage directly, while the size-3 label initially follows from failure of pairs. `--independent` compares the transposed masks only in the finite lemma. | Pass with these limits on evidence. |
| check.py 22–35, factors.py 27–51, 125–171 | Constant many index operations and bounded searches on ≤32 letters, including ≤4,960 candidate triples, ≤2,112 trim-substring labels and ≤44 pair outputs. This assumes a word large enough for endpoints and constant-factor intermediates, constant-cost bit length or MSB, shifts, arithmetic and division by fixed constants or powers of two. Python big integers incur bit costs. The short branch constructs the word when n<16, and h=1 gives Q itself for n=16…31. | Qualify the docstring “No input-sized word is constructed” as “No word longer than 32 letters is constructed”. This is a wording issue, not a failed asymptotic bound. |

## Reproduction of this pass

CPython 3.11.12, assertions enabled, no random choices. From a checkout of the frozen revision, use the machine pinned in README.md 87 and check.py 19.

~~~sh
python3 -B PeriodDoubling/check.py --through 16 --walnut pdfa2.txt
python3 -B PeriodDoubling/factors.py --independent --through 32
~~~

Results were 82 product states, 833 finite words, 2,765 endpoint tests, 36 shared-pair failures, 835 ordinary words through length 32 and 192 projection checks. The longer advertised runs are separate from these numbers.

The following supplementary reproducer uses only literal substitution and occurrence tests for its mathematical checks. The final mutation loop imports the subject solely to exercise the advertised comparison against the supplied machine.

~~~python
from itertools import combinations, product
from pathlib import Path

def obligations(w, both=False):
    hits = {}
    for a,b in product(range(1+both),repeat=2):
        for i in range(a,len(w)-b):
            for j in range(i+1,len(w)-b+1):
                hits.setdefault((a,b,w[i:j]),set()).update(range(i+1,j+1))
    return list(hits.values())

def solutions(w,k,both=False):
    H = obligations(w,both)
    return (P for P in combinations(range(1,len(w)+1),k)
            if all(not r.isdisjoint(P) for r in H))

count = 0
for n,p in product(range(1,10),range(2)):
    for u in product("01",repeat=len(range(p,n,2))):
        w = ["0"]*n
        w[p::2] = u
        assert next(solutions("".join(w),min(n,3),True),None)
        count += 1
assert count == 153
D = "0"
for _ in range(8):
    D = "".join("01" if x=="0" else "00" for x in D)
for L,n,expect in [(48,17,0),(8,17,0),(6,21,0),(44,25,0),(17,31,44)]:
    w = D[L-1:L+n-1]
    assert w != D[:n] and len(list(solutions(w,2))) == expect
    print(L,n,w)
for L,drop,triple in [(14,1,(3,11,28)),(16,0,(1,9,28))]:
    w = D[L-1:L+34]
    Q = D[(L-1)//2:(L+34)//2]
    assert Q[drop:drop+17] == D[7:24] != Q[1-drop:18-drop]
    assert not list(solutions(w,2)) and triple in solutions(w,3)
import PeriodDoubling.check as C
original = C.ROWS
for r,side in product(range(6),(2,3)):
    altered = [list(row) for row in original]
    altered[r][side] += 2 if side == 2 else -2
    C.ROWS = altered
    try:
        C.compare(Path("pdfa2.txt"))
    except AssertionError:
        pass
    else:
        raise AssertionError((r,side))
    finally:
        C.ROWS = original
~~~

All 12 inward endpoint mutations were rejected. Suppressing left deletion misclassifies D[14..48], and suppressing right deletion misclassifies D[16..50]. Both have zero attracting pairs among 595 choices. Each needs its indicated trim to reveal the second seed. These are shortest possible for this defect because a deletion requires h≥2, a seed spans at least 16h+1 letters and the discarded sample adds at least h more. They are checks against possible implementation errors, not counterexamples to the manuscript.
