# The second-largest number of binary attracting pairs

30 December 2026 · [Finite proof and checks](runner.py) · [Lean coverage lemmas](Runner.lean) · [First place](README.md)

An attracting pair marks one zero and one one so that each nonempty substring has some copy containing a mark. We count pairs of positions in a fixed word, and look for the **second distinct value** of this count. All tables list every word attaining that value up to exchanging the letters. Write $R(w)$ for reversal.

## Results

Among nonunary binary words of length $n\ge8$, the only first-place words are alternating by the [maximum theorem](README.md). Put $P=(001)^h$.

| Length | Second count | All representatives |
|---|---|---|
| $3h$ | $2h^2-h-1$ | $P,\ R(P)$ |
| $3h+1$ | $2h^2-2$ | $P0,\ R(P0),\ 1P$ |
| $3h+2$ | $2h(h+1)$ | $P00$ |

For **fixed equal multiplicities** of $m$ zeros and $m$ ones, the answer instead has period-four witnesses from $m=6$ onward.

| Multiplicity | Second count | All representatives |
|---|---|---|
| $2$ | $2$ | `0110` |
| $3,4,5$ | $2m-1$ | $0^m1^m$ |
| $2h\ge6$ | $2h(h-1)$ | $(0011)^h,\ (0110)^h$ |
| $2h+1\ge7$ | $2h^2-2$ | $(0110)^h01$ |

At $m=2$, `0011` ties the alternating word for first place. At $m=1$ there is no second value.

## 1. Counting the witnesses

A mark on a given letter must lie in a longest run of that letter, by testing its longest pure power. Number runs of maximal length for each letter from zero. The following rules characterize the pairs of the period-three examples. Write $i$ for the index of the marked double zero and $j$ for the index of the marked one.

* In $P$, all $2h$ choices of zero work for $j<h-1$. At $j=h-1$, `10` forces the first zero of a noninitial double. This gives $2h(h-1)+h-1$ pairs.
* In $P0$, again all choices work for $j<h-1$. At $j=h-1$, `100` forces a noninitial double, either offset. This gives $2h(h-1)+2(h-1)$.
* In $1P$, all choices work for $0<j<h$. For $j=0$, `01` forces a second zero and `010` excludes the final double. Reflect for $j=h$. This gives the same count as $P0$.
* In $P00$ every pair works, giving $2h(h+1)$.

For the period-four examples both `00` and `11` occur. The tests `01` and `10` force **both first positions or both last positions** of the chosen runs. Indeed each marked letter can hit only the transition on its own side of a nonsingleton run. Count first positions only. Reversal, combined with letter exchange when necessary, gives the same count for last positions.

* In $(0011)^h$, `10` excludes the first double zero. All other combinations work, giving $h(h-1)$.
* In $(0110)^h$ every combination of doubles works, giving $(h-1)h$.
* In $(0110)^h01$ there are $h$ doubles of each type. Exactly the combination of the final double zero and the first double one fails, by `0011`. This leaves $h^2-1$.

Here is a uniform sufficiency argument for these six claims. In a word of length $n$ and period $d$, take the start of any pattern of length $\ell\ge2$ modulo $d$, obtaining $0\le s<d$. All starts $s+dk$ for $0\le k\le\lfloor(n-\ell-s)/d\rfloor$ work. A zero-based position $p$ is covered by this progression whenever

$$
s\le p<s+d\lfloor(n-\ell-s)/d\rfloor+\ell,\qquad
(p-s)\bmod d<\ell.
$$

Use the smaller of the last available index and $\lfloor(p-s)/d\rfloor$. The [Lean proof](Runner.lean) checks this implication for both periods and checks that one of the two marks satisfies the conditions for **every** $s,\ell$ that fits. The following lists the actual coordinates. The zero offset $b$ in period three is zero or one.

| Lemma | Word | Zero | One |
|---|---|---|---|
| `rowA` | $(0011)^h$ | $4i$ | $4j+2$ |
| `rowB` | $(0110)^h$ | $4i+3$ | $4j+1$ |
| `rowC` | $(0110)^h01$ | $4i+3$ | $4j+1$ |
| `rowD` | $P$ or $P0$ | $3i+b$ | $3j+2$ |
| `rowE` | $1P$ | $3i+1+b$ | $3j$ |
| `rowF` | $P00$ | $3i+b$ | $3j+2$ |

Singletons hold automatically. The counts are below first place in the stated ranges.

## A boundary case for both upper bounds

If either directed transition is missing, the word is $0^a1^b$ up to renaming. A successful pair must touch the unique `01`. This suffices since every mixed factor contains it and any position of a run can hit some copy of each of its pure factors. Thus there are $n-1$ pairs, below $n^2/8$ for $n\ge8$ and below the equal-content targets for $m\ge8$. For smaller equal multiplicities the finite check includes this case. Below, both directed transitions are present.

## 2. Fixed equal multiplicities

It suffices to prove the claim for $m\ge8$, since [direct enumeration](runner.py) handles $2\le m\le7$. Exclude alternating words. If `11` is absent, separation of the $m$ ones leaves exactly one spare zero. It must create a unique double, forcing at most $2m$ pairs, strictly below the table. Reflect the argument under letter exchange.

When both doubles occur, let $u,v$ count longest runs of each letter and $h=\lfloor m/2\rfloor$. The two orientations proved above bound the count by $2uv$ with $u,v\le h$.

For even $m=2h$, reaching $2h(h-1)$ requires either both counts $h$ or counts $h,h-1$. In the first case every run is a double. In the second, the letter with $h$ runs uses only doubles. The other has $h-1$ doubles since $3(h-1)>2h$, and two singletons. Its runs must occupy both ends. To attain the bound every orientation must work. A longest run at an end would lose one orientation because the outermost position cannot hit its required transition. Thus both singletons are at the ends. These are precisely the two displayed words.

For odd $m=2h+1$, reaching $2h^2-2$ requires $u=v=h$, so each letter has $h$ doubles and a singleton. An exterior double loses an orientation for at least $h$ choices, too many. The singletons are therefore the two endpoints, forcing the listed word.

## 3. Unrestricted binary multiplicities

When both doubles occur and there are $a$ zeros, the same orientation bound gives at most $2(a/2)((n-a)/2)\le n^2/8$, strictly below the table for $n\ge8$. Thus orient the word to avoid `11` and contain `00`. The [finite check](runner.py) handles $8\le n\le26$. Assume $n=3h+r$ with $h\ge9$, $0\le r\le2$.

Let $b$ count ones and let $u$ count longest zero runs of length $g\ge2$. The pair count is at most $gub$. At least $b-1$ gaps are nonempty, so

$$
2b+(g-1)u\le n+1,\qquad u\le b+1,\qquad gu+b\le n.
$$

For $g\ge3$, the first inequality gives $gub\le g(n+1)^2/(8(g-1))\le3(n+1)^2/16$. This falls strictly below the table for $h\ge9$ in each residue. Hence $g=2$. Then $u\le\lfloor(n+1)/3\rfloor$ and the upper bound $2ub\le u(n+1-u)$ increases throughout this range.

For $r=2$, $u\le h-1$ falls short by at least four. If $u=h$, reaching the target requires $b=h+1$. There are $h$ double gaps, one singleton gap and one empty gap. Only an exterior gap can be empty, so reverse if needed to start with a one. That one paired with the first zero of any double misses `01`. Thus equality fails. For $u=h+1$, the inequalities force $b=h$. Every gap, including both ends, is full.

For $r=0,1$, taking $u\le h-2$ falls strictly short. For $u=h-1$, only $b=h+1$ could compete. For $u=h$ the candidates are $b=h$ and, if $r=1$, also $b=h+1$.

In these remaining cases any singleton internal zero forces the test `101` to use the marked one. At most $b+1-u\le3$ gaps can be singletons. Thus at most six ones could work, giving at most $12h$ pairs, strictly below the target. Without internal singletons, $u\ge b-1$, excluding $u=h-1,b=h+1$. The remaining possibilities have only doubles between consecutive ones. The exterior lengths are forced up to reversal and give precisely the table.

## Verification

Run `python3 -B Transversals/runner.py --extended` and `lean -t0 -DwarningAsError=true Transversals/Runner.lean`. The finite proof considers 831,894 words with just one of the two doubled letters through length 26 from length eight. It prunes only by the longest-run bound when strictly below the proposed answer. The extended check directly enumerates 17,863 of those cases, including all through length 18, and 33,088 equal-content competitors through multiplicity nine up to letter exchange. It also checks the periodic constructions up to length 200. The upper bounds are hand arguments and finite checks. The Lean part covers the arithmetic sufficiency of the witness patterns. [Literature record](../research/log/2026-12-30.md).

**31 December correction.** The [frozen proof review](../Audit2026/uni-proof.md) records the missing one-transition case and the second candidate at residue two. Both tables are unchanged.
