# Fixed menus for three high occurrences

Start with exactly one initial minimum b and end with at least one b. Deleting the minima leaves a fixed signature. Each menu entry chooses one operation I or B, one anchor (0, length, or any of the three zero-based high positions) and a constant integer offset. A cut outside [0,length] fails. Success means exposing an endpoint in one marked edge as in [the graph definition](../BBWT/notes/exposure.md), with marker a.

| Signature | Words | Useful entries | Menus tried | Most words covered |
|---|---:|---:|---:|---:|
| cdd | 10 | 109 | 5,886 pairs | 9 |
| dcc | 9 | 102 | 5,151 pairs | 8 |
| dce | 2 | 60 | 60 singletons | 1 |

Thus cdd and dcc each require at least three entries, and dce requires at least two. This concerns fixed menus alone. No word here lacks an exposing edge.

Run `python3 menu_independent.py` (tested with Python 3.11.12) to print the witnesses and every successful cut. For each cut j with z=CD and |C|=j, form W by left shifting B(DaC) by one. For V equal to I(W) or B(W), invert its one-step right shift and split at a. Exchange the parts and check both endpoints. The script uses longest Lyndon prefixes and periodic prefixes of length twice the input size (sufficient by Fine–Wilf), independently inverts by stable sorting and traversing inverse LF cycles, and checks transform round trips.

For every success, subtract each possible anchor from j to enumerate all useful offsets for that operation and anchor. Every other entry misses the entire finite sample. Testing unordered distinct pairs suffices since smaller menus can be extended without losing coverage. Removing any one word from any sample permits a cover at the tested size. For dce the entire certificate consists of `bdcbbbebbb` (B5 B6 B8 I4 I5 I6) and `bdbbbcebbb` (B0 B1 B7 I0 I1 I3). Their successful entries are disjoint even after allowing each anchor.

## Minimum number of exposing slots

Count operation–cut pairs, retaining multiplicity even if two pairs have the same target. Run `python3 slots_minima.py` beside `menu_independent.py`. Normalize all letters above b by rank. With h = 1, 2, 3 occurrences there are respectively 1, 3, 13 possible signatures (all surjections onto consecutive ranks). Choose their positions among the m−2 interior positions. This covers all nonexposed words in scope, since order-preserving renaming commutes with both transforms.

| Length | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Words | 1 | 5 | 25 | 74 | 165 | 311 | 525 | 820 | 1209 | 1705 |
| Minimum | 6 | 3 | 3 | 3 | 3 | 3 | 2 | 2 | 2 | 2 |

The exhaustive check covers 4,840 words and 111,518 slots. For lengths 13, 14, 15, direct checks of `bbcbd` followed by b^r d b^q at (r,q) = (5,2), (5,3), (6,3) respectively find only I2.

For m ≥ 16 take r = 5, q = m−11. If q ≡ 1 modulo 3 then q ≥ 7, so replace (r,q) by (6,q−1). In either case both values are at least five, r+q = m−6, q avoids residue 1 and r ≤ q+4. Conditional on the exact family formula, only I2 survives. Exact minimality for m ≥ 13 also requires the separate existence theorem for all words with one to three high occurrences.
