# Testing every transversal from minimal rare words

30 December 2026 · [Algorithm](rare.py) · [Graph checks](rare_check.py) · [Structural proof used below](basis.md)

An **occurring minimal rare word** here is a distinct factor $t$ of length at least two with fewer occurrences than each proper nonempty subfactor. It suffices to compare with the prefix and suffix one letter shorter. Count overlapping occurrences. We use the terminology of [Belazzougui and Cunial](https://arxiv.org/pdf/1508.02968#page=4), restricting attention to factors present in the input.

Let $f$ denote occurrence count. For each letter $a$ let $b_a$ count these words starting with $a$. Let $D_a$ be the maximum drop $f(t^-)-f(t)$ over them, where $t^-$ drops the final letter. Set the empty maximum to zero.

**Criterion.** Every choice of one mark per letter is a string attractor if and only if

1. every occurring minimal rare word begins and ends with the same letter, and
2. $(b_a+1)D_a\le f(a)$ for every letter $a$.

Both tests matter. In `0101` the only minimal rare word is `10` and its drop is one. In `aaabaaaa` all three minimal rare words begin and end in `a`, but the largest drop is two and $4\cdot2>7$.

## Proof

Use [rows and chains](basis.md) in order of increasing frequency. A factor missed by some choice is called bad.

Suppose all choices work. At each letter $x$ the [block criterion](linear.md) gives identical blocks containing it, either $LxR$ or $U(xU)^p$ for $p\ge2$, after splitting at lower ranks. Consider a minimal rare word whose least letter is $x$. If it contains only one $x$, it is centered at the same offset around every $x$. Deleting an endpoint other than $x$ preserves the count, impossible. With $h\ge2$ copies of $x$ the same argument deletes any exterior flank, since every window of $h$ consecutive copies has the same padding.

Hence the words for this letter are precisely $x(Ux)^{h-1}$ for $2\le h\le p$ in the second form. Indeed for $C$ such blocks their frequencies are $C(p-h+1)$, and deleting either endpoint raises the frequency to $C(p-h+2)$. Thus $b_x=p-1$, $D_x=C$ and $f(x)=Cp$. The first form has $b_x=D_x=0$. In particular the total number of occurring minimal rare words in an accepted word is the sum of $p-1$ over its [grammar rules](linear.md).

Conversely, if a bad factor exists take one minimal under containment. It must be minimal rare. If removing one endpoint preserved the count, every occurrence of that shorter word would extend, transferring its full letter coverage to the longer word. The first test now forces equal endpoints $x$. By the [classification](basis.md#repeated-least-letter) these are copies of its least letter, with equal common row lengths $d$ and unequal chain sizes. Let $C$ be the number of chains and $p$ their maximum size.

For **each** $2\le h\le p$ the word $x(Ux)^{h-1}$ is minimal rare. A chain of size $j$ contributes $\max(0,j-h+1)$ copies. Either endpoint deletion counts $\max(0,j-h+2)$, because every $x$ has the required padding on both sides. At least one chain contributes a strict increase. At $h=2$ the drop is $C$. Thus

$$
(b_x+1)D_x\ge pC > f(x),
$$

contradicting the second test. This also handles $U$ empty.

## Arithmetic and stream revision · 31 December

[New stream tests and space separation](stream.md) give two alternatives. The original Python comparison uses exact integers. A fixed-width translation using a word just large enough for $n+2$ can overflow. In `aaaabacada` the product is 16 although $n+2=12$. Compare $D_a$ with $\lfloor f(a)/(b_a+1)\rfloor$ or use the subtraction-only test below. [Frozen proof checks](../Audit2026/bas-proof.md) retain the original arithmetic example.

## Compressed input

The stream test `from_rare` takes one record per word giving the two endpoint letters, the prefix frequency and the word frequency. It now delegates to `from_records`, requiring only the alphabet size in addition to the records. Check equal endpoints, constant drop per letter and drop at most word frequency. It uses $O(k)$ space and time linear in the stream size plus the alphabet size.

**Corollary.** Given an annotated compact directed acyclic word graph (CDAWG) with $e$ edges, `from_cdawg` decides the property in $O(e)$ time and space, using word-sized arithmetic on counts up to $n+2$. Either orientation of the text suffices. Graph construction and annotation are outside the bound.

Use the compact deterministic automaton of nonempty suffixes, with two distinct fresh boundary symbols on the text. Adding these symbols preserves all counts of original words. No minimal rare word of length at least two can contain a singleton symbol. Number nodes topologically with source first and unique sink last. Supply the first character and destination of each arc, and for each internal node its suffix link and hard Weiner letter. Use dense integer letters including the two boundary symbols.

Here is the underlying correspondence, following [Inenaga, Mieno, Arimura, Funakoshi and Fujishige, §5, Lemmas 6–8](https://arxiv.org/pdf/2402.18090#page=10). Each occurring minimal rare word $aub$ of interest has $au$ as the shortest string reaching an internal node $v$. The suffix link points to a node $q$ with longest string $u$, and the hard Weiner letter is $a$. Its last character $b$ begins an outgoing edge of $v$. Indeed $au$ must branch to allow the frequency drop. If a shorter suffix reached that node it would have exactly the same ending positions as $au$, forcing equal frequencies of $ub$ and $aub$. The pair of node and outgoing edge determines a single candidate.

Compute the number of paths to the sink from each node in reverse order. These give occurrence counts because a suffix path represents one start, and a locus inside a compact edge has the path count at its destination. The source's outgoing edges would supply the single-letter frequencies if needed. For each candidate the drop from $au$ is automatic by branching. Compare the path counts at the destinations of the $b$-edges at $v$ and $q$ to test whether $f(aub)<f(ub)$. Every $b$ at $v$ is available at $q$. Group the nodes $v$ by $q$, filling a letter table once from the edges at each $q$ and then reading it for all those $v$. Each edge is scanned a constant number of times.

This uses an existing correspondence for enumerating minimal rare words. The additional step is deciding the universal attractor property from their endpoint letters and frequency drops. [Literal substring tests](basis_check.py) and [independently minimized suffix tries](rare_check.py) check the criterion. These are hand proofs with finite experiments.
