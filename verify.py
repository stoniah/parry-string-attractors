"""Finite tests for the two-mark theorem. Standard Python 3, no dependencies.

All indices in the mathematical formula are one-based. Generate the word
by composing substitutions on letters. Verify the proposed positions against
all distinct factors, without using any periodicity claim from the proof.
"""
from itertools import product
from collections import Counter


def substitute(directive):
    word = b'0'
    for p, q in reversed(directive):
        images = {48: b'0'*p + b'1', 49: b'0'*q + b'1'}
        word = b''.join(images[c] for c in word)
    return word


def intervals(directive, cap):
    """Yield inclusive ranges, one-based marks and the name of the rule."""
    yield 1, min(cap, directive[0][0]), (1,), 'unary'
    L, M, a, s = 1, 1, 0, 0
    for n, (p, q) in enumerate(directive):
        assert p > q >= 1
        if n:
            s += M
        a += L
        prev = L
        L, M = p*L + M, q*L + M
        if L > cap:
            return
        stop = min(cap, directive[n+1][0]*L + M - 1) if n+1 < len(directive) else cap
        transition = 2*L - prev - 1
        yield L, min(transition, stop), (a, L-s), 'early'
        if transition <= stop:
            for i in range(p-1):
                yield transition, stop, (prev-s+i*prev, L), 'late'


def verify_range(word, lo, hi, marks):
    """Test every prefix in [lo,hi]. Extend from the right one letter at a time.

    At each endpoint we add all occurrences ending there. A set contains
    all factors seen so far, a second set those having a marked occurrence.
    The second set is a subset, so equal counts imply exact coverage.
    """
    assert lo <= hi <= len(word)
    assert 1 <= min(marks) and max(marks) <= lo
    assert len(marks) == len(set(word[:lo])) == len(set(word[:hi]))
    assert len({word[i-1] for i in marks}) == len(marks)
    seen, hit = set(), set()
    for end in range(1, hi+1):
        right = max((i for i in marks if i <= end), default=0)
        for start in range(end):
            factor = word[start:end]
            seen.add(factor)
            if start < right:
                hit.add(factor)
        if end >= lo and len(hit) != len(seen):
            missing = min(seen-hit, key=lambda x:(len(x),x))
            raise AssertionError((word[:end], marks, missing))


def test(directive, cap, stats):
    word = substitute(directive)[:cap]
    cap = len(word)
    checked = set()
    for lo, hi, marks, phase in intervals(directive, cap):
        verify_range(word, lo, hi, marks)
        checked.update(range(lo,hi+1))
        stats[phase] += hi-lo+1
    assert checked == set(range(1,cap+1))
    stats['prefix_cases'] += len(checked)
    stats['directives'] += 1


def check_witnesses(directive):
    """Check the first two occurrences of U and the first occurrence of W."""
    word = substitute(directive)
    L = M = 1
    s = checked = 0
    for n, (p, q) in enumerate(directive, 1):
        if n > 1:
            s += M
        prev = L
        L, M = p*L + M, q*L + M
        e, b, T = prev-s, L-s, 2*L-prev-1
        if n == 1 or T >= len(word):
            continue
        U = word[e:L-1]
        W = word[b:T+1]
        assert word.find(U) == e
        assert word.find(U,e+1) == b
        assert W == U+b'0' and word.find(W) == b
        checked += 1
    return checked


def main():
    if not __debug__:
        raise RuntimeError('Run without -O to enable all consistency checks')
    # Scope checks. Other pairs can survive the transition, and arbitrary
    # factors of the fixed point can require more marks than prefixes do.
    word = substitute([(3,1)]*3)
    verify_range(word, 22, 24, (6,14))
    internal = word[5:20]
    assert internal == b'001000101000100'
    for sub, offset in [(b'001000',0), (b'101',6), (b'000100',9)]:
        assert internal.find(sub) == internal.rfind(sub) == offset
    all_factors = {internal[i:j] for i in range(15) for j in range(i+1,16)}
    with_mark = {internal[i:j] for i in range(15) for j in range(i+1,16)
                 if any(i < z <= j for z in (1,7,10))}
    assert all_factors == with_mark
    print('Scope checks passed for the alternate pair and the 15-letter internal factor')
    # Negative control on both the set logic and an actual transition.
    for length, marks in [(24,(5,12)), (22,(2,14))]:
        try:
            verify_range(word,length,length,marks)
        except AssertionError as error:
            assert error.args and len(error.args[0]) == 3
            print('Expected failure',length,marks,'missed',error.args[0][-1].decode())
        else:
            raise AssertionError('Negative control failed')
    fixed = Counter()
    for p in range(2,11):
        for q in range(1,p):
            directive = [(p,q)]
            while len(substitute(directive)) < 240:
                directive.append((p,q))
            test(directive,240,fixed)
    print('Constant, lengths 1..240',dict(fixed),flush=True)
    varying = Counter()
    pairs = [(p,q) for p in range(2,5) for q in range(1,p)]
    for directive in product(pairs,repeat=4):
        test(directive,160,varying)
    print('Four levels, through min(160, length of X4)',dict(varying),flush=True)
    deep = Counter()
    for directive in [[(2,1)]*9, [(3,1)]*6, [(2,1),(3,1)]*4,
                      [(4,3),(2,1),(3,1),(2,1)]*2]:
        test(directive,720,deep)
    print('Longer examples, lengths 1..720',dict(deep))
    pairs = [(p,q) for p in range(2,6) for q in range(1,p)]
    count = sum(check_witnesses(d) for d in product(pairs, repeat=4))
    print('Sharpness checks', count)
    print('All checks passed')


if __name__ == '__main__':
    main()
