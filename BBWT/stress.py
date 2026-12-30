"""Proof-specific checks and negative controls. Run with assertions enabled."""
from itertools import product
from transform import inverse, bbwt, psi
from verify import certify, reference
from linear import path_between


def check():
    # The suffix must consist of the largest letters, including multiplicity.
    # An arbitrary sorted suffix b of acb does not give the block abc.
    assert inverse('cba') == 'bac' and 'abc' not in inverse('cba')
    # A descending block that is not maximal cannot in general be stripped.
    assert reference('abc') == 'cab' != reference('bc') + 'a'
    # Collapsing duplicate Lyndon factors would lose two letters here.
    assert reference('abab') == 'bbaa' and inverse('bbaa') == 'abab'
    # Equal letters on each side of the boundary, as in the paper.
    assert psi('bbaccda') == [2,6,0,1,3,4,5]
    assert inverse('bbaccda') == 'adccbab'
    certify('aabbcdc',[6,'B',5,'B',4],'aabbccd')
    # Every pair, including repeated copies of a periodic word.
    total = 0
    for n in range(8):
        classes = {}
        for w in map(''.join,product('abc',repeat=n)):
            classes.setdefault(''.join(sorted(w)),[]).append(w)
        for sorted_word, words in classes.items():
            k = sorted_word.count(sorted_word[0]) if n else 0
            for x in words:
                assert reference(x) == bbwt(x)
                for y in words:
                    path = path_between(x,y)
                    transforms = [m for m in path if isinstance(m,str)]
                    assert transforms == ['I','B']*(len(transforms)//2)
                    assert len(transforms) <= 4*(n-k)
                    certify(x,path,y)
                    total += 1
    print('All ordered ternary anagram pairs through length 7',total)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
