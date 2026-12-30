"""Check the descending construction using an independent forward transform."""
from itertools import product
from random import Random
from time import perf_counter
from linear import sort_path, path_between
from transform import bbwt, inverse, forward_only
from verify import certify, patterns, reference


def cost(path):
    return sum(isinstance(op,str) for op in path)


def budget(w):
    return 2 * (len(w) - w.count(min(w))) if w else 0


def all_patterns(limit):
    total = forward = four = worst = 0
    # Fubini numbers from choosing the nonempty set of minimum positions.
    from math import comb
    expected = [1]
    for n in range(limit+1):
        if n:
            expected.append(sum(comb(n,k)*expected[n-k] for k in range(1,n+1)))
        count = 0
        for word in patterns(n):
            count += 1
            if len(set(word)) == 4 and min(word.count(x) for x in 'bc') >= 2:
                four += 1
            path = sort_path(word)
            certify(word,path,''.join(sorted(word)))
            length = cost(path)
            assert length <= budget(word)
            worst = max(worst,length)
            if n <= 6:
                target = word[::-1]
                path = path_between(word,target)
                assert cost(path) <= 2*budget(word)
                f = list(forward_only(word,path))
                assert 'I' not in f
                certify(word,f,target)
                forward += 1
        assert count == expected[n]
        total += count
        print(n,count,'patterns, max sorting cost so far',worst,flush=True)
    print(total,'patterns,',four,'hard four-letter patterns,',forward,'forward-only reversals')


def local_tests(limit):
    # Every legal stage, even those skipped on an ordinary path.
    # Check every possible occurrence of the substring used for the cut.
    stages = cuts = 0
    for n in range(2,limit+1):
        for letters in product('abcd',repeat=n):
            w = ''.join(letters)
            a, goal = min(w), ''.join(sorted(w))
            if w[0] != a:
                continue
            L = w[1:]+a
            y = inverse(L)
            assert reference(y) == L
            for t in range(n-w.count(a)):
                new = goal[-t-1:]
                if not w.endswith(new[1:]):
                    break
                stages += 1
                key = a + new[::-1]
                assert key in y
                for j in range(1,n):
                    if y.startswith(key,j-1):
                        z = y[j:]+y[:j]
                        x = reference(z)
                        assert x == bbwt(z) and x[0]==a and x.endswith(new)
                        cuts += 1
    print(stages,'legal stages,',cuts,'possible cuts',flush=True)


def extra(cases):
    rng = Random(25117531)
    for _ in range(cases):
        abc = 'abcdefghijklm'[:rng.randint(2,13)]
        x = ''.join(rng.choices(abc,k=rng.randint(0,55)))
        y = ''.join(rng.sample(x,len(x)))
        path = path_between(x,y)
        assert cost(path) <= 2*budget(x)
        certify(x,path,y)
    for w in ['aabbcdc','aabbccddc','banana','mississippi','aabbccddeeffgggijhihgh',
              'αββγδγ','𐐷𐐷ααββαβ🦋β','abcdefghijklmnopqrstuvwxyz'[::-1]]:
        certify(w,sort_path(w),''.join(sorted(w)))
    try:
        path_between('abac','abbc')
    except ValueError:
        pass
    else:
        raise AssertionError("Non-anagrams accepted")
    print(cases,'random anagram pairs plus special cases passed',flush=True)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-length',type=int,default=8)
    parser.add_argument('--local-length',type=int,default=9)
    parser.add_argument('--random',type=int,default=1500)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    start = perf_counter()
    local_tests(args.local_length)
    extra(args.random)
    all_patterns(args.max_length)
    print('All checks passed in',round(perf_counter()-start,1),'seconds')
