"""Independent Sturmian checks. Run with python3 -B path/to/stu_oracle.py from repo root.
No candidate code in truth(), balanced(), shape(), standard_word() or expand().
Tests use one-based (zero mark, one mark) positions. No asymptotic inference.
"""
from collections import Counter
import inspect
from itertools import permutations, product
from pathlib import Path
import platform
from random import Random
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path.cwd()))
from Sturmian import pairs, partners, complete, tight

SEED = 671319
rng = Random(SEED)
counts = Counter()
shapes = set()
flip = str.maketrans('01','10')


def truth(w, left=-1, right=-1, opposite=None):
    """Literal substrings. Each support is the union of all permitted hit positions.
    left/right are optional trim masks. For T use opposite (a string of sides)
    instead, enabling both trims and allowing hits on opposite letters only.
    """
    n = len(w)
    ones = sum(1 << i for i,c in enumerate(w) if c=='1')
    zeros = [i for i,c in enumerate(w) if c=='0']
    potential = {i:ones for i in zeros}
    def licensed(side, pos, near):
        if opposite is not None:
            return side in opposite and w[pos]!=w[near]
        return (left if side=='L' else right) & (1 << int(w[pos]))
    for dropL,dropR in product((0,1), repeat=2):
        if opposite is None and (dropL and left<0 or dropR and right<0):
            continue
        masks = {}
        for i in range(dropL,n-dropR):
            hits = 0
            if dropL and licensed('L',i-1,i):
                hits |= 1 << (i-1)
            for j in range(i,n-dropR):
                hits |= 1 << j
                h = hits
                if dropR and licensed('R',j+1,j):
                    h |= 1 << (j+1)
                key = w[i:j+1]
                masks[key] = masks.get(key,0) | h
        for support in set(masks.values()):
            for i in list(potential):
                if not (support >> i & 1):
                    potential[i] &= support
                    if not potential[i]:
                        del potential[i]
    return {(i+1,j+1) for i,mask in potential.items() for j in range(n) if mask >> j & 1}


def balanced(w):
    pref = [0]
    for c in w:
        pref.append(pref[-1]+int(c))
    for k in range(2,len(w)):
        weights = [x-y for x,y in zip(pref[k:],pref)]
        if max(weights)-min(weights)>1:
            return False
    return True


def shape(edges):
    rows = {frozenset(y for x,y in edges if x==z) for z,_ in edges}
    cols = {frozenset(x for x,y in edges if y==o) for _,o in edges}
    assert 0 < len(rows)<=4 and 0 < len(cols)<=4, edges
    return min(' '.join(sorted({''.join(str(int(y in row)) for row in order)
                               for _,y in edges})) for order in permutations(rows))


def standard_word(ds):
    prev,w = '1','0'
    for d in ds:
        prev,w = w,w*d+prev
    return w


def expand(v,u):
    return ('1' if v[0]=='1' else '')+'1'.join('0'*(u-int(x)) for x in v)+('1' if v[-1]=='1' else '')


def index_check(ix,w,expected):
    assert ix.count==len(expected),(w,ix.count,expected)
    assert {ix.select(i) for i in range(ix.count)}==expected,w
    for i in (-1,ix.count):
        try:
            ix.select(i)
        except IndexError:
            continue
        raise AssertionError(('select bounds',w,i))
    assert all(len(g)<=25 and max(map(len,g.values()))<=3 for g in ix.layers)
    counts['selections']+=ix.count


def verify(w,expected):
    index_check(pairs.Index.from_word(w),w,expected)
    blocks = partners.rectangles(w)
    assert 1<=len(blocks)<=4 and len({frozenset(y) for x,y in blocks})==len(blocks),w
    assert sum(len(x)*len(y) for x,y in blocks)==len(expected),w
    assert {p for x,y in blocks for p in product(x,y)}==expected,w
    got=list(partners.enumerate_pairs(w))
    assert len(got)==len(expected) and set(got)==expected,w
    shapes.add(shape(expected))


def repaired_groups():
    src=inspect.getsource(pairs.groups)
    old='{0, x+1, r+1}, {0, y+1, r+1}'
    new='sorted({0, x+1, r+1}), sorted({0, y+1, r+1})'
    assert old in src or new in src
    namespace={}
    exec(src.replace(old,new), vars(pairs), namespace)
    return namespace['groups']


def order_test(w,expected,candidate):
    # Simulate permitted differences in iteration order of newly allocated
    # equal sets. Ascending on plain tags, descending with a permission.
    reverse=False
    def adversarial_product(x,y):
        if isinstance(x,set):
            x,y = sorted(x,reverse=reverse),sorted(y,reverse=reverse)
        return product(x,y)
    def tagged(a,b,r,m,left,right):
        nonlocal reverse
        reverse = left==3 or right==3
        return candidate(a,b,r,m,left,right)
    with patch.object(pairs,'product',adversarial_product),patch.object(partners,'groups',tagged):
        return set(partners.enumerate_pairs(w))


def exhaustive():
    fixed=repaired_groups()
    first=None
    level=['']
    for n in range(1,21):
        # Balance is hereditary on prefixes.
        level=[w+c for w in level for c in '01' if balanced(w+c)]
        for w in level:
            if len(set(w))<2:
                continue
            e=truth(w)
            verify(w,e)
            counts['balanced through 20']+=1
            if first is None:
                bad=order_test(w,e,pairs.groups)
                if bad!=e:
                    first=w
                    print('First set order divergence',w,'missing',sorted(e-bad),'extra',sorted(bad-e))
            assert order_test(w,e,fixed)==e,w
            with patch.object(pairs,'groups',fixed):
                index_check(pairs.Index.from_word(w),w,e)
            counts['sorted repair + adversarial order']+=1
    if 'product({0, x+1' in inspect.getsource(pairs.groups):
        assert first=='00101001'
    assert len(shapes)==11,shapes
    print('Reduced graphs',sorted(shapes))
    print(counts,flush=True)


def compressed():
    for k in range(1,9):
        for ds in product(range(1,4),repeat=k):
            w=standard_word(ds)
            if len(w)>100:
                continue
            e=truth(w)
            assert complete.count(ds)==len(e),(ds,w,e)
            index_check(pairs.standard(ds),w,e)
            counts['complete length <=100, digits 1..3, k<=8']+=1
            if len(w)<=20:
                for i in range(len(w)):
                    for j in range(i+2,len(w)+1):
                        v=w[i:j]
                        if len(set(v))==2:
                            index_check(pairs.standard(ds,i,j),v,truth(v))
                            counts['small standard intervals']+=1
    for ds in [[1]*10,[1]*11,[2,1,1,1,1],[67,2],[1,1,1,23]]+[
            [rng.randint(1,6) for _ in range(rng.randint(5,12))] for _ in range(100)]:
        w=standard_word(ds)
        i=rng.randrange(max(1,len(w)-10))
        j=min(len(w),i+rng.randint(60,210))
        v=w[i:j]
        if len(set(v))<2:
            continue
        e=truth(v)
        index_check(pairs.standard(ds,i,j),v,e)
        if all(x==1 for x in ds):
            index_check(pairs.fibonacci(i,j),v,e)
        verify(v,e)
        verify(v[::-1],{(len(v)+1-x,len(v)+1-y) for x,y in e})
        verify(v.translate(flip),{(y,x) for x,y in e})
        counts['larger intervals + reversal and complement']+=1
    print(counts,flush=True)


def trims():
    for _ in range(150):
        g=rng.randint(1,6)
        a,b=rng.randint(0,8),rng.randint(0,8)
        m=rng.randint(1,6)
        w='0'*a+'1'+('0'*g+'1')*(m-1)+'0'*b
        for l,r in product(range(-1,4),repeat=2):
            def positions(cell):
                i,j,s,t=cell
                return [q*(g+1)+p+1 for q in range(i,j) for p in range(s,t)]
            got=[p for x,y in pairs.leaf(a,b,g,m,l,r) for p in product(positions(x),positions(y))]
            e=truth(w,l,r)
            assert len(got)==len(e) and set(got)==e,(w,l,r)
            counts['periodic word and trim states']+=1


def expansion():
    for n in range(2,11):
        for v in map(''.join,product('01',repeat=n)):
            if '11' in v or '1' not in v:
                continue
            base=bool(truth(expand(v,2)))
            for ds in ((2,),(3,),(2,2),(2,3),(3,2)):
                w=v
                for u in ds:
                    w=expand(w,u)
                e=truth(w)
                assert len(e)==tight.count(v,ds) and bool(e)==base,(v,ds)
                counts['T expansion counts']+=1
                if len(ds)>1 or (v.count('1')==1 and v[0]!=v[-1]):
                    continue
                parent={s: truth(v,opposite=s) for s in ('','L','R','LR')}
                # Each run starts one after its preceding delimiter, if any.
                starts=[int(v[0])+1+sum(u+1-int(c) for c in v[:i]) for i in range(n)]
                for D in (None,'','L','R','LR'):
                    got=set()
                    for t,f in product(range(1,u+1),(0,1)):
                        left=f if v[0]=='0' else t==u
                        right=1-f if v[-1]=='0' else t==1
                        sides='LR' if D is None else D
                        key=''.join(c for c,enabled in zip('LR',(left,right)) if enabled and c in sides)
                        for i,j in parent[key]:
                            got.add((starts[i-1]+t-1,starts[j-1]-1+u*f))
                    assert got==truth(w,opposite=D),(v,u,D)
                    counts['T transfer position sets']+=1
    for _ in range(40):
        v=''.join(rng.choice(('0','01')) for _ in range(rng.randint(4,9)))
        ds=[rng.choice((2,3)),2,2]
        if '1' in v:
            w=v
            for u in ds:
                w=expand(w,u)
            assert tight.count(v,ds)==len(truth(w)),(v,ds)
            counts['T random depth three']+=1


def mutations():
    # A shift of a selected coordinate and omission of a final directive
    # are actual mutations to the candidate outputs compared to truth.
    ix=pairs.Index.from_word('0100101001')
    e=truth('0100101001')
    assert {(x+1,y) for x,y in map(ix.select,range(ix.count))}!=e
    assert complete.count([2,1])!=len(truth(standard_word([2,1,3])))
    assert tight.count('01',[2,3])!=len(truth(expand(expand('01',3),2)))
    print('Mutants detected: selection shift, directive truncation, reversed T order')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print(platform.python_implementation(),platform.python_version(),'seed',SEED,flush=True)
    exhaustive()
    compressed()
    trims()
    expansion()
    mutations()
    print('PASS',dict(counts))
