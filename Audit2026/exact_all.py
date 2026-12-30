"""Run from the root with PYTHONPATH=. See exact.md."""
import sys, random, itertools as it, hashlib
from collections import defaultdict, Counter
from pathlib import Path
from ExactLength.collection import CollectionIndex
from ExactLength.index import _Ranges

assert Path(sys.modules['ExactLength.index'].__file__).resolve()==Path('ExactLength/index.py').resolve()
assert Path(sys.modules['ExactLength.collection'].__file__).resolve()==Path('ExactLength/collection.py').resolve()
def line_of(prefix):
    (lineno,)= [i for i,line in enumerate(Path('ExactLength/collection.py').read_text().splitlines(),1) if line.strip().startswith(prefix)]
    return lineno

SCAN,MERGE,CELL=(line_of(x) for x in ('gap(b, len(names))','crossing = size-stops.', 'gap(b, i)'))
SEED=1039441
rng=random.Random(SEED)

def graph(t):
    # Independently intern suffix trie states by right language, then suppress unary states.
    tree={}
    for i in range(len(t)):
        node=tree
        for c in t[i:]:
            node=node.setdefault(c,{})
    nodes={}
    def intern(node):
        k=tuple(sorted((b,intern(child)) for b,child in node.items()))
        return nodes.setdefault(k,len(nodes))
    intern(tree)
    nodes=list(nodes)
    ids={i:j for j,i in enumerate(i for i in range(len(nodes)-1,-1,-1) if len(nodes[i])!=1)}
    edges=[]
    for i in ids:
        out=[]
        for a,v in nodes[i]:
            length=1
            while len(nodes[v])==1:
                (_,v),=nodes[v]
                length+=1
            out.append((a,ids[v],length))
        rng.shuffle(out)
        edges.append(out)
    return edges

def oracle(docs,alphabet):
    # Literal sets within each document, no use of paths or graph.
    ans=defaultdict(int)
    for k,t in enumerate(docs):
        factors={t[i:j] for i in range(len(t)+1) for j in range(i,len(t)+1)}
        for w in factors:
            for a in alphabet:
                p=w+(a,)
                if p not in factors and p[1:] in factors:
                    ans[True,p]|=1<<k
            if len(w)>=2:
                mid=w[1:-1]
                if (sum((a,)+mid in factors for a in alphabet)>=2 and
                    sum(mid+(a,) in factors for a in alphabet)>=2):
                    ans[False,w]|=1<<k
    bins=defaultdict(set)
    for (absent,w),m in ans.items():
        bins[absent,m,None].add(w)
        bins[absent,m,len(w)].add(w)
    return bins

stats=Counter()
def check(docs,Cls=CollectionIndex,extra=2,both_orientations=True,trace=False):
    stats['collections']+=1
    sig=len(set(sum(docs,())))
    assert set(sum(docs,()))==set(range(sig))
    marks=list(range(sig,sig+len(docs)+1))
    rng.shuffle(marks)
    T=(marks[0],)+sum((t+(m,) for t,m in zip(docs,marks[1:])),())
    bins=oracle(docs,range(sig+extra))
    queries=set(bins)
    masks=(range(1,1<<len(docs)) if len(docs)<9 else
           [1,1<<(len(docs)-1),(1<<len(docs))-1,*[rng.randrange(1,1<<len(docs)) for _ in range(20)]])
    for m in masks:
        for mode in (False,True):
            queries.add((mode,m,None))
            queries.add((mode,m,2+max(map(len,docs))))
    for rev in ((False,True) if both_orientations else (False,)):
        t=T[::-1] if rev else T
        g=graph(t)
        if trace:
            ticks=Counter()
            def tracer(frame,event,arg):
                if event=='line' and frame.f_code.co_filename.endswith('ExactLength/collection.py'):
                    ticks[frame.f_lineno]+=1
                return tracer
            sys.settrace(tracer)
        ind=Cls(g,documents=len(docs),reverse=rev,extra=extra)
        if trace:
            sys.settrace(None)
            dgs=dg(t,sig)
            e=sum(map(len,g))
            # Number of visited right columns over occurring left masks.
            assert ticks[SCAN]==dgs,(ticks[SCAN],dgs)
            assert ticks[MERGE]<=dgs
            assert ticks[CELL]<=e
            stats['trace_e']+=e
            stats['trace_deg_g']+=dgs
            stats['trace_active_merges']+=ticks[MERGE]
            stats['trace_hard_cells']+=ticks[CELL]
        stats['orientations']+=1
        assert ind.lengths==tuple(map(len,docs))
        assert dict(ind.counts)=={k:len(v) for k,v in bins.items()},(docs,rev,ind.counts,bins)
        for mode,m,n in queries:
            out=[]
            for row in ind.report(m,n,absent=mode):
                if len(row)==1:
                    out.append(row)
                else:
                    a,i,j,b=row
                    assert 0<=i<=j<=len(T)-2
                    out.append((a,)+T[i+1:j+1]+(b,))
            assert set(out)==bins.get((mode,m,n),set()) and len(out)==len(set(out)),(docs,rev,mode,m,n,out,bins[mode,m,n])
            assert ind.count(m,n,absent=mode)==len(out)
            stats['queries']+=1
            stats['descriptors']+=len(out)

def dg(t,sig):
    left=defaultdict(set)
    right=defaultdict(set)
    masks=defaultdict(set)
    doc=-1
    for i,a in enumerate(t):
        if a>=sig:
            doc+=1
            continue
        for j in range(i,len(t)):
            if t[j]>=sig:break
            masks[t[i:j+1]].add(doc)
            left[t[i:j+1]].add(t[i-1])
            right[t[i:j+1]].add(t[j+1])
    left[()]=right[()]=set(t)
    return sum(len({frozenset(masks[(a,)+w]) for a in left[w] if a<sig})*sum(b<sig for b in right[w])
        for w in left if len(left[w])>=2 and len(right[w])>=2)

def exhaust():
    for d in (1,2,3,4):
        for n in range(7):
            for w in it.product(range(2),repeat=n):
                if w and min(w)>0:continue
                for cuts in it.combinations_with_replacement(range(n+1),d-1):
                    bounds=(0,)+cuts+(n,)
                    yield tuple(w[a:b] for a,b in zip(bounds,bounds[1:]))

def canonical(docs):
    names={}
    return tuple(tuple(names.setdefault(c,len(names)) for c in w) for w in docs)

def random_cases():
    for i in range(240):
        sigma=rng.randint(1,9)
        docs=tuple(tuple(rng.randrange(sigma) for _ in range(rng.randint(0,30))) for _ in range(rng.randint(1,7)))
        yield canonical(docs)
    for i in range(1,10):
        row=tuple(range(i))
        yield (row,row,row[::-1],(),row)
        yield ((0,)*i,(0,)*(2*i),(),(1,0)*i,(1,0,1)*i)
        yield canonical(tuple(tuple(a for a in range(2**i if i<6 else 42) if a & (1<<j)) for j in range(min(i,6))))

def mutate():
    src=Path('ExactLength/collection.py').read_text()
    for before,after in [
        ('size-stops.get((x, b, m), 0)','size'),
        ('mask & ~present','mask'),
        ('elif mask:', 'elif False:'),
        ('b != batch.skip','True'),
        ('put(False, both & m,','put(False, m,'),
        ('min(lo, l), max(hi, r), count+n','lo, hi, count+n')]:
        assert src.count(before)==1
        env={}
        exec(compile(src.replace(before,after),'mutant','exec'),env)
        for docs in it.chain(exhaust(), random_cases()):
            try: check(docs,env['CollectionIndex'],extra=0,both_orientations=False)
            except Exception as e:
                print('KILLED',before,docs,type(e).__name__)
                break
        else: raise RuntimeError(before)

    src=Path('ExactLength/index.py').read_text()
    before='(prev == parent) if even else (nxt == parent)'
    assert src.count(before)==1
    env={}
    exec(compile(src.replace(before,'prev == parent'),'mutant','exec'),env)
    v=list(env['_Ranges'](range(64))._walk(0,64,100))
    assert v[-63:]==[None]*63 and [i for i in v if i is not None]==list(range(64))
    print('KILLED entry-only, correct output but 63 empty final ticks')

def delay(arr,lo,hi,h):
    v=list(arr._walk(lo,hi,h))
    out=[i for i in v if i is not None]
    assert sorted(out)==[i for i in range(lo,hi) if arr.keys[i][0]<=h]
    blanks=maxgap=0
    for x in v:
        blanks=blanks+1 if x is None else 0
        maxgap=max(maxgap,blanks)
    assert maxgap<=6 and blanks<=4
    if out: assert v[0] is not None
    else: assert len(v)<=1
    stats['queries']+=1
    stats['ticks']+=len(v)
    stats['max_blank']=max(stats['max_blank'],maxgap)
    stats['max_end']=max(stats['max_end'],blanks)

def delays():
    for n in range(9):
        for values in it.product(range(3),repeat=n):
            arr=_Ranges(values)
            for i in range(n+1):
                for j in range(i,n+1):
                    for h in range(-1,3): delay(arr,i,j,h)
    print('delay exhaustive',stats)
    for n in (31,32,33,127,128,129,1023,1024,1025,4096):
        for values in (list(range(n)), list(reversed(range(n))), [0]*n, [rng.randrange(10) for _ in range(n)]):
            arr=_Ranges(values)
            for k in range(90):
                lo,hi=sorted(rng.sample(range(n+1),2))
                delay(arr,lo,hi,rng.choice((0,n,5,n//2)))
    print('delay total',stats)

if __name__=='__main__':
    print('seed',SEED,sys.version)
    for name in ('ExactLength/collection.py','ExactLength/index.py','Transversals/compact.py','Transversals/containment.py'):
        print('sha256',name,hashlib.sha256(Path(name).read_bytes()).hexdigest())
    if 'mutate' in sys.argv: mutate()
    stats.clear();rng.seed(SEED)
    if 'delay' in sys.argv: delays()
    stats.clear();rng.seed(SEED)
    if 'all' in sys.argv:
        for docs in exhaust(): check(docs)
        print('binary',stats)
        stats.clear()
        for docs in random_cases():check(docs,trace=True)
        print('random',stats)
        stats.clear()
        for d in (31,32,63,64):
            check(((),)*d,trace=True)
            check(tuple((i,0) for i in range(d)),trace=True)
            check(tuple((0,1,1,0) if i in (0,d-1) else (1,0) for i in range(d)),trace=True)
        for d in (3,4,5,6):
            check(tuple(tuple(a-1 for a in range(1,1<<d) if a & (1<<j)) for j in range(d)),trace=True)
        print('word boundaries and distinct masks',stats)
