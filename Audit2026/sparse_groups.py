"""Finite stand-in for exact sets, targeting the actual maximal group recursion.
Assign arbitrary miss patterns directly and compute expected groups by quantifying targets."""
import ast
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
from itertools import product
from random import Random

class Points(int):
    def intersect(self,q): return Points(self&q)
    def is_empty(self): return self==0
    def is_subset(self,q): return self&q==self
    def coalesce(self): return self
    def n_basic_set(self): return self.bit_count()

def searcher(mutant=False):
    source = Path(__file__).resolve().parents[1] / 'BBWT' / 'notes' / 'sharp.py'
    body=ast.parse(source.read_text())
    body.body=[n for n in body.body if isinstance(n,ast.FunctionDef) and n.name=='target_groups']
    if mutant:
        # Simulate the omission of a legal exclusion branch for a partially covered region.
        for n in ast.walk(body):
            if isinstance(n,ast.If) and 'is_subset' in ast.unparse(n.test):
                n.test=ast.parse('overlap.is_empty()', mode='eval').body
    d={'signs':lambda letters:(0,1), 'LARGE':Points(3), 'center':lambda letters,c:c,
       'twice':lambda letters,maps,c:maps[c], 'leftover':lambda x,y,n:y}
    exec(compile(body,'notes/sharp.py','exec'),d)
    return d['target_groups']

def check(rows,n,f):
    codes=range(n)
    misses={i:tuple(Points(((rows[j]>>i)&1)+2*((rows[j+1]>>i)&1)) for j in (0,2)) for i in codes}
    result=f('abc',misses,codes)
    actual={sum(1<<i for i in gr) for gr in result}
    expected={((1<<n)-1)^m for m in rows if not any(m!=k and (m&k)==m for k in rows)}
    return actual==expected and len(actual)==len(result)

f,g=searcher(),searcher(True)
killed=0
for rows in product(range(16), repeat=4):
    assert check(rows,4,f)
    killed+=int(not check(rows,4,g))
print('exhaustive 65536 correct, skipped-exclusion mutant killed',killed)
rng=Random(601421)
for _ in range(5000):
    rows=[rng.randrange(1<<17) for _ in range(4)]
    assert check(rows,17,f)
print('random 17 centers, 5000 correct, seed=601421')
