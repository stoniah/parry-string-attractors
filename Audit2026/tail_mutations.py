"""Mutation checks for compact._Index without changing the product file."""
from pathlib import Path
import tails as chk
from itertools import product
from random import Random

src=Path('Transversals/compact.py').read_text()
for old,new in [
    ('q -= p','q -= 0'),
    ('if a == forbid:', 'if False:'),
    ('i <= pos','i < pos'),
    ('copies[u] += copies[v]','copies[u] += 1'),
    ('i+sizes[u]','i+sizes[u]-1'),
    ('-self.depth[u]-width','-self.depth[u]-width+1'),
]:
    assert src.count(old)==1
    code=src.replace(old,new)
    mod={}
    exec(compile(code,'<mutation>','exec'),mod)
    class Index(mod['_Index']):
        def _char(self,i):
            self.pulls+=1
            return super()._char(i)
    chk.Checked=Index
    chk.rng=Random(31122026)
    try:
        for n in range(10):
            for w in product(range(2),repeat=n):
                if w and min(w)!=0:continue
                chk.run(w)
    except (AssertionError,ValueError,IndexError) as err:
        print(old,'->',new,'detected',w,type(err).__name__)
    else:
        raise AssertionError(('survived', old,new))
