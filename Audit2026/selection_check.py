from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from Transversals.deletions import _select
source=Path('Transversals/deletions.py').read_text()
mut={}
exec(source.replace('if x > pivot','if x < pivot'),mut)
r=Random(62013)
killed=False
for cap in range(1,101):
    for n in range(cap+1,2*cap+1):
        keys=list(range(n))
        r.shuffle(keys)
        assert _select(keys,cap-1)==cap-1
        if not killed:
            try: killed=mut['_select'](keys,cap-1)!=cap-1
            except IndexError: killed=True
            if killed:print('mutant killed',cap,n,keys)
print('checked 5050 rows')

assert killed
