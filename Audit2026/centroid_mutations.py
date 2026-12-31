from pathlib import Path
import centroid_check as t
source=Path('Transversals/centroid.py').read_text()
mut=[
 ('flip=True','flip=False',lambda:t.dag([(0,1),(2,0),(3,0),(4,1),(5,0)])),
 ('+1)//2',')//2',lambda:t.test_weights((1,1,1,1,1,1,1,1))),
 ('copies[b] += copies[v]','copies[b] = copies[v]',lambda:t.enum(4)),
 ('(tail-1).bit_length()','1',lambda:t.test_weights((1,)*256)),
]
for a,b,f in mut:
    assert source.count(a)==1
    d={'__package__':'Transversals'}
    exec(source.replace(a,b),d)
    t._Rules=d['_Rules']
    try: f()
    except Exception as e: print('caught',a,type(e).__name__)
    else: raise AssertionError(('survived',a))
