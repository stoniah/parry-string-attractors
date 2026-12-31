"""In-memory mutations of the explicit family construction."""
from pathlib import Path
import compact_check as oracle

src = Path('Transversals/four.py').read_text()
for old, new in [
    ('range(4)', 'range(3)'),
    ('conflict(*first)', 'pass'),
    ('conflict(v, bind[x][3])', 'pass'),
    ('max(stop, i)', 'i'),
    ('mark[x]+offset', 'mark[x]'),
]:
    assert src.count(old) == 1
    env = {'__name__': 'Transversals.four'}
    exec(compile(src.replace(old, new), '<mutant>', 'exec'), env)
    oracle.witnesses = env['witnesses']
    try:
        for n in range(11):
            for w in oracle.words(n):
                if len(w) == n:
                    oracle.check(w, False)
    except (StopIteration, AssertionError, RuntimeError) as err:
        print(old, w, type(err).__name__, flush=True)
    else:
        raise AssertionError(('survived', old))
