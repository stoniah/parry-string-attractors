"""Cross-check every symbolic four-exception edge by direct row positions.

Install islpy. Run with assertions enabled.
The oracle uses five unknown *input* gaps and all ordered full-row events.
No McMahon digits, reflected labels, basis sampling or affine independence
assumption is needed. Only the comparison calls the manuscript implementation.
"""
from itertools import permutations
import sys
from pathlib import Path
import islpy as isl

ABC = 'acde'
FORMS = tuple('a'+''.join(o) for o in permutations(ABC[1:]))
ZERO = isl.Map('{[a,b,c,d]->[e,f,g,h]: false}')
SAFE = isl.Map('{[a,b,c,d]->[e,f,g,h]: a,b,c,d,e,f,g,h >= 0 and a+b+c+d=e+f+g+h}')

def project(order, gaps, dest):
    """Eliminate the initial cut. Output gap j follows the j-th exception."""
    start = order.index(0)
    z = []
    tag = ''
    for col, letter in enumerate(dest):
        i = (start+col) % 4
        tag += ABC[order[i]]
        val = gaps[i+1]
        if i == 3:
            val = '('+val+'+'+gaps[0]+')'
        z.append(letter+'='+val)
    return tag, z

def direct(u, mutant=False):
    maps = {(a,b): ZERO for a in FORMS for b in FORMS}
    count = 0
    inp = ['y'+str(i) for i in range(5)]
    for cut in permutations(range(4)):
        src, constraints = project(cut, inp, 'abcd')
        for low in permutations(range(u)):
            for high in permutations(range(u,4)):
                count += 1
                # A low record wins against every high. High-only prefix
                # records depend on the ordering of high full rows.
                keys = tuple(range(u))+high
                starts = [i for i,x in enumerate(cut)
                          if all(keys.index(x)<keys.index(y) for y in cut[:i])]
                pred, g = {}, {}
                s = inp[4]
                for i,j in zip(starts, starts[1:]+[4]):
                    for t in range(i,j):
                        x = cut[t]
                        pred[x] = cut[j-1 if t==i else t-1]
                        g[x] = inp[t]
                    if cut[i] < u:
                        if s == inp[4]:
                            s = inp[i]
                        g[cut[i]] = inp[j]
                assert set(g.values()) | {s} == set(inp)
                clauses = [v+'>=0' for v in inp] + constraints
                # A tie in run lengths orders exceptions by label.
                for side in [low, high]:
                    for x,y in zip(side,side[1:]):
                        strict = (x>y) != mutant
                        lhs, rhs = (x,y) if x<u else (y,x)
                        clauses.append(g[lhs]+('<' if strict else '<=')+g[rhs])
                # Count preceding rows directly, separately on each side.
                pos = ['-1']
                for i,x in enumerate(low):
                    # Every earlier event supplies all G+1 rows.
                    # Later labels contribute G_x rows and possibly a tie.
                    const = i + sum(y<x for y in low[i+1:])
                    terms = [g[y] for y in low[:i]]+[g[x]]*(u-i)+[str(const)]
                    pos.append('('+'+'.join(terms)+')')
                prefix = [g[y] for y in low]+[str(u),s]
                for i,x in enumerate(high):
                    # Only earlier high events have anything before x.
                    terms = prefix + ['('+g[y]+'-'+g[x]+'+'+str(int(y<x))+')'
                                       for y in high[:i]]
                    pos.append('('+'+'.join(terms)+')')
                pos.append('(4+'+'+'.join(inp)+')')
                out = ['('+v+'-('+w+')-1)' for w,v in zip(pos,pos[1:])]
                dst, more = project([pred[x] for x in low+high], out, 'efgh')
                clauses += more
                piece = isl.Map('{[a,b,c,d]->[e,f,g,h]: exists '+','.join(inp)+
                                 ': '+' and '.join(clauses)+'}')
                maps[src,dst] = maps[src,dst].union(piece)
    return {ab:r.coalesce() for ab,r in maps.items()}, count

def compare():
    if not __debug__:
        raise RuntimeError('Assertions required')
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"BBWT"/"notes"))
    import isolated
    print(sys.version.split()[0], 'islpy', isl.__version__, flush=True)
    for u in range(5):
        d, count = direct(u)
        original = isolated.relation(u)
        assert original.keys() == d.keys()
        pieces = 0
        for ab, r in d.items():
            assert r.is_subset(SAFE), (u,ab,str(r.subtract(SAFE).sample()))
            assert original[ab].is_equal(r), (u,ab,str(r.subtract(original[ab]).sample()),
                                               str(original[ab].subtract(r).sample()))
            pieces += not r.is_empty()
        print('rank',u,'charts',count,'equal',len(d),'nonempty',pieces,flush=True)
        if u == 1:
            mutated, _ = direct(u, True)
            diff = [ab for ab in d if not d[ab].is_equal(mutated[ab])]
            assert diff
            ab = diff[0]
            print('reversed tie mutation changes',len(diff),'order pairs, e.g.',ab,
                  d[ab].subtract(mutated[ab]).sample(),flush=True)
if __name__ == '__main__':
    compare()
