"""Independent grammar-distance oracle for Transversals/marked.py.
Run in the checkout root with python3 -B Audit2026/grain.py.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from itertools import product
from pathlib import Path
from Transversals.marked import _Grammar

def oracle(rules, marks):
    # Unfold every occurrence. Record its exclusive end in B-count coordinates.
    ends = []
    visited_width = 0
    def visit(v):
        nonlocal visited_width
        if v < 3:
            visited_width += int(v == 0)
        else:
            for c in rules[v-3]:
                visit(c)
        ends.append((v, visited_width))
    visit(2+len(rules))
    dist = [visited_width]*(3+len(rules))
    for v, end in ends:
        for i in marks:
            if i>=end:
                dist[v] = min(dist[v], i-end)
    return dist

def test(rules, G, stop_first=False):
    g=G(3)
    # arbitrary valid DAG, including non-AVL shapes
    for a,b in rules:
        g.pair.append((a,b))
        g.width.append(g.width[a]+g.width[b])
    n=g.width[-1]
    if n==0:
        return 0
    if n<=5:
        queries = [tuple(i for i in range(n) if m>>i&1) for m in range(1<<n)]
    else:
        queries = [(),tuple(range(n))]+[(i,) for i in range(n)]
    queries.append(tuple(reversed(range(n)))+(0,))
    for marks in queries:
        got=g.distances(2+len(rules), iter(marks))
        expected=oracle(rules, marks)
        if (got[1:3]!=expected[1:3] if stop_first else got!=expected):
            if stop_first:
                return (rules, marks, got, expected)
            raise AssertionError((rules,marks,got,expected))
    return len(queries)

def grammars():
    for k in range(1,5):
        yield from product(*(product(range(i),repeat=2) for i in range(3,3+k)))

def main():
    source=(Path(__file__).resolve().parents[1]/'Transversals/marked.py').read_text()
    for before, after in [('dist[v]+self.width[y]', 'dist[v]'),
                          ('reversed(range(len(self.pair)))', 'range(len(self.pair))'),
                          ('min(dist[x], pos)', 'min(dist[x], pos+1)')]:
        assert source.count(before)==1
        ns={'__package__':'Transversals'}
        exec(source.replace(before,after),ns)
        for rules in grammars():
            result=test(rules,ns['_Grammar'],True)
            if isinstance(result,tuple):
                print('mutant replacing',before,'by',after,'detected', result)
                break
        else:
            raise AssertionError('surviving mutant')
    n=positive=queries=0
    for rules in grammars():
        n+=1
        tested=test(rules,_Grammar)
        positive+=int(tested>0)
        queries+=tested
    print(n, 'grammars',positive,'positive width',queries,'queries')
if __name__=='__main__':
    main()
