"""Binary large entries. Direct special factors and a single inverse column."""
from itertools import product


def branching(text):
    suffixes = sorted(text[i:] for i in range(len(text)))
    out = {}
    for a,b in zip(suffixes, suffixes[1:]):
        i = 0
        while a[i] == b[i]:
            i += 1
        out.setdefault(a[:i], set()).update((a[i], b[i]))
    return out


def check(h):
    tail = ['0'+''.join(c+'0' for c in bits) for bits in product('01',repeat=h)]
    u = ''.join(v[::-1]+'111'+v for v in tail)
    b = '0'+u
    t = b+'1'
    text = '#'+b+'0'+b+'1'+u+'1$'
    left = {s[::-1] for s in branching(text[::-1])}
    words = {s+c for s, followers in branching(text).items()
             if not s or s[1:] in left for c in followers}
    assert '111' in words and t in words
    column = {}
    for p in sorted(words, key=len):
        if '111' not in p or p not in t:
            continue
        value = int(p=='111')
        for q, x in column.items():
            value -= x*sum(p.startswith(q,j) for j in range(len(p)))
        column[p] = value
    assert column == {'111': 1, t: -(1<<h)}
    print(h, len(text)-2, len(words), column[t])


if __name__ == '__main__':
    for h in range(1,7):
        check(h)
