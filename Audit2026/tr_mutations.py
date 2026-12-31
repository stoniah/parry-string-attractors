from tr_oracle import literal, word
from pathlib import Path
src = Path(__file__).with_name('tr_oracle.py').read_text().split('if __name__')[0]
for old, new in [('r = l[par[j]] + 1', 'r = l[par[j]] + 2'), ('x >= 2 * h - 1 - a', 'x > 2 * h - 1 - a'), ('y >= 4 * h - 1 - z', 'y > 4 * h - 1 - z'), ('maxn = [h * (6', 'maxn = [h * (7'), ('h - 17,', 'h - 16,')]:
    test = {}
    assert old in src
    exec(src.replace(old, new), test)
    try:
        if old.startswith('r ='):
            for n in range(1, 12):
                for j in range(1, 65):
                    s = word(j, n)
                    assert test['sets'](s) == literal(s), s
        else:
            test['check'](1, 4 if '4 * h' in old else 1 if 'maxn' in old else 2)
    except AssertionError as e:
        print('caught', new, str(e))
    else:
        raise ValueError(new)
print(sum((len({word(j, n) for j in range(1, 4 * (1 << (n - 1).bit_length()) - n + 2)}) for n in range(1, 25))))
