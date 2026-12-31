"""Negative controls run isolated mutants against the independent checks."""
from pathlib import Path
import subprocess
import sys
import tempfile


def kill(name, pattern, replacement):
    here = Path(__file__).parent
    original = (here / (name+'.py')).read_text()
    assert original.count(pattern) == 1
    with tempfile.TemporaryDirectory() as work:
        Path(work, name+'.py').write_text(original.replace(pattern, replacement))
        test = name+'_check.py'
        Path(work, test).write_text((here / test).read_text())
        result = subprocess.run([sys.executable, '-B', test], cwd=work, capture_output=True)
        assert result.returncode and b'AssertionError' in result.stderr, result.stderr[-350:]
        print('detected', name, pattern)


if __name__ == '__main__':
    kill('epochs', 'self.live.restore(saved)', 'pass')
    kill('epochs', 'self.pending.popleft()', 'self.pending.pop()')
    kill('epochs', 'for _ in range(2):', 'for _ in range(1):')
    kill('lengths', 'self.gap = right.lo', 'self.gap = 0 if True else right.lo')
    kill('lengths', 'if (a.last, b.first) == (left.hi, right.lo)', 'if True')
    kill('lengths', 'return self.beta\n', 'return self.beta + 1\n')
