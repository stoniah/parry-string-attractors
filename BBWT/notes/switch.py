"""Binary texts encoding online matrix-vector products in the BBWT.

See switch.md. All coordinates, occurrence numbers, rows and columns are
zero-based. No transform or oracle is needed to construct a text or a trace.
"""
from dataclasses import dataclass

HEAD = '00000101'
MARK = '00011'


def field(number, width):
    assert 0 <= number < 1 << width
    return ''.join(bit+'1' for bit in format(number, f'0{width}b'))


def marker(k, i, dummy=False):
    return MARK+field(i, k.bit_length())+('11' if dummy else '01')


@dataclass(frozen=True)
class Instance:
    text: str
    switches: tuple
    probes: tuple
    starts: tuple
    before: int
    queries: tuple

    def state(self, v, probe=None):
        """For checking only. Trace generators use precomputed positions."""
        assert len(v) == len(self.switches)
        a = list(self.text)
        for pos, bit in zip(self.switches, v):
            if bit:
                a[pos] = '0'
        if probe is not None:
            a[self.probes[probe]] = '0'
        return ''.join(a)

    def changes(self, old, new):
        """Only vector-bit changes, in O(number of columns) time."""
        if len(old) != len(self.switches) or len(new) != len(old):
            raise ValueError('vector dimension')
        for p, x, y in zip(self.switches, old, new):
            if x != y:
                yield p, '0' if y else '1'

    def read(self, access):
        """Boolean product by one fixed access per row on the basic text."""
        return [int(access(p) == '0') for p in self.starts]

    def read_rank(self, rank):
        """rank(c, end) counts c strictly before end on the basic text."""
        return [1-(rank('1', p+1)-self.before-i) for i, p in enumerate(self.starts)]

    def read_select(self, select):
        """Integer product by select on the basic text."""
        return [select('1', self.before+i)-p for i, p in enumerate(self.starts)]

    def read_runs(self, substitute, runs):
        """Substitute one bit, read the run count and restore, for each row."""
        baseline = runs()
        ans = []
        for p in self.probes:
            substitute(p, '0')
            diff = runs()-baseline
            substitute(p, '1')
            assert diff in (0, 2)
            ans.append(diff//2)
        return ans


def encode(matrix, run_probes=False):
    """Build the all-zero-vector state once, in time linear in its encoding."""
    k = len(matrix)
    h = len(matrix[0]) if k else 0
    if not k or not h or not all(len(row) == h and all(x in (0, 1) for x in row)
                                for row in matrix):
        raise ValueError('expected a nonempty rectangular bit matrix')
    a, b = h.bit_length(), (2*k).bit_length()

    def cell(g, t, off=False):
        return HEAD+'01'+field(g, a)+('11' if off else '01')+field(t, b)

    def tag(i, query):
        return HEAD+'1'+str(int(query))+marker(k, i)+'1'

    parts = []
    switches = []
    probes = [None]*k
    queries = [None]*k
    pos = cells = 0

    def emit(s, count=True):
        nonlocal pos, cells
        parts.append(s)
        pos += len(s)
        cells += int(count)

    if run_probes:
        for i in reversed(range(k)):
            dummy = marker(k, i, True)
            emit(dummy, False)
            probes[i] = pos+len(dummy)-2
            emit(dummy, False)

    thresholds = [[cell(h-j, 2*(k-i)-1) for j in range(h)] for i in range(k)]
    for j in range(h):
        switches.append(pos+len(HEAD)+2+2*a)
        emit(cell(h-j, 0, True))
        for i in range(k):
            emit(cell(h-j, 2*(k-i)))
            if matrix[i][j]:
                emit(tag(i, False))
                for t in range(j):
                    emit(thresholds[i][t])

    for i in reversed(range(k)):
        emit(cell(0, 0))
        queries[i] = pos+len(HEAD)+2
        emit(tag(i, True))
        for s in thresholds[i]:
            emit(s)

    if run_probes:
        emit('0000001', False)
        for i in range(k):
            emit('0'+marker(k, i)*2, False)

    data = sum(map(sum, matrix))
    starts = []
    if not run_probes:
        off = 3*cells+data
        for row in matrix:
            starts.append(off)
            off += sum(row)+1

    return Instance(''.join(parts), tuple(switches), tuple(probes) if run_probes else (),
                    tuple(starts), cells+data, tuple(queries))
