"""Check rf-l83's generated and emitted four-factor extension.

Adapted from minimalsm, recursion.fast PR 308 (0757e4c7). The --source-only
mode checks the generator before Linux cross-compilation. Run without flags
afterward to check every emitted site.
Run with python3 -I tools/check83.py [CONTROL_PROVER] from submissions/final.
Pass the non-affine rf-l84 prover directory to check the entire assembly delta.
Uses the formal polynomial approach of our earlier rf-l70 checker.
Every byte lane has the same computation. A linear form is a set of
singletons. A product is a set of commutative monomials, reduced mod 2.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1] / 'prover'


def multiply(a, b):
    out = set()
    for x, y in product(a, b):
        out ^= {tuple(sorted(x + y))}
    return frozenset(out)


def check(text, expected_reads, pointers=None):
    registers = {}
    variables = [frozenset([(i,)]) for i in range(64)]
    prior = [frozenset([(-i-1,)]) for i in range(65)]
    acc = prior.copy()
    written = set()
    reads = 0
    counts = Counter()
    # Infer the three disjoint pointer arguments by their first use.
    # The accumulator has exactly one separate high slot, updated last.
    ptrs = {}
    pending = None

    def memory(arg):
        offset, reg = re.fullmatch(r'(\d*)\((%\w+)\)', arg).groups()
        offset = int(offset or '0')
        assert offset % 64 == 0
        return reg, offset // 64

    def ptr(role, reg):
        assert ptrs.setdefault(role, reg) == reg
        assert len(set(ptrs.values())) == len(ptrs)

    def read(arg):
        nonlocal reads
        if arg.startswith('%zmm'):
            return registers[arg]
        base, i = memory(arg)
        ptr('inputs', base)
        reads += 1
        return variables[i]

    for line in text.strip().splitlines():
        if not line.strip():
            continue
        op, operands = line.split(None, 1)
        args = [v.strip() for v in operands.split(',')]
        dest = args.pop()
        counts[op] += 1
        if pending is not None:
            addr, val, i = pending
            assert op == 'vmovdqa64' and args == [val] and dest == addr
            assert i not in written
            written.add(i)
            acc[i] = registers[val]
            pending = None
            continue
        assert re.fullmatch(r'%zmm(?:[0-9]|[12][0-9]|3[01])', dest)
        if op == 'vmovdqa64':
            assert len(args) == 1
            registers[dest] = read(args[0])
        elif op == 'vpxorq':
            a, b = args
            registers[dest] = read(a) ^ read(b)
        elif op == 'vgf2p8mulb':
            a, b = args
            registers[dest] = multiply(read(a), read(b))
        else:
            assert op == 'vpternlogq'
            imm, a, b = args
            assert int(imm[1:], 0) == 0x96 and imm[0] == '$'
            if '(' in a and memory(a)[0] != ptrs['inputs']:
                base, i = memory(a)
                if len(written) == 64:
                    ptr('hi', base)
                    assert i == 0
                    i = 64
                else:
                    ptr('lo', base)
                    assert i < 64
                pending = (a, dest, i)
                x = acc[i]
            else:
                x = read(a)
            registers[dest] ^= x ^ read(b)

    assert pending is None and written == set(range(65))
    assert len(ptrs) == 3 and reads == expected_reads
    if pointers is not None:
        assert ptrs == pointers
    # Independent specification. Rows and columns independently select
    # a vertex, an edge, or the whole square. Exclude vertex x vertex.
    groups = [(0,), (1,), (2,), (3,), (0, 1), (2, 3), (0, 2), (1, 3), (0, 1, 2, 3)]
    for k, l in product(range(9), repeat=2):
        if k < 4 and l < 4:
            continue
        index = (4*(k-4)+l if l < 4 else (20+4*k+l-4 if l < 8 else 56+k))
        q = [4*i+j for i, j in product(groups[k], groups[l])]
        expected = prior[index]
        for f in (0, 2):
            for a, b in product(q, repeat=2):
                expected ^= {(16*f+a, 16*(f+1)+b)}
        assert acc[index] == expected, (k, l, index)
    return tuple(sorted(counts.items()))


def bodies(assembly):
    for body in re.findall(r'#APP\n(.*?)#NO_APP', assembly, re.S):
        if body.count('vgf2p8mulb') == 130 and body.count('vmovdqa64') >= 65:
            yield body


def audit(root, reads, *, source_only=False):
    src = (root / 'crates/keccak_gkr/src/skip_ext.rs').read_bytes()
    assert src == subprocess.check_output([sys.executable, '-I', root / 'tools/skip-ext-asm.py'])
    asm = src.decode().split('unsafe fn extend4_asm(')[1]
    lines = re.findall(r'^\s*"(v[^"]+)",', asm, re.M)
    text = '\n'.join(lines).replace('{lo}', '%rax').replace('{hi}', '%rcx').replace('{v}', '%rdx')
    counts = check(text, reads, dict(inputs="%rdx", lo="%rax", hi="%rcx"))
    print('generator and source verified', dict(counts))
    if source_only:
        return text
    found = Counter(check(body, reads) for body in bodies((root / 'prover-v4.s').read_text()))
    assert set(found) == {counts} and found[counts] == 10
    print(found[counts], 'v4 bodies, 65 formal identities each,', reads, 'input vectors each')
    return text


def outside(root, reads):
    """Replace the checked bodies by their input, low and high register names."""
    asm = (root / 'prover-v4.s').read_text()
    out = []
    cursor = 0
    for body in bodies(asm):
        start = asm.index(body, cursor)
        inputs = re.search(r'\((%\w+)\)', body)[1]
        # Store addresses determine the two accumulators independently of
        # any loads. The separate high destination is the final store.
        stores = re.findall(r'vmovdqa64\s+%zmm\d+,\s*\d*\((%\w+)\)', body)
        assert len(stores) == 65
        ptrs = dict(inputs=inputs, lo=stores[0], hi=stores[-1])
        check(body, reads, ptrs)
        out.extend((asm[cursor:start], tuple(ptrs.values())))
        cursor = start + len(body)
    out.append(asm[cursor:])
    assert len(out) == 21
    return out


def compare(control):
    audit(control, 160)
    for tier in ('prover-v2.s', 'prover-v4p.s'):
        assert (control / tier).read_bytes() == (ROOT / tier).read_bytes()
    assert outside(control, 160) == outside(ROOT, 124)
    print('v2, v4p, v4 surrounding assembly and all pointer registers unchanged')


if __name__ == '__main__':
    source_only = sys.argv[1:] == ["--source-only"]
    audit(ROOT, 124, source_only=source_only)
    if not source_only and len(sys.argv) > 1:
        compare(Path(sys.argv[1]))
