"""Static scheduling comparison on real emitted loops.
python3 -B mca80.py PROVER-V4.S LLVM-MCA

This targets this revision of the v4 assembly. Check the loop bounds
and exact instruction counts again after changing compiler or kernels.
"""
from functools import partial
from pathlib import Path
import re
import subprocess
import sys


def run_mca(executable, name, section, it=40):
    ops = [l for l in section if l.startswith('\t') and l.strip() and not l.strip().startswith(('.', '#'))]
    source = '\n'.join(ops) + '\n'
    assert 'callq' not in source
    output = subprocess.check_output(
        [executable, '-mtriple=x86_64-linux', '-mcpu=znver4',
         '-iterations=' + str(it), '-instruction-info=false', '-resource-pressure=false'],
        text=True, input=source)
    cycles = int(re.search(r'Total Cycles:\s+(\d+)', output)[1]) / it
    print(name, len(ops), 'instructions', cycles, 'cycles',
          source.count('vpclmulqdq'), 'CLMUL', source.count('(%rsp)'), 'stack refs')
    return cycles


def function(s, method):
    label = re.search(r'^_R.*5cycleNtB\w+4Plan' + method + r'\w*:$', s, re.M)
    f = s[label.start():s.index('.Lfunc_end', label.start())].splitlines()
    loops = []
    for i, line in enumerate(f):
        target = re.match(r'^\s+j\w+\s+([.\w]+)$', line)
        if target and target[1] + ':' in f[:i]:
            k = f.index(target[1] + ':')
            loops.append((k + 1, i + 1))
    return f, loops


def compare(path, executable):
    measure = partial(run_mca, executable)
    s = Path(path).read_text()
    # The unchanged fallback is the actual bd934d43 inner loop. Ignore
    # its branch, lane setup and final reduction in the comparison.
    inner = s.split('.Lrf_quad_inner:')[1].split('jne')[0].splitlines()
    assert sum('vpclmulqdq' in l for l in inner) == 88
    old = measure('bd934d43 eight positions', inner) * 200
    f, loops = function(s, '6encode')
    (a, b), (c, d) = loops
    assert c < a < b < d
    # One group covers eight cycles. Expand all four iterations
    # of the inner loop so plan loads and spills are priced once.
    group = f[c:a] + f[a:b] * 4 + f[b:d]
    assert sum('vpclmulqdq' in l for l in group) == 200
    encode = measure('rf-l80 eight cycles, four rows', group) * 40
    f, loops = function(s, '4sums')
    (a, b), (c, d) = loops
    assert a < b < c < d
    assert sum('vpclmulqdq' in l for l in f[a:b]) == 48
    assert sum('vpclmulqdq' in l for l in f[c:d]) == 18
    pair = measure('rf-l80 eight factor pairs', f[a:b]) * 80
    tail = measure('rf-l80 eight T values', f[c:d]) * 40
    # Charge the entire new horizontal reduction and correction. Give
    # no credit for eliminating the old reduction or for loop setup.
    end = next(k for k, l in enumerate(f) if 'retq' in l)
    post = measure('rf-l80 finish', f[d:end], 15)
    new = pair + tail + post
    print('cycles per quad, parent, initial, folded', old, new + encode, new)
    # 16 full data trees, 24 layers each. A layer of 1,024 rows
    # has 256 initial quads and 64+16+4+1 folded quads.
    diff = 16 * 24 * (341 * (old - new) - 256 * encode)
    print('gross stream ms at eight cores and 3.2 GHz', diff / 25.6e6)
    return diff / 25.6e6


if __name__ == '__main__':
    compare(sys.argv[1], sys.argv[2])
