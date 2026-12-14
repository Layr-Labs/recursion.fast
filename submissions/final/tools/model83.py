"""Price the paired full and tail loops, as emitted. Run from the entry with
python3 -B tools/model83.py /path/to/rf-l82/submissions/final/prover LLVM-MCA.
Uses only straight-line path scheduling. The result is not a hardware timing.
"""
from pathlib import Path
import re
import subprocess
import sys

import check83
import occupancy


def loops(s):
    paths = {}
    for m in re.finditer(r'^(\.LBB\d+_\d+):\n([^:]{5000,15000}?)^\s*jne\s+\1\n', s, re.M | re.S):
        if m[2].count('vgf2p8affineqb') != 80:
            continue
        pre = s[:m.start()]
        top = pre.rindex('#APP', 0, pre.rindex('#APP'))
        end = s.index('#NO_APP', s.index('#NO_APP', m.end()) + 7)
        body = pre[top:] + (m[2] + 'jne ' + m[1] + '\n') * 4 + s[m.end():end+7]
        if body.count('vgf2p8mulb') != 260:
            continue
        assert body.count('vgf2p8affineqb') == 320
        kind = 'full' if body.count('vpbroadcastq') == 160 else 'tail'
        assert kind == 'full' or body.count('vbroadcasti64x4') == 160
        assert kind not in paths and len(list(check83.bodies(body))) == 2
        paths[kind] = body
    assert set(paths) == {'full', 'tail'}
    return paths


def cycles(body, tool, rounds=50):
    assert 'callq' not in body
    result = subprocess.check_output([tool, '-mtriple=x86_64-linux', '-mcpu=znver4',
                                      f'-iterations={rounds}', '-instruction-info=false',
                                      '-resource-pressure=false'], text=True, input=body)
    return int(re.search(r'Total Cycles:\s+(\d+)', result)[1]) / rounds


def cost(root, reads, tool):
    check83.audit(root, reads)
    asm = (root / 'prover-v4.s').read_text()
    ext = next(check83.bodies(asm))
    paths = loops(asm)
    result = [cycles(paths[k], tool) for k in ('full', 'tail')] + [cycles(ext, tool)]
    print(root, 'full pair, tail pair, extension alone', *result)
    return result


def main(base, tool):
    old = cost(Path(base), 160, tool)
    new = cost(check83.ROOT, 124, tool)
    full, tail, single = [a-b for a, b in zip(old, new)]
    tiles = 16 * 24 * 128 * 80
    p = (255 / 256) ** 40
    # Four possible pairs at the head, one at the tail and one spare.
    # A failed pair still gets the four-factor update on each scaled
    # half. Ignore the gain for all other singles, including pivots.
    count = (4*full + tail) * p**2 + (11*p - 10*p**2)*single
    gross = count * tiles / (8 * 3.2e6)
    print('scaled probability', p, 'cycles per tile saved', count, 'gross ms', gross)
    final = check83.ROOT.parent
    size, work, var, cov = occupancy.evaluate('H19', occupancy.policy(final))
    def score(t):
        return size*t + cov/196.7
    # Use the shared 405.1k forecast, retaining the size/work covariance.
    parent = (405100 - cov/196.7) / size
    print('rf-l82', parent, size, score(parent))
    for scale in (0, .25, .5, .75, 1):
        delta = scale * gross / 1000
        print('rf-l85', scale, 'gain ms %.3f E[P] %.6f E[score] %.1f gain %.1f' %
              (delta*1000, parent-delta, score(parent-delta), size*delta))
        if scale == .5:
            print('central claim', round(score(parent-delta)))
    print('gain required in ms', 2e6 / size)


if __name__ == '__main__':
    main(*sys.argv[1:])
