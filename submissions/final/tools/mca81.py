"""Inspect emitted v4 staging for bd934d43 and rf-l81 with LLVM MCA 21."""
from pathlib import Path
import re
import subprocess
import sys


def schedule(label, ops, count=30):
    lines = [l for l in ops.splitlines() if l.startswith('\t') and not l.strip().startswith(('.', '#'))]
    text = '\n'.join(lines) + '\n'
    assert 'callq' not in text
    report = subprocess.check_output([sys.argv[3], '-mtriple=x86_64-linux', '-mcpu=znver4',
                                      '-iterations='+str(count), '-instruction-info=false',
                                      '-resource-pressure=false'], text=True, input=text)
    cycles = int(re.search(r'Total Cycles:\s+(\d+)', report)[1])/count
    print(label, len(lines), 'instructions', round(cycles, 3), 'cycles',
          text.count('vgf2p8affineqb'), 'affine', text.count('vgf2p8mulb'), 'mul',
          text.count('vpunpck'), 'unpack', text.count('vpermb'), 'permb')
    return cycles


def parent(path):
    s = Path(path).read_text()
    # Price only the payload loops, omitting the two mask walks and
    # position checks. The second loop visits all three point pairs.
    a = s.split('.LBB588_74:\n')[1].split('.LBB588_75:')[0]
    b = s.split('.LBB588_55:\n')[1].split('jne\t.LBB588_55')[0]
    assert a.count('vgf2p8affineqb') == 48 and b.count('vgf2p8mulb') == 8
    return schedule('parent five lanes', a*5 + b*15)


def with_control(path):
    # Sensitivity including the mask walk and bounds checks in the dense
    # traversal of the parent. Follow the taken branch at the final guard.
    s = Path(path).read_text()
    def segment(first, end):
        return s.split(f'.LBB588_{first}:\n')[1].split(f'.LBB588_{end}:')[0]
    check = segment(45, 76).split('jmp\t.LBB588_65')[0]
    inner, tail = segment(55, 79).split('jne\t.LBB588_55')
    tile = (segment(43, 74) + (check + segment(74, 45))*5
            + segment(76, 49) + (segment(49, 55) + (inner+'jne .LBB588_55\n')*3 + tail)*5)
    assert tile.count('vgf2p8mulb') == 120 and tile.count('vgf2p8affineqb') == 360
    return schedule('parent with control', tile)


def candidate(path):
    s = Path(path).read_text()
    loop = s.split('11stage_dense_lvm_v4:\n')[1].split('.Lfunc_end')[0]
    outer, inner = re.findall(r'^\s*jne\s+(\.LBB\d+_\d+)', loop, re.M)[::-1]
    body = loop.split(outer+':\n')[1].split('jne\t'+outer)[0]
    before, rest = body.split(inner+':\n')
    middle, after = rest.split('jne\t'+inner)
    assert '$-51200' in before and '$12800' in middle
    tile = before + (middle+'jne '+inner+'\n')*4 + after
    assert tile.count('vgf2p8mulb') == 120 and tile.count('vgf2p8affineqb') == 360
    return schedule('candidate five lanes', tile)


if __name__ == '__main__':
    old = parent(sys.argv[1])
    new = candidate(sys.argv[2])
    tiles = 16 * 24 * 512 * 40
    print('gross ms', (old-new)*tiles/(8*3.2e6), 'for', tiles, 'tiles')
    full = with_control(sys.argv[1])
    print('including parent control ms', (full-new)*tiles/(8*3.2e6))
