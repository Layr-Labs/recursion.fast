"""Measure the emitted GFNI product worker with llvm-mca, znver4.
Use the rf-l71 assembly as the first argument and llvm-mca as the second.
Optionally supply the candidate assembly as a third argument.
The slices are specific to these emissions. Use assertions to reject drift.
"""
from pathlib import Path
import re
import subprocess
import sys


def worker(filename):
    code = Path(filename).read_text()
    pos = re.search(r'^_R.*drain_into_slots.*18pack_products_gfni.*:$', code, re.M).start()
    return code[pos:code.index('.Lfunc_end',pos)].splitlines()


def cut(lines):
    def span(a,b):
        return lines[a-1:b]
    return span


def parent(lines):
    s = cut(lines)
    # Dense row. Five live lanes, three point pairs per lane.
    setup = s(278,315)
    evaluate = (s(323,492)+s(316,322))*5
    products = s(493,501)+(s(502,538)+s(539,614)*3+s(615,620))*5+s(502,510)
    path = setup+evaluate+products
    assert count(path,'vgf2p8mulb') == 120
    assert count(path,'vgf2p8affineqb') == 360
    assert count(path,'vpermb') == 80
    assert count(path,'vpunpck') == 360
    return path


def count(lines, op):
    return sum(l.strip().startswith(op) for l in lines)


def body(lines):
    return '\n'.join(l for l in lines if l.startswith('\t') and not l.strip().startswith(('.','#'))) + '\n'


def mca(lines, name, iterations=50):
    asm = body(lines)
    cmd = [sys.argv[2],'-mtriple=x86_64-linux','-mcpu=znver4','-iterations='+str(iterations),
           '-instruction-info=false','-resource-pressure=false']
    result = subprocess.run(cmd,input=asm,capture_output=True,text=True)
    if result.returncode or result.stderr:
        raise ValueError(result.stderr[:1000])
    vals = [int(re.search(f+r':\s+(\d+)',result.stdout)[1])/iterations
            for f in ('Instructions','Total Cycles','Total uOps')]
    print(name,'instructions, cycles, uops', *vals)
    return vals[1]


def panels(lines):
    # One group of four planes, seven reductions of 100 columns,
    # followed by recombination and four transposes with block weighting.
    s = cut(lines)
    p = s(661,1634)
    expanded=[]
    current=None
    for line in p:
        if line.startswith('.Ltmp'):
            current=[]
        if current is not None:
            current.append(line)
            if line.strip().startswith('jne'):
                expanded.extend(current*50)
                current=None
        else:
            expanded.append(line)
    assert count(expanded,'vgf2p8affineqb')==11200
    finish=(s(1635,1743)+s(1744,1772)*8+s(1773,1776))*4+s(1777,1781)
    assert count(finish,'vpclmulqdq') == 192
    return expanded+finish


if __name__=='__main__':
    a=worker(sys.argv[1])
    old=mca(parent(a),'l71 staging per row')
    dense=mca(panels(a),'l71 reduction per four planes',5)
    print('modeled cycles per dense block',old*40+dense*6)


def candidate(lines):
    s = cut(lines)
    path = s(292,535)+s(536,640)*8+s(641,641)+s(285,291)
    assert count(path,'vgf2p8mulb') == 80
    assert count(path,'vgf2p8affineqb') == 280
    assert count(path,'vpunpck') == 120
    assert body(path).count('vpternlogq\t$210,') == 40
    return path


if __name__=='__main__':
    b=worker(sys.argv[3] if len(sys.argv)>3 else Path(__file__).resolve().parents[1]/'prover/prover-v4.s')
    new=mca(candidate(b),'l72 staging per row')
    print('modeled cycles with unchanged reduction',new*40+dense*6)
    print('saving per block',40*(old-new),'stream ms at 3.2GHz x8',40*(old-new)*196608/25.6e6)
