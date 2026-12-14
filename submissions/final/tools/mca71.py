"""Compare emitted group loops and tile transpose with LLVM MCA.
Pass the rf-l70 prover-v4.s, llvm-mca executable and optionally the new .s.
These labels are specific to the two emitted Linux files.
"""
from pathlib import Path
import re
import runpy
import sys

parent = runpy.run_path(str(Path(__file__).with_name("mca70.py")))


def regions(file):
    text = Path(file).read_text()
    start = re.search(r"^_R.*drain_into_slots.*10SkipBlock4.*:$", text, re.M).start()
    worker = text[start:text.index(".Lfunc_end", start)]
    labels = re.split(r"^\.LBB604_(\d+):", worker, flags=re.M)
    parts = dict(zip(map(int,labels[1::2]),labels[2::2]))

    def repeat(a,n):
        t = parts[a]
        k = t.index("\n", t.index(f"jne\t.LBB604_{a}"))+1
        return t[:k]*n+t[k:]

    for i, (h, ext) in enumerate([(75,81),(89,95)]):
        for pivot in (False, True):
            head = parts[h]
            if pivot:
                path = head[:head.index(f"jne\t.LBB604_{h+3}")]+f"jne\t.LBB604_{h+3}\n"
                path += parts[h+3] + repeat(h+5,16)
            else:
                path = head + repeat(h+2,4)
            path += parts[ext].split('#NO_APP')[0]
            op = ['vpbroadcastq','vbroadcasti64x4'][i]
            assert path.count('vgf2p8affineqb') == path.count(op) == 160
            assert path.count('vgf2p8mulb') == (162 if pivot else 130)
            assert not re.search(r'vgf2p8affineqb.*\(',path)
            yield ('tail' if i else 'full')+(' pivot' if pivot else ' scaled'), path
    yield 'transpose per tile', repeat(87,5)


if __name__ == '__main__':
    new = Path(sys.argv[3]) if len(sys.argv)>3 else Path(__file__).resolve().parents[1]/'prover/prover-v4.s'
    for p in (False, True):
        print('rf-l70', 'pivot' if p else 'scaled', end='  ')
        parent['measure'](parent['region'](sys.argv[1],pivot=p),sys.argv[2])
    for name,path in regions(new):
        print('rf-l71',name,end='  ')
        parent['measure'](path,sys.argv[2])
