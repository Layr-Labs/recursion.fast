"""Check the emitted four-block worker, including full and four-slice inputs.
Use python3 -I tools/check_skip71.py. Reuse rf-l70's independent extension
interpreter and cycle tests, bypassing the old file-specific loop selector.
"""
from collections import Counter
from pathlib import Path
import re
import runpy
import sys

tools = Path(__file__).resolve().parent
base = runpy.run_path(str(tools/'check_skip70.py'))


def skip_assembly(path):
    text = path.read_text()
    start = re.search(r"^_R.*drain_into_slots.*10SkipBlock4.*:$", text, re.M).start()
    worker = text[start:text.index(".Lfunc_end", start)]
    ordinal = re.search(r'^\.LBB(\d+)_', worker, re.M)[1]
    return re.sub(r'(\.L(?:BB|CPI))' + ordinal + '_', r'\g<1>604_', text)


def regions(text):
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


def preparation(path,tail):
    header, load, loop, _ = re.split(r'#(?:NO_)?APP',path)[:4]
    maps = {}
    for off,src,dst in re.findall(r'vmovdqa64\s+(\d*)\((%\w+)\), (%zmm\d+)',load):
        maps[dst] = int(off or 0)
    assert sorted(maps.values()) == list(range(0,640,64))
    broadcast = 'vbroadcasti64x4' if tail else 'vpbroadcastq'
    insns = loop.splitlines()
    start = next(i for i,t in enumerate(insns) if broadcast in t)
    end = next(i for i,t in enumerate(insns) if i > start and 'jne' in t)
    body = insns[start:end]
    assert any('addq\t$256,' in t for t in body)
    assert tail or any('addq\t$16,' in t for t in body)

    def addr(s):
        off, reg = s.split('(')
        return int(off or 0), reg

    words, dest, squares = {}, {}, {}
    for k in range(4):
        regs = {}
        for line in body:
            op, operands = line.split(None,1)
            args = operands.split(', ')
            dst = args.pop()
            assert dst not in maps
            if op == broadcast:
                off,reg = addr(args[0])
                words[off] = reg
                regs[dst] = off + (256 if tail else 16)*k
            elif op == 'vgf2p8affineqb':
                assert args[0] == '$0'
                regs[dst] = {(maps[args[1]],regs[args[2]])}
            elif op == 'vpternlogq':
                assert args[0] == '$150'
                regs[dst] ^= regs[args[1]] ^ regs[args[2]]
            elif op == 'vpxorq':
                v = regs[args[0]] if args[0].startswith('%') else {('square',args[0])}
                regs[dst] = v ^ regs[args[1]]
            elif op == 'vmovdqa64':
                off,reg = addr(dst)
                data = regs[args[0]]
                m = squares if ('square',dst) in data else dest
                m[off+256*k] = (reg,data,dst)
            else:
                assert op in ('addq','cmpq')
    assert len(dest)==64 and len(squares)==16
    assert len(set(words.values()))==1
    for table in (dest,squares):
        assert len({reg for reg,_,_ in table.values()})==1
        assert sorted(table)==[min(table)+64*i for i in range(len(table))]
    for q in range(16):
        def y(i):
            d = 1024*i+64*q if tail else 256*i+64*(q%4)+16*(q//4)
            return {(128*i+64*h,min(words)+d+(32 if tail else 8)*h) for h in (0,1)}
        for f,(a,b) in enumerate([(1,3),(0,2),(3,0),(0,4)]):
            assert dest[min(dest)+1024*f+64*q][1] == y(a)^y(b)
        _,s,location = squares[min(squares)+64*q]
        assert s == y(0) ^ {('square',location)}
    print('Four-slice' if tail else 'Single-slice','scaled factors and square passed for 16 packs')


def transpose(text):
    """Trace source quadwords through LLVM's folded permutes."""
    header = text.split('.LBB604_84:\n')[1].split('.LBB604_87:')[0]
    body = text.split('.LBB604_87:\n')[1].split('jne\t.LBB604_87')[0]
    regs,out = {},{}
    for name,r in re.findall(r'vmovdqa64\s+(\.LCPI604_\d+)\(%rip\), (%zmm\d+)',header):
        regs[r] = list(map(int,re.findall(r'\.quad\s+(\d+)',text.split(name+':\n')[1])[:8]))

    def read(a):
        if a in regs:
            return regs[a]
        off = int(a.split('(')[0] or 0)
        return list(range(off//8,off//8+8))

    for line in body.strip().splitlines():
        op, operands = line.split(None,1)
        args = operands.split(', ')
        dst = args.pop()
        if op=='vmovdqa64':
            if dst.startswith('%'):
                regs[dst] = read(args[0])
            else:
                out[int(dst.split('(')[0] or 0)] = read(args[0])
        elif op=='vinserti64x4':
            assert args[0]=='$1'
            regs[dst] = read(args[2])[:4]+read(args[1])[:4]
        elif op=='vshufi64x2':
            assert args[0]=='$238'
            regs[dst] = read(args[2])[4:]+read(args[1])[4:]
        elif op=='vpermt2q':
            src = read(dst)+read(args[0])
            regs[dst] = [src[i] for i in read(args[1])]
        else:
            assert op in ('addq','cmpq')
    assert len(out)==16
    first = min(min(v) for v in out.values())
    for q in range(16):
        assert out[min(out)+64*q] == [first+160*z+8*(q%4)+2*(q//4)+h for h in (0,1) for z in range(4)]
    print('All 128 source quadwords in the slice transpose reached the expected packs')


if __name__ == '__main__':
    file = Path(sys.argv[1]) if len(sys.argv)>1 else base['root']/'prover-v4.s'
    base['cycles']()
    code = skip_assembly(file)
    transpose(code)
    for name,path in regions(code):
        if 'scaled' in name:
            preparation(path,name.startswith('tail'))
        if 'transpose' in name:
            assert 'memcpy' not in path
    hits = Counter()
    for body in re.findall(r'#APP\n(.*?)#NO_APP',file.read_text(),re.S):
        n = body.count('vgf2p8mulb')
        if n in (130,195) and body.count('vmovdqa64')>=65:
            f = n//65*2
            hits[f,base['check'](body,f)] += 1
    assert {k[0] for k in hits}=={4,6}
    for (f,counts),n in sorted(hits.items()):
        print(n,'emitted bodies with',f,'factors pass all 65 slots',dict(counts))
