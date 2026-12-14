"""Check all seven emitted dense bodies in the v4 tier, including the
loop step, folded loads, broadcasts, reduction destinations and stores.
No simulator or native AVX-512 is needed for this structural check.
"""
from pathlib import Path
import re
import sys

default = Path(__file__).resolve().parents[1]/'prover/prover-v4.s'
s = Path(sys.argv[1] if len(sys.argv) > 1 else default).read_text()
panels = []
for match in re.finditer(r'#APP\n(.*?)#NO_APP', s, re.S):
    b = match.group(1)
    if b.count('vgf2p8affineqb') != 32 or b.count('vpternlogq') != 16:
        continue
    lines = iter(' '.join(x.split()) for x in b.strip().splitlines())
    for i in range(16):
        assert next(lines) == f'vpxord %xmm{i}, %xmm{i}, %xmm{i}'
    assert next(lines) == '.p2align 4'
    label = next(lines).removesuffix(':')
    p = []
    for j in range(2):
        r = re.fullmatch(r'vmovdqu64 \((%\w+)\), %zmm'+str(16+2*j), next(lines))[1]
        assert next(lines) == f'vmovdqu64 64({r}), %zmm{17+2*j}'
        p.append(r)
    mixed = b.count('vpxorq') > 0
    panels.append(mixed)
    if mixed:
        delta = re.search(r'vpxorq\s+\(%\w+,(%\w+)\),', b)[1]
        for j in range(4):
            v = f'%zmm{16+j}'
            disp = '64' if j%2 else ''
            assert next(lines) == f'vpxorq {disp}({p[j//2]},{delta}), {v}, {v}'
    m = re.search(r'vgf2p8affineqb\s+\$0, \((%\w+)\)', b)[1]
    for k in range(8):
        for j in range(4):
            disp = 8*k+64*(j%2)
            assert next(lines) == f'vgf2p8affineqb $0, {disp or ""}({m}){{1to8}}, %zmm{16+j}, %zmm{20+j}'
        for j in range(2):
            assert next(lines) == f'vpternlogq $150, %zmm{21+2*j}, %zmm{20+2*j}, %zmm{k+8*j}'
    for reg in [*p,m]:
        assert next(lines) == f'addq $128, {reg}'
    count = re.fullmatch(r'decq (%\w+)', next(lines))[1]
    assert next(lines) == f'jne {label}'
    outputs = []
    for j in range(2):
        r = re.fullmatch(f'vmovdqu64 %zmm{8*j}, '+r'\((%\w+)\)', next(lines))[1]
        outputs.append(r)
        for k in range(1,8):
            assert next(lines) == f'vmovdqu64 %zmm{8*j+k}, {64*k}({r})'
    regs = [*p, m, count, *outputs] + ([delta] if mixed else [])
    assert len(set(regs)) == len(regs) and not list(lines)
    header = s[:match.start()].splitlines()[-16:]
    assert re.search(r'movl\s+\$50,', '\n'.join(header))
assert panels == [False,True,True,False,True,True,True], panels
print('Seven dense v4 panels verified, two direct and five mixed')
print('Per 512-instance block, 67200 zero-bias GFNI, 33600 XOR3, 8400 staged loads, 6000 load-XOR')
