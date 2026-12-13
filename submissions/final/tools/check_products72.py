"""Interpret the emitted rf-l72 dense v4 staging arithmetic for one full row.
Compare all output bits to direct chi and normalized polynomial evaluations.
The compiler labels, registers and loop bounds are specific to this emission.
"""
import random
import re
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
file = Path(sys.argv[1]) if len(sys.argv) > 1 else root/'prover/prover-v4.s'
code = file.read_text()
start = re.search(r'^_R.*drain_into_slots.*18pack_products_gfni.*:$', code, re.M).start()
worker = code[start:code.index('.Lfunc_end', start)].splitlines()
ordinal = re.search(r'^\.LBB(\d+)_', '\n'.join(worker), re.M)[1]
constants = {}
for key, n in enumerate([16,16,16,16,8],1):
    values = code.split(f'.LCPI{ordinal}_{key}:\n')[1].splitlines()[:n]
    assert all('.byte' in v for v in values)
    constants[f'.LCPI{ordinal}_{key}(%rip)'] = bytes(int(v.split()[1]) for v in values)*(64//n)
del code

def mul(a,b):
    p = 0
    for _ in range(8):
        if b&1:
            p ^= a
        b >>= 1
        a = (a<<1) ^ (283 if a&128 else 0)
    return p


def affine(data,mat):
    out = bytearray()
    for i,v in enumerate(data):
        r = 0
        for m in mat[i&~7:(i&~7)+8]:
            r = r*2 + ((m&v).bit_count()&1)
        out.append(r)
    return bytes(out)


def run(lines):
    for line in lines:
        if not line.strip().startswith('v'):
            continue
        op, args = line.split(None,1)
        args = args.split(', ')
        dst = args.pop()
        if op.startswith('vmov'):
            v = reg[args[0]]
        elif op in ('vpbroadcastq','vbroadcasti32x4'):
            v = constants[args[0]]
        elif op.startswith('vpunpck'):
            w = {'bw':1,'wd':2,'dq':4}[op[-2:]]
            h = int(op[7]=='h')*8
            v = b''.join(reg[u][i+h+j:i+h+j+w] for i in range(0,64,16)
                         for j in range(0,8,w) for u in reversed(args))
        elif op=='vpshufd':
            assert args[0]=='$78'
            v = bytes(reg[args[1]][i^8] for i in range(64))
        elif op=='vgf2p8affineqb':
            assert args[0]=='$0'
            v = affine(reg[args[2]],reg[args[1]])
        elif op=='vgf2p8mulb':
            v = bytes(mul(a,b) for a,b in zip(reg[args[0]],reg[args[1]]))
        elif op=='vpxorq':
            v = bytes(a^b for a,b in zip(reg[args[0]],reg[args[1]]))
        elif op=='vpternlogq':
            assert args[0] in ('$150','$210')
            v = bytes(a^(b^c if args[0]=='$150' else (~b&c))
                      for a,b,c in zip(reg[dst],reg[args[2]],reg[args[1]]))
        else:
            raise ValueError(line)
        assert len(v)==64
        reg[dst]=v


ver = (root/'prover/crates/verifier/src/keccak.rs').read_text()
emb = [int(t,16) for t in re.findall('0x[0-9a-f]+',ver.split('const RMFE_EMBED:')[1].split('];')[0])]
assert len(emb)==16
def eval_basis(x):
    vals=[]
    for a in emb:
        y=0
        for i in reversed(range(24)):
            y=mul(y,x)^(a>>i&1)
        vals.append(y)
    o=0
    for y in vals:
        o^=y
    inv=next(i for i in range(256) if mul(i,o)==1)
    return [mul(i,inv) for i in vals]

basis=list(map(eval_basis,[2,3,6,7]))
def evaluate(a,pt):
    y=0
    for i in range(16):
        if a>>i&1:
            y^=basis[pt][i]
    return y

rng=random.Random(472)
row=[[rng.randbytes(64) for k in range(8)] for x in range(5)]
reg={f'{4096*x+64*k or ""}(%rax,%rdi,8)':row[x][k] for x in range(5) for k in range(8)}
run(worker[310:535])
assert worker[532].strip()=='movq\t$-512, %rcx'
assert worker[637].strip()=='addq\t%r9, %rbx'
assert worker[638].strip()=='addq\t$64, %rcx'
assert worker[639].strip()==f'jne\t.LBB{ordinal}_49'
for j in range(8):
    for x in range(5):
        off=5120+x*512+j*64-192
        reg[f'{off+512-j*64}(%rsp,%rcx)']=reg[f'{off}(%rsp)']
    run(worker[536:637])
    for x in range(5):
        for h, suffix in enumerate(['',',%r8',',%r13']):
            buf = reg[f'{64*x-256 or ""}(%rbx{suffix})']
            for q in range(j,32,8):
                for k in range(8):
                    a,b,c = [int.from_bytes(row[(x+d)%5][k][q*2:q*2+2],'little') for d in range(3)]
                    if h==2:
                        want=a^(~b&c)
                    else:
                        want=0
                        for t in range(2):
                            u,v,w=[evaluate(n,h*2+t) for n in (a,b,c)]
                            want |= (u^w^mul(v,w))<<(8*t)
                    actual=sum(((buf[16*(q//8)+i]>>(7-k))&1)<<i for i in range(16))
                    assert want==actual,(x,h,q,k,want,actual)
print('Dense v4 row passed all 61,440 observation bits, including all 120 vector stores')
