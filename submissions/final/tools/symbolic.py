"""Compare GFNI products by address, including the actual register assignment and stores."""
from pathlib import Path
import re,sys
from hashlib import sha256
from rotate import PARENT,build
J=0x0102040810204080
def affine(x,m):
    # Immediate zero, matrix rows in reverse byte order, on each of eight bytes.
    z=0
    for b in range(8):
        y=(x>>(8*b))&255
        for k in range(8):
            z|=(((y&(m>>(56-8*k))).bit_count()&1)<<(8*b+k))
    return z
for i in range(64):
    for j in range(64):
        x,m=1<<i,1<<j
        assert affine(x,m)==affine(J,affine(m,x))
print('4096 basis pairs passed')
p,q=[Path(t).read_bytes() for t in sys.argv[1:3]]
assert sha256(p).hexdigest()==PARENT and build(p)==q
def unpack(data,n):
    a=data.decode().splitlines()
    return a[a.index(f'.Lfunc_begin{n}:'):a.index(f'.Lfunc_end{n}:')]
def loc(s):
    return s.replace('%xmm','%zmm')
def execute(a,n,rot):
    v={};out={}
    dest=0
    start=a.index(f'.LBB{n}_3:')
    loop=a.index(f'.LBB{n}_4:')
    end=a.index(f'\tjne\t.LBB{n}_4')
    pre=a[start:loop]
    if rot:
        assert '\tmovabsq\t$0x0102040810204080, %r8' in a
        assert '\tvpbroadcastq\t%r8, %zmm31' in a
        assert '\tleaq\t960(%rdi), %r11' in pre and '\tmovl\t$4, %ebx' in pre
        assert a[end-3:end]==['\taddq\t$64, %r10','\taddq\t$1024, %r11','\tdecl\t%ebx']
    else:
        assert '\tmovl\t$960, %r8d' in a and '\taddq\t%r8, %r11' in pre
        assert ('\tmovq\t$-256, %rbx' if n==615 else '\txorl\t%ebx, %ebx') in pre
        assert '\taddq\t$1024, %r11' in a[loop:end] and '\taddq\t$64, %rbx' in a[loop:end]
        assert a[end-1]==('\taddq\t$64, %rbx' if n==615 else '\tcmpq\t$256, %rbx')
    for t in pre:
        if t.startswith('\tvpxor'):
            x,y,z=t.split()[1:]
            assert x==y and y==z+','
            v[loc(z)]=frozenset()
    for it in range(4):
        for t in a[loop+1:end]:
            op,args=t.strip().split('\t')
            f=args.split(', ')
            d=f[-1]
            if op=='vmovdqa64':
                assert f[0].endswith('(%r11)')
                addr=int(f[0].split('(')[0] or 0)+960+it*1024
                assert addr%64==0 and 0<=addr<4096
                v[d]=('matrix',addr)
            elif op=='vpbroadcastq':
                assert not rot and f[0].endswith('(%r10,%rbx)')
                v[d]=('input',int(f[0].split('(')[0] or 0)+64*it-(256 if n==615 else 0))
            elif op=='vgf2p8affineqb':
                assert f[0]=='$0'
                if rot:
                    assert f[1].endswith('(%r10){1to8}')
                    val=('input',int(f[1].split('(')[0] or 0)+64*it)
                    mat=v[f[2]]
                else:
                    val=v[f[2]];mat=v[f[1]]
                assert mat[0]=='matrix' and val[0]=='input'
                assert val[1]%8==0 and 0<=val[1]<1024
                v[d]=frozenset([(rot,val[1],mat[1])])
            elif op=='vpternlogq':
                assert f[0]=='$150'
                v[d]=v[d]^v[f[1]]^v[f[2]]
            else:assert op in ('addq','decl','cmpq')
    for t in a[end+1:]:
        if t.startswith('\tmovq\t%r9, %rax'):break
        op,args=t.strip().split('\t')
        f=args.split(', ')
        if op=='vgf2p8affineqb':
            assert rot and f[0]=='$0' and f[2]=='%zmm31' and f[1]==f[3]
            assert all(o for o,_,_ in v[f[1]])
            v[f[3]]=frozenset((False,x,m) for _,x,m in v[f[1]])
        elif op=='vpermb':
            v[f[2]]=(f[1],v[f[0]])
        else:
            assert op=='vmovdqu64' and f[1].endswith('(%rdx,%rax,8)')
            off=int(f[1].split('(')[0] or 0)
            assert off not in out
            out[off]=v[f[0]]
    assert len(out)==(4 if n==609 else 8)
    assert all(len(t[1])==32 and not any(o for o,x,m in t[1]) for t in out.values())
    return out

for n in (609,615):
    a=unpack(p,n);b=unpack(q,n)
    old=execute(a,n,False);new=execute(b,n,True)
    assert old==new,(n,next(off for off in old if old[off]!=new[off]))
    mem={i*128+off for i in range(100) for off in new}
    assert mem==set(range(0,len(new)*6400,64))
    if n==615:
        hints={int(t.split()[1].split('(')[0]) for t in b if t.startswith('\tprefetchw')}
        assert hints=={512+i for i in new} and all(128*g+h in mem for h in hints for g in range(96))
    print('function',n,'outputs',len(old),'matrix/input terms',len(new)*32,'distinct 64-byte store starts',len(mem),'PASS')
