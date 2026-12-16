"""Recursion.fast v4 row maps. Rebuild from the PR 516 entry, without compiler-specific dependencies."""
from pathlib import Path
from hashlib import sha256
import sys
PARENT='6858c9bf4527a942e765c033eb5b30e0a4157217b000989587a8dfbb1a978ec2'
def kernel(n,rows):
    # rows gives each packed input offset and the two output registers consumed by VPERMB.
    a=[]
    def op(x,y):a.append('\t'+x+'\t'+y)
    op('leaq','960(%rdi), %r11')
    op('movl','$4, %ebx')
    for _,lo,hi in rows:
        for d in (lo,hi):
            op('vpxord',f'%xmm{d}, %xmm{d}, %xmm{d}')
    op('.p2align','6')
    a.append(f'.LBB{n}_4:')
    def load(k):
        reg=11+4*(k%2)
        for j in range(4):
            op('vmovdqa64',f'{256*k+64*j-960}(%r11), %zmm{reg+j}')
    load(0)
    for k in range(4):
        base=11+4*(k%2)
        if k<3:load(k+1)
        for off,lo,hi in rows:
            # Multiply the same two maps with the two data qwords, in swapped order.
            # Offsets inside each 64-bit pair correspond to even/odd maps.
            for j in range(4):
                t=19+4*((off//256+int(n==609 and off!=0))%2)+j
                op('vgf2p8affineqb',f'$0, {off+16*k+8*(j//2)}(%r10){{1to8}}, %zmm{base+j}, %zmm{t}')
            op('vpternlogq',f'$150, %zmm{t-1}, %zmm{t-3}, %zmm{lo}')
            op('vpternlogq',f'$150, %zmm{t}, %zmm{t-2}, %zmm{hi}')
    op('addq','$64, %r10')
    op('addq','$1024, %r11')
    a.append('\tdecl\t%ebx')
    op('jne',f'.LBB{n}_4')
    for _,lo,hi in rows:
        for d in (lo,hi):
            op('vgf2p8affineqb',f'$0, %zmm{d}, %zmm31, %zmm{d}')
    return a

def build(data):
    assert sha256(data).hexdigest()==PARENT
    src=data.decode().splitlines()
    # Remove the default synchronous prefill. Explicit user overrides still use the parent's parser.
    i=src.index('.LBB535_71:')
    assert src[i+1:i+4]==['\tmovq\t136(%rsp), %r15','\tshrq\t$11, %r15','.LBB535_72:']
    src[i+1:i+3]=['\txorl\t%r15d, %r15d']
    for n,rows in [(609,[(0,5,3),(512,4,2)]),(615,[(0,10,8),(256,7,3),(512,9,6),(768,5,4)])]:
        first=src.index(f'.Lfunc_begin{n}:')
        last=src.index(f'.Lfunc_end{n}:')
        assert '%zmm31' not in ''.join(src[first:last])
        i=src.index('\tmovl\t$960, %r8d',first,last)
        src[i:i+1]=['\tmovabsq\t$0x0102040810204080, %r8','\tvpbroadcastq\t%r8, %zmm31']
        i=src.index('\tmovq\t%r10, 56(%rsp)',first,last)
        j=src.index(f'\tjne\t.LBB{n}_4',i,last)+1
        assert src[j].startswith('\tvpermb')
        assert not any('%r8' in t for t in src[first+1:i] if 'zmm31' not in t and 'movabsq' not in t)
        src[i:j]=kernel(n,rows)
        # Reuse the lookahead guard (iteration < 96) for the destination as well.
        if n==615:
            i=src.index('\tprefetcht0\t5056(%rsi,%r10)',first)+1
            src[i:i]=['\tmovq\t%rax, %r11','\tshlq\t$7, %r11']+[
                f'\tprefetchw\t{512+12800*r+64*h}(%rdx,%r11)' for r in range(4) for h in range(2)]
    return ('\n'.join(src)+'\n').encode()

if __name__=='__main__':
    result=build(Path(sys.argv[1]).read_bytes())
    Path(sys.argv[2]).write_bytes(result)
    print(sha256(result).hexdigest(),len(result))
