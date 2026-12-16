"""Build the v4 variant from dadon's public Wave 1F. Python 3, no dependencies."""
from pathlib import Path
from hashlib import sha256
import re, sys

PARENT = "6e44d84712434648d87a9cb7955a8ddc382710af529490a378af42b3f6d94228"
def lines(s):
    return [t if t.endswith(':') else '\t'+t.replace(' ', '\t',1) for t in s.splitlines()]

def direct(src, n, low, high, split=96):
    """Select the output once before the table write. Use the same pointer for all four reads."""
    s=src[low:high]
    fast=n==619
    assert s[1]==f'.Lfunc_begin{n}:'
    # Unused low eight bytes in both frames. Calls on these paths are register-only.
    assert not any(re.search(r'(?<![\d-])\(%rsp[,)]',t) for t in s)
    original='80(%rbx)' if fast else '80(%r13)'
    final='%rbx' if fast else '%rdx'
    task='%r13' if fast else '%r15'
    first=s.index('\tmovq\t'+original+', '+final)
    assert sum(original in t for t in s)==6
    stop=s.index('\ttestb\t$56, %dil')
    assert s[stop-1].startswith('\timulq\t$25600,')
    out=[]
    for i,t in enumerate(s):
        if i==first:
            # q,r from the parent divmod. 'group * r' is already available.
            # All temporary registers are dead here. Keep argument registers and all slices intact.
            q,live,off,dst=('%rbp','104(%rsp)','%r15','72(%rsp)') if fast else ('%r12','32(%rsp)','%r9','40(%rsp)')
            alt='%rdx' if fast else '%rax'
            body=f"""cmpq ${split}, {task}
jb .Lscratch{n}
movq {live}, {alt}
movq ({alt}), {final}
imulq {q}, {final}
addq {off}, {final}
imulq $25600, {final}, {final}
movq {dst}, {alt}
addq ({alt}), {final}
jmp .Lselected{n}
.Lscratch{n}:
movq {original}, {final}
.Lselected{n}:
movq {final}, (%rsp)"""
            out+=lines(body)
        elif i==stop:
            # The parent has computed its destination independently. The direct case is done.
            out+=lines(f"""cmpq %rsi, %rdi
je .LBB{n}_{56 if fast else 53}""")
            out.append(t)
        elif i>first:
            out.append(t.replace(original,'(%rsp)'))
        else:
            out.append(t)
    # Remaining streaming cases use entire 25,600-byte rows, a multiple of 512 bytes.
    # Aligned case already masks to a multiple of 1024. Keep the unaligned path.
    j=out.index('\tvmovntdq\t%zmm0, (%rcx)')
    assert out[j-4].startswith('\tleaq') and out[j+3]=='\taddq\t$64, %rax'
    assert out[j+4]=='\tcmpq\t%rdx, %rax'
    assert out[j-5]==f'.LBB{n}_{55 if fast else 52}:'
    out[j-4:j+4]=lines('\n'.join(
        [f'vmovups {64*k}(%rsi,%rax), %zmm{k}' for k in range(8)]+
        [f'vmovntdq %zmm{k}, {64*k}(%rdi,%rax)' for k in range(8)]+['addq $512, %rax']))
    src[low:high]=out

def build(data):
    assert sha256(data).hexdigest()==PARENT
    src=['']+data.decode().splitlines()
    # Both DIV paths converge with RCX=tasks, RDX=task mod tasks. Preserve the segment.
    pos=src.index('.LBB683_4:')
    assert src[pos+1]=='\tmovq\t8(%r14), %rax'
    src[pos+1:pos+1]=lines('notq %rdx\naddq %rcx, %rdx')
    for n,a,b in [(623,258338,258674),(619,257330,257732),(612,254980,255316)]:
        direct(src,n,a,b)
    return ('\n'.join(src[1:])+'\n').encode()

if __name__=='__main__':
    data=build(Path(sys.argv[1]).read_bytes())
    Path(sys.argv[2]).write_bytes(data)
    print(sha256(data).hexdigest(),len(data))
