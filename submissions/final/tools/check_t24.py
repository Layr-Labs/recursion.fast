#!/usr/bin/env python3
"""Check the v4 T24 assembly using a 512-column binary Keccak reference.

Run python3 -IB tools/check_t24.py from submissions/final. Use --source-only
before regeneration. The full run checks the emitted code against the source
as well as replaying the vector instructions on three test patterns.
"""
from collections import Counter
from pathlib import Path
from random import Random
import re

HERE=Path(__file__).resolve().parent
import argparse
import sys
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--root",type=Path,default=HERE.parent,help="submissions/final directory")
parser.add_argument("--source-only",action="store_true",help="test the source before rebuilding the v4 assembly")
opts=parser.parse_args()
assert not sys.flags.optimize
ENTRY=opts.root/"prover/crates"
KERNEL=ENTRY/"keccak_gkr/src"

N=1600
ALL=(1<<512)-1
rc=[int(x.replace("_",""),16) for x in re.findall(r"0x[0-9a-fA-F_]+",
    (ENTRY/"keccak256/src/lib.rs").read_text().split("pub const RC:")[1].split("];")[0])]
assert len(rc)==24

def load(text):
    label={}
    ops=[]
    for line in text.splitlines():
        s=line.split("#")[0].strip()
        if not s:continue
        if s.endswith(":"):
            label[s[:-1]]=len(ops)
        elif not s.startswith("."):
            inst,*args=s.split(None,1)
            if inst=="jae": inst="jnc"
            if inst=="shrq" and args==["%rcx"]: args=["$1, %rcx"]
            if args: args=[re.sub(r"(?<![0-9-])0\(", "(",args[0])]
            s=inst+" "+" ".join(args)
            ops.append((inst,args[0].split(", ") if args else [],s))
    return label,ops

def expand(program,mask):
    labels,ops=program
    pc=0
    calls=[]
    a=t=carry=count=0
    while True:
        inst,args,s=ops[pc]
        pc+=1
        count+=1
        assert count<20000
        yield inst,args,s,a,t
        if inst=="xorl":
            if args[0]=="%eax":a=0
            else: assert args[0]=="%r8d"; t=0
        elif inst=="addl":
            if args[1]=="%eax":a+=int(args[0][1:])
            else:assert args[1]=="%r8d"; t+=int(args[0][1:])
        elif inst=="cmpl":
            assert args[1]=="%eax"
            carry=a<int(args[0][1:])
        elif inst=="shrq":
            assert args==["$1","%rcx"]
            carry=mask&1
            mask>>=1
        elif inst=="jb":
            if carry:pc=labels[args[0]]
        elif inst=="jnc":
            if not carry:pc=labels[args[0]]
        elif inst=="callq":
            calls.append(pc)
            pc=labels[args[0]]
        elif inst=="retq":
            if not calls:
                break
            pc=calls.pop()
        elif not inst.startswith("v"):
            raise AssertionError(s)

def address(operand,a,t):
    m=re.fullmatch(r"(-?\d*)\(%(rdi|rsi|rdx)(?:,%(rax|r8))?\)",operand)
    assert m,operand
    at=int(m[1] or 0)+{None:0,"rax":a,"r8":t}[m[3]]
    assert at%64==0 and 0<=at<102400
    return m[2],at//64

def run(prog,data,mask,stored=True):
    regs={}
    trace=[None]*N
    nxt=[None]*N
    ru=Counter()
    wu=Counter()
    for inst,args,s,a,t in expand(prog,mask):
        if not inst.startswith("v") or inst=="vzeroupper":continue
        dest=args[-1]
        if inst=="vpxord":
            assert len(set(args))==1
            regs[dest]=0
        elif inst=="vmovdqa64" or inst=="vmovntdq":
            src=args[0]
            if "(" in dest:
                role,i=address(dest,a,t)
                if inst=="vmovntdq":
                    assert stored and role=="rdx" and trace[i] is None
                    trace[i]=regs[src]
                else:
                    assert role=="rsi"
                    nxt[i]=regs[src]
                    wu[i]+=1
            elif "(" in src:
                role,i=address(src,a,t)
                assert role=="rdi"
                regs[dest]=data[i]
                ru[i]+=1
            else:
                regs[dest]=regs[src]
        elif inst=="vpxorq":
            role,i=address(args[0],a,t)
            assert role=="rsi" and i<25 and wu[i]==1
            regs[dest]=nxt[i]^regs[args[1]]
        elif inst=="vpternlogq":
            imm=int(args[0][1:])
            x,y,z=regs[dest],regs[args[2]],regs[args[1]]
            if imm==210:regs[dest]=x^((~y)&z)
            elif imm==150:regs[dest]=x^y^z
            elif imm==85:regs[dest]=x^ALL
            else:raise AssertionError(imm)
        else:raise AssertionError(s)
    assert ru==Counter(range(N)) and wu==Counter(range(N))+Counter(range(25))
    assert None not in nxt
    assert (None not in trace) if stored else all(t is None for t in trace)
    return trace,nxt

def theta(a):
    # Lane-major scalar reference. A single Python integer holds 512 columns.
    p=[a[i]^a[i+320]^a[i+640]^a[i+960]^a[i+1280] for i in range(320)]
    return [a[i]^p[64*((i//64-1)%5)+i%64]^p[64*((i//64+1)%5)+(i-1)%64]
            for i in range(N)]

def rho_pi(a):
    # Generate rotation amounts by walking the Keccak lane cycle.
    b=a[:64]+[None]*(N-64)
    x,y=1,0
    for t in range(24):
        src=x+5*y
        x,y=y,(2*x+3*y)%5
        dst=x+5*y
        rot=(t+1)*(t+2)//2
        for z in range(64):
            b[64*dst+(z+rot)%64]=a[64*src+z]
    assert None not in b
    return b

def chi_iota(b,r):
    c=b.copy()
    for lane in range(25):
        k=5*(lane//5)
        for z in range(64):
            c[lane*64+z]^=(~b[(k+(lane+1)%5)*64+z])&b[(k+(lane+2)%5)*64+z]
    for z in range(64):
        if r>>z&1:c[z]^=ALL
    return c

def transpose(a):
    return [a[l*64+z] for z in range(64) for l in range(25)]

def init(a):
    s=transpose(a)
    def parity(z):
        return [s[25*z+x]^s[25*z+5+x]^s[25*z+15+x] for x in range(5)]
    prev=parity(63)
    for z in range(64):
        now=parity(z)
        for x in range(5):
            d=now[(x+4)%5]^prev[(x+1)%5]
            for y in range(5):
                s[25*z+x+5*y]^=d
        prev=now
    return s

def step_identity():
    full=(KERNEL/"t24_theta.s").read_text()
    step=(KERNEL/"t24_theta_step.s").read_text()
    writes=[s for s in full.splitlines() if "rdx" in s and not s.startswith("#")]
    assert writes==[f"\tvmovntdq\t%zmm{i}, {4096*i}(%rdx,%rax)" for i in range(25)]
    assert not re.search(r"%(?:rdx|edx|dx|dh|dl)\b|vmovntdq",step)
    expected=[s for s in full.splitlines() if s not in writes and not s.startswith("#")]
    actual=step.replace("rf_t24_theta_step","rf_t24_theta").replace(".Lt24_step_",".Lt24_")
    assert [s for s in actual.splitlines() if not s.startswith("#")]==expected
    a,b=load(full),load(step)
    assert set(a[0]).isdisjoint(b[0])
    assert len(a[1])==923 and len(b[1])==898
    return a,b

def validate(prog,step):
    rng=Random(0x704523)
    for active in (5,9,25):
        a=[rng.getrandbits(512) if i<64*active else 0 for i in range(N)]
        if active!=25:a[16*64+63]=ALL
        prepared=transpose(theta(a))
        if active!=25:assert prepared==init(a)
        stored={}
        for r,mask in enumerate(rc,1):
            expected=rho_pi(theta(a))
            a=chi_iota(expected,mask)
            nxt=transpose(theta(a))
            trace,out=run(prog,prepared,mask)
            assert trace==expected and out==nxt
            empty,alternate=run(step,prepared,mask,stored=False)
            assert out==alternate and all(v is None for v in empty)
            if r==1 or r%2==0:
                stored[r]=trace
            else:
                # The predecessor trace precedes chi and iota of round r-1.
                prev=chi_iota(stored[r-1],rc[r-2])
                assert rho_pi(theta(prev))==expected
            prepared=alternate if r>1 and r%2 else out
        assert sorted(stored)==[1,*range(2,25,2)]
    print("Both T24 kernels passed 3 x 24 rounds x 1,600 positions x 512 columns, including every omitted trace.")


def raw_layout():
    """Compare the raw P17S stack conversion to 512 distinct scalar messages."""
    tree=(KERNEL/"tree.rs").read_text()
    rng=Random(0x24385)
    state=[None]*N
    for k,tag in ((8,0x44),(4,0x48),(8,0x44)):
        name="TAG_ITEM" if k==4 else "TAG_NODE"
        assert f"pub const {name}: u8 = 0x{tag:02x};" in tree
        raw=[[rng.getrandbits(64) for _ in range(512)] for _ in range(k)]
        # Parent row zero has a zero left digest.
        if k==8:
            for c in range(4):
                raw[c][0]=0
        packed=[]
        for i in range(512):
            message=bytes([tag])+b"".join(col[i].to_bytes(8,"little") for col in raw)
            block=(message+b"\x01").ljust(135,b"\0")+b"\x80"
            packed.append(int.from_bytes(block,"little"))
        for z in range(8):
            state[25*z]=ALL*((tag>>z)&1)
        for c,col in enumerate(raw):
            rows=[sum(((v>>b)&1)<<i for i,v in enumerate(col)) for b in range(64)]
            for z in range(56):
                state[25*(z+8)+c]=rows[z]
            for z in range(8):
                state[25*z+c+1]=rows[z+56]
        for z in range(64):
            active=k+int(z<8)
            for lane in range(active,25):
                state[25*z+lane]=0
        state[25*8+k]=ALL
        state[25*63+16]=ALL
        ref=[sum(((v>>b)&1)<<i for i,v in enumerate(packed)) for b in range(N)]
        assert state==transpose(ref)
        assert init(ref)==transpose(theta(ref))
    print("Checked 1,536 raw tree messages with tag, wrap, both pads, reused storage and theta.")


def verify():
    witness=(KERNEL/"witness.rs").read_text()
    code=witness.split("unsafe fn block_rounds_1_to_24_theta(",1)[1].split("\n}\n",1)[0]
    raw_layout()
    assert "block_rounds_1_to_24_theta(self.mid_stack.0.cast_const(), self.n, g << 9, self.slots[g]);" in witness
    for expected in (
        "let k = if leaf { 4 } else { 8 };",
        "let tag = if leaf { super::tree::TAG_ITEM } else { super::tree::TAG_NODE };",
        "state[25 * z].0 = [0u64.wrapping_sub(u64::from((tag >> z) & 1)); BLOCK_WORDS];",
        "raw_stack.add(c * n + row_base + 64 * w)",
        "state[25 * (z + 8) + c].0[w] = rows[z];",
        "state[25 * z + c + 1].0[w] = rows[z + 56];",
        "let active = k + (z < 8) as usize;",
        "state[25 * z + active..25 * (z + 1)].fill(SliceWord::default());",
        "state[25 * 8 + k].0 = [u64::MAX; BLOCK_WORDS];",
    ):
        assert expected in code,expected
    for fragment in ("with_theta_pair(|state, next|", "state[25*63 + 16].0",
                     "let mut prev = parity(63);","let now = parity(z);",
                     "now[(x+4)%5], prev[(x+1)%5]", "cur.cast(), next.cast(), dst, rc",
                     "std::mem::swap(&mut cur, &mut next);","slot.base.add(idx * slot.stride)",
                     "if let Some(idx) = slot.layout.slot_index(round + 1)",
                     "rf_t24_theta_step(cur.cast(), next.cast(), std::ptr::null_mut(), rc);"):
        assert fragment in code, fragment
    assert "_mm_sfence()" in witness
    assert "self.slots[g].layout == ExtentLayout::Rounds24 && pack20_sparse_r1_enabled()" in witness
    full,step=step_identity()
    if not opts.source_only:
        asm=(opts.root/"prover/prover-v4.s").read_text()
        for name,src in [("rf_t24_theta",full),("rf_t24_theta_step",step)]:
            verify_emitted(asm,name,src)
    validate(full,step)

def verify_emitted(asm,name,src):
    sym=name+"_lvm_v4"
    assert asm.count(sym+":")==1
    # PIC assembly can load the target from the GOT into a register
    # before the loop, or branch through the GOT directly.
    direct = re.search(r"\bcallq\s+\*?"+sym+r"\b",asm)
    loads = re.finditer(r"\bmovq\s+"+sym+r"@GOTPCREL\(%rip\),\s*(%r\w+)",asm)
    assert direct or any(
        re.search(r"\bcallq\s+\*"+m[1]+r"\b",asm[m.end():].split(".cfi_endproc",1)[0])
        for m in loads
    ), "no v4 call site"
    function=asm.split(sym+":",1)[1]
    size=re.search(r"^[ \t]*\.size\s+"+sym+r"\b.*$",function,re.M)
    assert size, "missing T24 function size"
    body=function[:size.start()]
    # LLVM spells .-symbol as .LtmpN-symbol, with an extra local
    # label immediately before .size. Strip only that exact marker.
    marker=re.fullmatch(r"\s*\.size\s+"+sym+r",\s*(\.Ltmp[0-9]+)-"+sym+r"\s*",size[0])
    if marker:
        label=marker[1]+":"
        assert body.count(label)==1 and body.endswith("\n"+label+"\n")
        body=body.removesuffix(label+"\n")
    emitted=load(name+":\n"+body)
    if src != emitted:
        for i,(a,b) in enumerate(zip(src[1],emitted[1])):
            if a!=b:
                raise AssertionError((i,a,b))
        raise AssertionError((src[0],emitted[0],len(src[1]),len(emitted[1])))
    print(sym, "matches the checked source.")

if __name__=="__main__":
    verify()
