#!/usr/bin/env python3
"""Decode the exact ELF x86-64 instructions of the T24 core.

This checker only accepts the simple single-function relocatable object,
with no code relocations, and the integer and EVEX subset in this core.
No executable code from the object runs on the checking host.
"""
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import sys


def elf(data, expected):
    # ELF64 LE, REL, x86-64
    assert data[:7] == b'\x7fELF\x02\x01\x01'
    assert struct.unpack_from("<HH",data,16)==(1,62)
    off=struct.unpack_from("<Q",data,40)[0]
    ent,count,names=struct.unpack_from("<HHH",data,58)
    assert ent==64
    table=[struct.unpack_from("<IIQQQQIIQQ",data,off+i*ent) for i in range(count)]
    def content(i):
        b,n=table[i][4:6]
        return data[b:b+n]
    def name(i):
        return content(names)[table[i][0]:].split(b"\0")[0].decode()
    text,=[i for i in range(count) if name(i)==".text"]
    assert not any(row[1] in (4,9) and row[7]==text for row in table)
    sym,=[i for i in range(count) if name(i)==".symtab"]
    strs=content(table[sym][6])
    found=[]
    for n,info,other,k,addr,length in struct.iter_unpack("<IBBHQQ",content(sym)):
        symbol=strs[n:].split(b"\0")[0]
        if symbol == expected.encode():
            assert k==text and info==0x12 and other==2 and length>0
            found.append(content(text)[addr:addr+length])
    assert len(found)==1
    return found[0]


def z(i):
    assert 0<=i<32
    return "%zmm"+str(i)


def decode(raw,verbose=False):
    pos=0
    seq=[]
    targets=set()
    offsets={}
    def take(n):
        nonlocal pos
        b=raw[pos:pos+n]
        assert len(b)==n
        pos+=n
        return b
    def number(n):
        return int.from_bytes(take(n),"little",signed=True)
    def imm(n):
        return "$"+str(n)
    def emit(name,*args):
        offsets[start]=len(seq)
        seq.append((name,list(args)))
        if verbose:
            print(f"{start:04x}",raw[start:pos].hex(" "),name,*args)
    def evex():
        p0,p1,p2,op,m=take(5)
        # No masking, zero-merge, SAE or broadcast. All vectors 512 bits.
        assert p2&0xf7==0x40 and p1&7==5 and p0&8==0
        space=p0&7
        w=p1>>7
        mode=m>>6
        r=((m>>3)&7)|((~p0>>4)&8)|((~p0)&16)
        v=((~p1>>3)&15)|((~p2<<1)&16)
        b=(m&7)|((~p0>>2)&8)
        if mode==3:
            operand=z(b|((~p0>>2)&16))
        else:
            index=""
            if m&7==4:
                sib=take(1)[0]
                assert sib>>6==0
                x=((sib>>3)&7)|((~p0>>3)&8)
                b=(sib&7)|((~p0>>2)&8)
                index=","+{8:"%r8",0:"%rax"}[x]
            base={2:"%rdx",6:"%rsi",7:"%rdi"}[b]
            d=0 if mode==0 else 64*number(1) if mode==1 else number(4)
            operand=(str(d) if d else "")+"("+base+index+")"
        if (space,op)==(1,0xef):
            emit("vpxorq" if w else "vpxord",operand,z(v),z(r))
        elif (space,op)==(3,0x25):
            assert w==1 and mode==3
            emit("vpternlogq",imm(take(1)[0]),operand,z(v),z(r))
        else:
            assert space==1 and w==int(op!=0xe7) and v==0,(space,op,w,v)
            if op==0x6f:emit("vmovdqa64",operand,z(r))
            elif op==0x7f:emit("vmovdqa64",z(r),operand)
            elif op==0xe7:
                assert mode!=3
                emit("vmovntdq",z(r),operand)
            else:raise AssertionError((pos,op))
    while pos<len(raw):
        # Branch targets in this function are direct relative addresses.
        # A return preceding the private body can only be followed by the
        # assembler's alignment gap. Nothing targets the bytes in that gap.
        if seq and seq[-1][0]=="retq":
            forward=[v for v in targets if v>=pos]
            assert len(forward)==1 and forward[0]-pos<64 and forward[0]%64==0
            pos=forward[0]
        start=pos
        b=take(1)[0]
        if b==0x62:evex()
        elif b==0x31:
            assert take(1)==b"\xc0"
            emit("xorl","%eax","%eax")
        elif b==0x45:
            assert take(2)==b"\x31\xc0"
            emit("xorl","%r8d","%r8d")
        elif b==0x83:
            assert take(1)==b"\xc0"
            emit("addl",imm(number(1)),"%eax")
        elif b==0x41:
            assert take(2)==b"\x81\xc0"
            emit("addl",imm(number(4)),"%r8d")
        elif b==0x3d:emit("cmpl",imm(number(4)),"%eax")
        elif b==0x48:
            assert take(2)==b"\xd1\xe9"
            emit("shrq","$1","%rcx")
        elif b==0xc5:
            assert take(2)==b"\xf8\x77"
            emit("vzeroupper")
        elif b==0xc3:emit("retq")
        elif b in (0xe8,0x72,0x73,0x0f):
            cond=take(1)[0] if b==0x0f else b
            delta=number(1 if b in (0x72,0x73) else 4)
            target=pos+delta
            targets.add(target)
            emit({0x72:"jb",0x73:"jnc",0x82:"jb",0x83:"jnc",0xe8:"callq"}[cond],"@"+str(target))
        else:raise AssertionError((start,b,raw[start:start+16].hex()))
    return {"@"+str(t):offsets[t] for t in targets},[(mn,args,mn+" "+", ".join(args)) for mn,args in seq]


def compare(reference,program):
    def canonical(pair):
        labels,ops=pair
        for i,args,_ in ops:
            yield i,tuple(labels.get(a,a) for a in args)
    a,b=map(lambda seq:list(canonical(seq)),[reference,program])
    for i,(first,second) in enumerate(zip(a,b,strict=True)):
        assert first==second,(i,first,second)


def assemble(ref,name):
    args=ref.opts
    src=ref.KERNEL/(name+".s")
    sym="rf_"+name
    if args.source_only:
        print("Assembling the source kernel.")
        text=src.read_text()
    else:
        asm=(args.root/"prover/prover-v4.s").read_text()
        sym+="_lvm_v4"
        assert asm.count(sym+":")==1
        start=asm.index(sym+":")
        stop=re.search(r"^\s*\.size\s+"+sym+r"\b.*$",asm[start:],re.M)
        assert stop
        text=f".text\n.globl {sym}\n.hidden {sym}\n.type {sym},@function\n"+asm[start:start+stop.end()]
        print("Assembling the emitted v4 kernel.")
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)
        (path/"input.s").write_text(text)
        command=(["clang","--target=x86_64-linux-gnu"] if sys.platform=="darwin" else ["gcc"])
        subprocess.run(command+["-c","input.s","-o","input.o"],check=True,cwd=path)
        raw=elf((path/"input.o").read_bytes(),sym)
    program=decode(raw)
    compare(ref.load(src.read_text()),program)
    print("Decoded and matched",len(raw),"bytes and",len(program[1]),"instructions.")
    return program

def main():
    import check_t24 as ref
    ref.step_identity()
    ref.validate(assemble(ref,"t24_theta"),assemble(ref,"t24_theta_step"))


if __name__=="__main__":
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    main()
