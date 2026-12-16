"""Check the PR488 padded leaf change in a rebuilt entry against the original Keccak formula.

Use Python 3.11+ with assertions and point --harness at the trusted benchmark harness.
This checks the source, permutation store contract and a scalar model. It does not execute AVX-512.
"""
import argparse
import hashlib
import re
import sys
from pathlib import Path
from random import Random
from struct import pack,unpack

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def source_contract(entry):
    root=entry/"prover/crates/keccak256/src"
    asm=root/"keccak_avx512.s"
    src=root/"lanes.rs"
    assert digest(asm)=="b4663b73a07902517ac86a0b022e3cfe9279587d2df84d9705907ae467568d5c"
    assert digest(src)=="0d49dc3493aa3df247837b355c240311b3b861792bc156f89c4d8a4d6af2dc1f"
    s=src.read_text()
    assert "out.len() - 1 <= (u32::MAX - first_id) as usize" in s
    func=s.split("fn position_batch_pad256(",1)[1].split("\n    }",1)[0]
    setup,loop=func.split("for (g, dst)")
    assert "st[i] = Avx512::splat(s1[i]);" in setup
    assert "st[STATE_LANES + RATE_LANES - 1] = Avx512::splat(END_BIT);" in setup
    assert "let id_prefix = (1u64 << 40) | (u64::from(first_id) << 8) | u64::from(tag);" in setup
    for needle in ("let base = g * 8;", "absorb_keyed_const_ptr::<RATE_LANES>(ptr,",
                   "absorb_keyed_const_ptr::<{ 32 - RATE_LANES }>(last,",
                   "let last = ptr.add(STATE_LANES);",
                   "let start = _mm512_set1_epi64((id_prefix + ((base as u64) << 8)) as i64);",
                   "last.add(32 - RATE_LANES).write(Avx512(_mm512_add_epi64(start, offsets)));",
                   "rf_keccak_permute8(ptr.cast(), 1, last.cast(), 1, 0);"):
        assert needle in loop,needle
    offsets=re.search(r'let offsets = _mm512_set_epi64\(([0-9, ]+)\);',loop)
    assert offsets
    offsets=list(reversed([int(v) for v in offsets[1].split(",")]))
    assert offsets==[256*i for i in range(8)]
    # Walk the concrete mode=1, n_extra=1 path through the pinned assembly.
    body=asm.read_text().split("\nrf_keccak_permute8:\n",1)[1].split(".Lrf_keccak_pow_result:",1)[0]
    inst=[" ".join(l.split("#",1)[0].split()) for l in body.splitlines()]
    labels={l[:-1]:i for i,l in enumerate(inst) if l.endswith(":")}
    i=0
    count=1
    reads=[]
    extra=[]
    stores=[]
    pred=None
    while i<len(inst):
        op=inst[i]
        i+=1
        if op in ("testq %rcx, %rcx","testl %esi, %esi","cmpl $2, %esi"):
            pred={"testq %rcx, %rcx":count!=0,"testl %esi, %esi":True,"cmpl $2, %esi":False}[op]
        elif op.startswith(("jnz ","jz ","jae ","jmp ")):
            name,dst=op.split()
            if name=="jmp" or (not pred if name=="jz" else pred):
                i=labels[dst]+1
        elif op=="decq %rcx":
            count-=1
            assert count==0
        elif op=="ret":
            break
        elif "(%rdi)" in op or "(%rdx)" in op:
            m=re.fullmatch(r"vmovdqu64 (\d+)\(%rdi\), %zmm(\d+)",op)
            if m:
                reads.append((int(m[1]),int(m[2])))
                continue
            m=re.fullmatch(r"vpxorq (\d+)\(%rdx\), %zmm(\d+), %zmm\2",op)
            if m:
                extra.append((int(m[1]),int(m[2])))
                continue
            m=re.fullmatch(r"vmovdqu64 %zmm(\d+), (\d+)\(%rdi\)",op)
            assert m,op
            stores.append((int(m[2]),int(m[1])))
    assert op=="ret" and count==0
    for items,n in ((reads,25),(extra,17),(stores,5)):
        assert items==[(64*i,i) for i in range(n)]
    print("Digest mode reads 25 state lanes and 17 extra lanes. Only state lanes 0 to 4 are stored.")
    return offsets

def headers(first,base,tag,offsets):
    assert 0<=first<=first+base+7<2**32 and not base%8
    prefix=(1<<40)|(first<<8)|tag
    return [prefix+(base<<8)+off for off in offsets]

def model(offsets):
    from rfh.keccak import keccak_f,keyed
    total=0
    for tree,h in [(1,22),(2,21)]:
        first=(tree<<29)+(1<<h)
        for base in range(0,1<<h,8):
            ids=headers(first,base,0xe4,offsets)
            for j,x in enumerate(ids):
                assert x==((first+base+j)<<8)|0xe4|(1<<40)
            total+=8
    print(f"All {total:,} level 1 and 2 leaf positions matched the header formula.")
    rng=Random(440488)
    cases=0
    for tag in (0,0xe1,0xe2,0xe3,0xe4,255):
        for first in (0,1,249,65532,(1<<24)-7,2**32-24):
            key=rng.randbytes(32)
            s1=keccak_f(list(unpack("<4Q",key))+[0]*21)
            lanes=[[None]*17+s1[17:]+[None]*16+[1<<63] for _ in range(8)]
            for base in (0,8,16):
                ids=headers(first,base,tag,offsets)
                for lane,x in enumerate(ids):
                    actual=lanes[lane]
                    data=rng.randbytes(256)
                    words=unpack("<32Q",data)
                    actual[:17]=[a^b for a,b in zip(s1[:17],words[:17],strict=True)]
                    actual[25:40]=words[17:]
                    actual[40]=x
                    assert actual[17:25]==s1[17:] and actual[41]==1<<63
                    header=bytes([tag])+pack("<I",first+base+lane)
                    assert pack("<17Q",*actual[25:])==data[136:]+header+b"\x01"+bytes(9)+b"\x80"
                    tmp=keccak_f(actual[:25])
                    for j,a in enumerate(actual[25:]):
                        tmp[j]^=a
                    # Digest mode returns the first five lanes. Poison the remainder
                    # of the rate to expose any dependency on unrefreshed words.
                    actual[:5]=keccak_f(tmp)[:5]
                    actual[5:17]=[None]*12
                    assert pack("<4Q",*actual[:4])==keyed(key,bytes(104)+data+header)
                    cases+=1
    print(cases,"padded leaf digests passed with arbitrary tags, boundary IDs and repeated workspace reuse.")

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("entry",type=Path)
    ap.add_argument("--harness",type=Path,required=True)
    options=ap.parse_args()
    sys.path.insert(0,str(options.harness.resolve()))
    model(source_contract(options.entry))
