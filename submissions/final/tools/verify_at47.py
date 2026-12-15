#!/usr/bin/env python3
"""Check the initialized ranks, write coverage, and full AT47 bilinear tensor."""
import argparse
import ast
from functools import reduce
from operator import xor
from pathlib import Path
import re

LOCAL = Path(__file__).resolve().parent

def one(pattern, code):
    found = re.findall(pattern,code,re.S)
    assert len(found)==1, (pattern,len(found))
    return found[0]

def kernel(code):
    return "mod at47 {" + one(r"\bmod at47 \{(.*?)\n\}\n",code)+"\n}\n"

def check(code):
    code=kernel(code)
    def array(name):
        return ast.literal_eval(one(rf"const {name}: [^\n]*? = (\[.*?\]);", code))
    cluster=[array("CLUSTER_3")]+array("CLUSTERS_4")
    assert sorted(sum(cluster,[]))==list(range(47))

    # A vector at any rank and byte is a bilinear form in 16 left and
    # 16 right input coordinates, represented by a 256-bit monomial mask.
    u=[1<<j for j in range(16)]
    for i,j in array("U_OPS"):
        u.append(u[i]^u[j])
    left=[u[k] for k in array("U_OUT")]
    forms={}
    body=code.split("pub(super) unsafe fn dense_sums",1)[1]
    assert body.count("for j in 0..2 {")==1
    assert body.count("for u in 0..4 {")==1
    assert body.count("for pos in 0..16 {")==1
    calls=re.findall(r"panel_([34])\(pj, (m(?:\.add\(\d+\))?), &mut prod, (CLUSTER_3|CLUSTERS_4\[\d+\]), \|pi\| \{(.*?)\}\);",body,re.S)
    assert len(calls)==12
    for order,(size,offset,ts,expr) in enumerate(calls):
        assert ts==("CLUSTER_3" if order==0 else f"CLUSTERS_4[{order-1}]")
        assert offset==("m" if order==0 else f"m.add({600+800*(order-1)})")
        assert int(size)==len(cluster[order])
        symbols={f"q{i}":1<<i for i in range(16)}
        assert re.findall(r"q(\d+)",expr[:expr.index("=")])==re.findall(r"load_q\(pi, (\d+)\)",expr)
        def operand(text):
            return reduce(xor,[symbols[x] for x in re.findall(r"[qst]\d+",text)])
        for name,rhs in re.findall(r"let ([st]\d+) = ([^;]+);",expr):
            symbols[name]=operand(rhs)
        out=re.findall(r"xor[23]\([^)]*\)|[qst]\d+",expr[expr.rindex("["):])
        assert len(out)==int(size)
        for rank,rhs in zip(cluster[order],out):
            assert rank not in forms
            forms[rank]=sum(operand(rhs)<<(16*i) for i in range(16) if left[rank]>>i&1)
    assert set(forms)==set(range(47))
    for size in (3,4):
        text=one(rf"unsafe fn panel_{size}<F>\((.*?)\n    \}}\n",code)
        assert text.count("for i2 in 0..25 {")==1
        rows=re.findall(r"prod\[ts\[(\d)\]\]\.write\(\[([^]]+)\]\);",text)
        assert rows==[(str(r),", ".join(f"a{r}{k}" for k in range(4))) for r in range(size)]
        assert f"let mi = m.add({8*size} * i2);" in text
        seen=set()
        tmp={}
        for line in re.findall(r'^\s+"([^"]+)",',text,re.M):
            if line.startswith("vgf2p8affineqb "):
                disp,r,eo,t=one(r"vgf2p8affineqb \$0, (\d+)\(\{m\}\)\{\{1to8\}\}, \{v(\d)([eo])\}, \{t(\d)\}",line)
                tmp[t]=(r,eo,int(disp)//8)
                assert int(disp)%8==0
            else:
                b,a,r,c=one(r"vpternlogq \$0x96, \{t(\d)\}, \{t(\d)\}, \{a(\d)(\d)\}",line)
                k=int(r)*4+int(c)
                assert tmp[a]==(r,"e",k) and tmp[b]==(r,"o",4*size+k)
                assert k not in seen
                seen.add(k)
        assert seen==set(range(4*size))

    w={f"p[{r}][u]":v for r,v in forms.items()}
    func=one(r"unsafe fn recombine_w\((.*?)\n    \}\n",code)
    for var,rhs in re.findall(r"let (w\d+) = ([^;]+);",func):
        assert "xor_si512" in rhs or "ternarylogic_epi64::<0x96>" in rhs
        w[var]=reduce(xor,[w[key] for key in re.findall(r"p\[\d+\]\[u\]|w\d+",rhs)])
    out=one(r"\n            \[(w\d+, w\d+[^\]]+)\]",func).split(", ")
    assert len(out)==16
    cells=set()
    assert "let r_c = pos / 4;" in body and "let c_c = pos % 4;" in body
    assert "(&raw mut (*sums.as_mut_ptr())[2 * c_c + j][4 * r_c + u]).write(out[pos]);" in body
    for pos,key in enumerate(out):
        r,c=divmod(pos,4)
        assert w[key]==sum(1<<((4*r+k)*16+4*k+c) for k in range(4))
        for j in range(2):
            for u in range(4):
                cells.add((2*c+j,4*r+u))
    assert cells=={(i,j) for i in range(8) for j in range(16)}
    return "47 rank rows, 16 bilinear outputs, 128 initialized ZMMs"

def inspect(path,control):
    asm=path.read_text()
    panels=list(re.finditer(r"\bvgf2p8affineqb\s+\$0, 248\(%\w+\)\{1to8\}",asm))
    assert len(panels)>=11,"did not find AT47 panel loops"
    starts=[p.start() for p in panels if sum(abs(q.start()-p.start())<90000 for q in panels)>=11]
    assert len(starts)==11,len(starts)
    region=asm[starts[0]-6400:starts[-1]]
    zeroes=re.findall(r"movl\s+\$(8192|12032), %edx",region)
    if control:
        assert zeroes==["8192","12032"] and "memset" in region
    else:
        assert not zeroes and not re.search(r"mem(set|cpy|move)|rep\s+stos",region)
        # The last panel stores and W recombination precede the first
        # carry-less multiply. An array return here can add an 8 KiB copy.
        tail=asm[starts[-1]:starts[-1]+40000]
        first=tail.index("vpclmulqdq")
        assert "vpunpcklbw" in tail[:first]
        assert not re.search(r"mem(set|cpy|move)|rep\s+(stos|movs)",tail[:first]), "copy or fill before AT47 weighting"
    print(path, "AT47 setup fills",zeroes)

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source",type=Path,default=LOCAL.parent/"prover/crates/keccak_gkr/src/products_gfni.rs")
    ap.add_argument("--baseline",type=Path)
    ap.add_argument("--asm",type=Path)
    args=ap.parse_args()
    body=args.source.read_text()
    print(check(body))
    changes=[("3, 35, 36]", "3, 35, 35]"),("prod[ts[2]].write", "prod[ts[1]].write"),
             ("CLUSTERS_4[9], |pi|","CLUSTERS_4[8], |pi|"),("2 * c_c + j","2 * c_c"),
             ("xor3(q9, q10, q11)", "xor3(q9, q10, q9)"), ("96({m}){{1to8}}, {v0o}", "104({m}){{1to8}}, {v0o}")]
    for before,after in changes:
        assert before in body,before
        try:check(body.replace(before,after))
        except (AssertionError,KeyError):pass
        else:raise AssertionError(before)
    print(f"{len(changes)} deliberate corruptions rejected")
    if args.baseline: inspect(args.baseline,True)
    if args.asm: inspect(args.asm,False)
