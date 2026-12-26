"""Reapply the published sean-regents v4 loop placements when code order changes.
 
This script only accepts .LBB labels at basic-block starts. It does not change
branch targets. Use --dqu to replay the published unaligned move substitution.
"""
from pathlib import Path as P
import argparse,re,collections,hashlib,json
def names(p):
    # The raw label's first integer changes with Thin/FatLTO choices.
    # Bind it to the Rust function; ignore its final numeric assembly suffix.
    lookup={};current=''
    for l in p.open():
        if '.type' in l and '@function' in l:
            current=l.split('type',1)[1].split(',')[0].strip()
            current=re.sub(r'\.llvm\.[0-9]+','',current)
        if l.startswith('.LBB'):
            fn=l[4:].split('_')[0]
            lookup[fn]=current
    return lookup
def ident(key,name):
    fn=numeric(key)
    return (name.get(fn,''),key.split('_',1)[-1])
def numeric(key):return key[4:].split('_',1)[0]
def emit(src,out,labels,dqu,power=5):
    out.parent.mkdir(parents=True,exist_ok=True)
    assert src.resolve()!=out.resolve()
    n,u,subs,cg=0,0,0,0
    keep=''
    with src.open()as f,out.open('w')as dst:
        for line in f:
            # GNU as 2.42 does not consume LLVM linker-only profile metadata.
            if line.startswith('.cg_profile '):
                cg+=1
                continue
            if line.startswith('.LBB') and line.strip() in labels:
                if keep=='.p2align\t4\n':keep='';u+=1
                dst.write(keep+f'\t.p2align {power}\n')
                keep='';n+=1
            if dqu:
                subs+=line.count('vmovdqa')
                line=line.replace('vmovdqa','vmovdqu')
            dst.write(keep);keep=line
        dst.write(keep)
    assert n==len(labels),(n,len(labels))
    return dict(total=n,upgraded=u,inserted=n-u,dqu=subs,cg_removed=cg,sha256=hashlib.sha256(out.read_bytes()).hexdigest())
def match(assembly,anchor):
    used={};raw=names(anchor/'long-v4.s')
    sample=names(assembly/'long-v4.s')
    for label in (anchor/'headers.txt').read_text().splitlines():
        assert label.startswith('.LBB') and label.endswith(':')
        used[ident(label,raw)]=label
    hits=set()
    for l in (assembly/'prover-v4.s').open():
        if l.startswith('.LBB') and ident(l.strip(),sample) in used:
            hits.add(l.strip())
    return hits
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('assembly',type=P)
    p.add_argument('out',type=P)
    p.add_argument('--anchor',type=P)
    p.add_argument('--headers',type=P)
    p.add_argument('--dqu',action='store_true')
    p.add_argument('--power',type=int,choices=[5,6,7],default=5)
    p.add_argument('--save',type=P)
    a=p.parse_args()
    assert not(a.headers and a.anchor)
    hits=match(a.assembly,a.anchor)if a.anchor else set(a.headers.read_text().splitlines())if a.headers else set()
    if a.save:a.save.write_text(''.join(l+'\n'for l in sorted(hits)))
    print(json.dumps(emit(a.assembly/'prover-v4.s',a.out,hits,a.dqu,a.power)))
