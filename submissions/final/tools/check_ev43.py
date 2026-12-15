#!/usr/bin/env python3
"""Offline EV544 43L audit. Optional signed-fixture mode checks the wire and trace.
Use only with the challenge's trusted harness. Does not evaluate the verifier,
re-answer the private oracle, evaluate the GKR identities or run Lean's kernel.
"""
import argparse
from ast import literal_eval
from collections import Counter
from hashlib import sha1, sha256
from math import comb, factorial
from pathlib import Path
import re
import sys

HEIGHT = (23, 22, 21)
ROWS = (30, 21, 17)
LEAF = (344, 256, 256)
SENT = (340, 256, 240)
WIDTH = ([32]+[28]*15+[25]*2+[24]*6, [32]+[28]*16+[25]*2+[24]*4,
         [32]+[28]*16+[26]*2+[25]*2+[24])
QUERY = (1736232090682, 1489368159894, 35486842717059)
FOLD = (5771603405950538, 5766185755694640, 6008715251124900)
BATCH = 2169106600188332
CAPS = {28:1, 26:3, 25:5, 24:14}
FRONT = 13351
MAX = 64923
Q = 1 << 128
U = 1 << 64

def need(ok, why):
    if not ok:
        raise ValueError(why)

def digits(expr):
    return tuple(int(v) for v in expr.split(','))

def one(pat, text):
    matches = re.findall(pat, text, re.M)
    need(len(matches) == 1, pat)
    return matches[0]

def git_hash(kind, data):
    return sha1(kind + b' ' + str(len(data)).encode() + b'\0' + data).digest()

def ceil(n,d):
    return (n+d-1)//d

def u64(x):
    return x.to_bytes(8,'little')

def le(b):
    return int.from_bytes(b,'little')

def audit_security(proof):
    levels = literal_eval(one(r'^def levels .*:=\n  (\[[\d,\s\[\]()]+\])$', proof))
    widths = literal_eval(one(r'^def mchgBytesList .*:=\n  (\[[\d,\s\[\]]+\])$', proof))
    need(tuple([32]+row for row in widths) == WIDTH, 'Lean depth schedule')
    for name, want in [('queries',ROWS), ('queryT',QUERY), ('foldT',FOLD), ('foldNeed',(3193,3196,3067))]:
        need(digits(one(r'^def '+name+r' .*:= \[([\d, ]+)\]$',proof)) == want,name)
    need(int(one(r'^def batchT .*:= (\d+)$',proof)) == BATCH,'batch threshold')
    need(sum(w < 28 for row in widths for w in row) == 19 <= 64,'depth count')
    need(2 * 32**24 <= 33**24, 'tail margin')
    for b,c in CAPS.items():
        if b != 28:
            fit = lambda z: 2**(192*z+49) <= factorial(z)*2**(z*(8*b+1))
            need(fit(c) and not fit(c-1), 'collision cap')
    js = []
    for i,(k,r,f,aend,witness) in enumerate(levels):
        h, q, t = HEIGHT[i], ROWS[i], QUERY[i]
        n, d = 1 << h, (1 << k) - 1 + f
        need(h==k+r and f==len(witness)==(6,4,4)[i] and k==(16,12,8)[i],'level shape')
        jl = lambda a, degree: n*(a-degree)//(a*a-n*degree)
        # Sum the interpolation dimensions directly, independently of sixSum.
        budget = []
        for j,(m,D,b) in enumerate(witness,1):
            a = aend-f+j
            M = min(D,(m*a-D-1)//d)
            need(1<=m and 1<=M and d+1<b<a<=n and n*(d+1)<b*b and
                 n*d<(a-1)**2 and comb(n,2)<=Q, 'fold dimensions')
            need(n*sum((m-t)*(D+1-t) for t in range(min(m-1,M)+1)) <
                 sum((m*a-D-d*t)*(D+1-t) for t in range(M+1)), 'interpolation admission')
            budget.append(jl(b,d+1)+2*jl(a-1,d)+
                          ceil(D*D*(a-b)**2+4*d*d*M*M*D**3*n*n,Q*(a-b)**2))
        need(max(budget)==(3193,3196,3067)[i] and
             2046*U//(2048*max(budget))==FOLD[i], 'fold thresholds')
        need(n*d<(aend-f)**2, 'list dimensions')
        js.append(jl(aend-f,d))
        need(2048*comb(js[-1],2)*(k+f)**2*U<=2046*2**192, 'OOD pair')
        C = 128//h
        K = ceil(q,C)-1
        need((C,K)==((5,5),(5,4),(6,2))[i], 'draw extraction')
        passes = 33*2**27*t + 4440
        delta, reach = 0,1
        for depth,b in enumerate(widths[i],1):
            if b<28:
                load = ceil(33*C*(1<<32)*t,32<<depth) + ceil(33*K*C*passes,32<<depth) + 8880
                need((1<<139)*reach*load<=2045*(1<<(8*b)), 'retroactive load')
            delta += (CAPS[b]-1) << (h-depth)
            reach += CAPS[b]-1
        need(delta==(1587,387,85)[i] and (n+delta)**q<=2*n**q,'agreement overhead')
    need(js==[944,1029,869] and BATCH==2046*U//(2048*9*js[0]),'list or batch')
    for i,(_,_,_,aend,_) in enumerate(levels):
        n,q,t = 1<<HEIGHT[i],ROWS[i],QUERY[i]
        a = aend+(1587,387,85)[i]
        nxt = (js+[0])[i+1]
        def allowed(z,w):
            return 2046*U*n**w//(2048*((z-1)**w*Q+2*(w+2)*nxt*n**w))
        need(allowed(a,q)==t and allowed(a,q-1)<t and allowed(a+1,q)<t,'query margins')

def cost(i, positions):
    nodes=set(positions)
    size=SENT[i]*len(nodes)
    for width in WIDTH[i][:0:-1]:
        parents={n//2 for n in nodes}
        size+=(2*len(parents)-len(nodes))*width
        nodes=parents
    return size

def audit_entry(entry):
    lean=entry/'lean'
    fs=entry/'prover/crates/fs6/src'
    files=sorted(lean.glob('*.lean'))
    tree=b''.join(b'100644 '+p.name.encode()+b'\0'+git_hash(b'blob',p.read_bytes()) for p in files)
    need(len(files)==952==len(list(lean.rglob('*.lean'))) and
         git_hash(b'tree',tree).hex()=='fd31f6c998d02bbafdacf0a6dce9a25f3c74e8ba','PR421 Lean tree')
    for f,digest in {
        'claim.json':'8c5ff6789525b0c447e09ba7b3fb927321dd7badca43e5481cfd10196fbdcb21',
        'prover/qblob.s':'5c951470b8c118c4a84f63d770a62e4e936e69d7343734cf2bdd6e3aa2bc39ee',
        fs/'params.rs':'aa4dd8498741722ed26f7e8e6f17159ebd989e5f829b5cbba9f642eddfc511fa',
        fs/'diet.rs':'2ddbecd514dec493f953c3dca4587a9763062708ef6ddfe46bdddeebec2a84fb',
        fs/'schedule.rs':'c1ec323f38761f916bf49a3951c531b75c97e6ad79f04afc0f5ffec91ce0fc99',
        fs/'merkle.rs':'692253d525e9c85dea6e95f04b3f049eff9581cc936806c603579f20bf84beec',
        fs/'transcript.rs':'091c0447e5711f190073d90de91c70cb1690df1fc38940996900af59eec81b08',
        fs/'sub32_l0.rs':'60fed211045c0d8938dd4d5a92c7d58d75aeb7ed3f8c449f6792490b0e67dfdd',
        fs/'codec.rs':'a98abc2851f41451e375c03ae8c4597853613893d9a2c4831fc8f42015f9b5fc'
    }.items():
        need(sha256((entry/f).read_bytes()).hexdigest()==digest,str(f))
    audit_security((lean/'Lvm6Params17BS.lean').read_text())
    params=(fs/'params.rs').read_text()
    levels=one(r'^const PB_LEVELS: \[Level; 3\] = \[([^\]]+)\];',params)
    rows=[digits(x) for x in re.findall(r'level_f\(([^)]+)\)',levels)]
    need([r[:4] for r in rows]==list(zip(HEIGHT,[0]*3,LEAF,ROWS)),'Rust tree shape')
    for name,expected in [('query',QUERY),('fold',FOLD)]:
        need(digits(one(r'^    '+name+r': \[([\d, ]+)\],$',params))==expected,'Rust PoW')
    need(int(one(r'^    batch: (\d+),$',params))==BATCH,'Rust batch')
    merkle=(fs/'merkle.rs').read_text()
    table=one(r'^const WIDTHS: .*? = \[([^\;]+)\];',merkle)
    need(tuple(list(digits(x)) for x in re.findall(r'&\[([\d, ]+)\]',table))==WIDTH, 'Rust widths')
    spec=(lean/'ShortFrontBDef.lean').read_text()
    layout=literal_eval(one(r'^def frontSpec .*:= #(\[[\d,\s\[\]()]+\])$',spec))
    for key,n in dict(logicalFrontB=14888,shortFrontBytes=FRONT,denseWordsB=1861,wireDataWordsB=1646,
                      wireDataEndB=13176,wireMainNonceBitsB=1394,wireNonceBitsB=1442,wirePadBitsB=6).items():
        need(int(one(r'^abbrev '+key+r' : Nat := (\d+)$',spec))==n,key)
    basis=one(r'^pub const BASIS32: .*? = \[([^\]]+)\];',(fs/'sub32_l0.rs').read_text())
    basis=tuple(int(x,16) for x in re.findall('0x[0-9a-f]+',basis))
    coords=one(r'^def coordinates .*:= #\[([^\]]+)\]',(lean/'Subfield32Domain.lean').read_text())
    need(len(basis)==32 and tuple(int(x,16) for x in re.findall('0x[0-9a-f]+',coords))[:32]==basis,
         'Lean/Rust subfield coordinates')
    _,slots=unpack(b'\x53'+bytes(6)+b'\x03'+bytes(14880),layout)
    need(Counter(slots.values())=={0:3,5:54,6:136,8:1,17:13,18:1,19:1,30:3} and
         [k for k,v in slots.items() if v==30]==[9960,10408,14880],'nonce layout')
    need([(r[4],r[5],r[6],r[7]) for r in rows]==[(6,16,7,745553),(4,12,10,133114),(4,8,13,24534)],
         'Rust fold geometry and agreements')
    # The size is (leaf - bottom width)*u_H + sum((2*b_{d+1}-b_d)*u_d) + 2*b_1.
    # All coefficients positive. Equally spaced positions attain every maximum.
    maxima=[]
    for i,(h,q) in enumerate(zip(HEIGHT,ROWS)):
        w=WIDTH[i]
        need(SENT[i]>w[h] and all(2*w[d+1]>w[d] for d in range(1,h)), 'monotone size')
        for n in range(1,q+1):
            maximum=SENT[i]*n+sum((2*min(1<<(d-1),n)-min(1<<d,n))*w[d] for d in range(1,h+1))
            need(cost(i,[(j<<h)//n for j in range(n)]+[0]*(q-n))==maximum,'exact maximum')
        maxima.append(maximum)
    need(maxima==[24476,15218,11878] and sum(maxima)+FRONT==MAX<73224, 'wire cap')
    codec=(lean/'CompactBVerify.lean').read_text()
    need(int(one(r'^def payloadBytes : Nat := (\d+)$',codec))==sum(maxima),'Lean maximum')
    for key,n in dict(PB_L0_WORDS=43,PB_COMPACT_FRONT=14888,PB_COMPACT_SHORT_FRONT=FRONT,PB_COMPACT_PAYLOAD=MAX-FRONT).items():
        need(int(one(r'^pub const '+key+r': usize = ([\d_]+);$',params))==n,key)
    print('PR421 Lean tree, claim, Q, FS, 14 fold witnesses, 19 truncated depths and threshold controls passed.')
    print(f'Exact maximum {FRONT} + {maxima} = {MAX} bytes. Query PoW means {[round(U/t) for t in QUERY]}.')
    return layout,basis

def unpack(pi,layout):
    need(14888 <= len(pi) <= MAX,'terminal length')
    need(pi[0]==0x53 and pi[7]==3 and pi[FRONT-1] < 4,'wire tags or pad bits')
    bits=le(pi[13176:FRONT]) | (le(pi[1:7])<<1394)
    data=8
    words=bytearray()
    nonce={}
    consumed=0
    for tag,arg in layout:
        if tag==0:
            words.extend(pi[data:data+8*arg])
            data+=8*arg
        elif tag==1:
            for _ in range(arg):
                nonce[len(words)]=0
                words.extend(bytes(8))
        elif tag==3:
            nonce[len(words)]=arg
            words.extend(u64(bits%2**arg))
            bits>>=arg
            consumed+=arg
        else:
            need(tag==4,'unknown short front tag')
            words.extend(u64(arg))
    need(data==13176 and consumed==1442 and not bits and len(words)==14888,'wire reconstruction')
    need(words[:24]==b'Slvm6\0\0\x03'+u64(1)+u64(131072),'terminal magic or block count')
    return bytes(words),nonce

def encode(x,basis):
    v=0
    for i in range(32):
        if x>>i & 1:
            v ^= basis[i]
    return v

def kmul(a,b):
    c=0
    while b:
        c ^= a << ((b&-b).bit_length()-1)
        b &= b-1
    while c>=U:
        c ^= (U|27) << (c.bit_length()-65)
    return c

def emul(a,b):
    ar,ai=a%U,a>>64
    br,bi=b%U,b>>64
    r=kmul(ar,br)^kmul(ai,bi)
    s=kmul(ar,bi)^kmul(ai,br)^kmul(2,kmul(ai,bi))
    return r | (s<<64)

def recover_last(row,p,basis,front,rounds):
    # Evaluate the 260 coefficients in the novel polynomial basis.
    x=encode(p,basis)
    cs=[le(front[i:i+16]) for i in range(10720,14880,16)]
    norm=(1,0x5d57376e5f9a7d08,0x5de204c693f45760,0xee05d455856c58a6,
          0x42ce19e1636efc4a,0x11b3831d0c9aed88,0xaf271db45482960b,0x55fcb900a94fe5a9)
    inv=(1,0x07580a2c50a25052,0x5eac2bf32a6ea8e0,0xa9d44ed1d10b7866,0xf7aefc57c539606c,
         0xad765a18545d7390,0xf437d2cbb76142e1,0xaf48f66b9bfcc71a,0xb3180035ec2fd383)
    v=x
    for j,s in enumerate(inv):
        w=kmul(v,s)
        if len(cs)%2:
            cs.append(0)
        cs=[cs[k]^emul(cs[k+1],w) for k in range(0,len(cs),2)]
        if j<8:
            v=kmul(v,v^norm[j])
    vals=[le(row[k:k+16]) for k in range(0,240,16)]+[0]
    for a,b in rounds:
        c=a^emul(b,x)
        vals=[emul(c,vals[k])^vals[k+1] for k in range(0,len(vals),2)]
    need(len(vals)==len(cs)==1,'L2 recovery dimensions')
    return (cs[0]^vals[0]).to_bytes(16,'little')

def check_tree(i,front,basis,trace,start,pi,offset):
    h,q=HEIGHT[i],ROWS[i]
    draws=ceil(q,128//h)
    # The first two levels also draw the challenge for the next linear combination.
    ground=start-draws-(i<2)
    need(len(trace[ground][0])==(72,72,40)[i] and
         all(len(trace[k][0])==32 for k in range(ground+1,start)), 'position draws')
    positions=[(le(a[:16])>>(h*j))%(1<<h) for _,a in trace[ground:ground+draws] for j in range(128//h)][:q]
    rounds=[]
    if i==2:
        for k in range(ground-9,ground-1,2):
            need(len(trace[k][0]) in (104,120) and len(trace[k+1][0])==32,'last fold draws')
            rounds.append((le(trace[k][1][:16]),le(trace[k+1][1][:16])))
    cursor=offset
    idx=start
    def opening(body,depth,p):
        nonlocal idx
        code=(32,28,26,25,24).index(WIDTH[i][depth])
        tag=(0xe0 if depth==h else 0xf0)+code
        query=body+bytes([tag])+((i<<29)+(1<<depth)+p).to_bytes(4,'little')
        need(idx<len(trace) and query==trace[idx][0],f'opening {i} depth {depth}, trace item {idx}')
        idx+=1
        return trace[idx-1][1]
    rows={}
    known={}
    for p in positions:
        if p not in rows:
            row=pi[cursor:cursor+SENT[i]]
            need(len(row)==SENT[i],'truncated row')
            cursor+=SENT[i]
            if i==0:
                row=u64(encode(le(row[:4]),basis))+row[4:]
            elif i==2:
                row+=recover_last(row,p,basis,front,rounds)
            rows[p]=row
        known[p]=opening(rows[p],h,p)
    for d in range(h,0,-1):
        width=WIDTH[i][d]
        def trim(b):
            return b[:24]+bytes(32-width)+b[24+32-width:]
        nodes={p:trim(a) for p,a in known.items()}
        known={}
        for p0 in positions:
            p=p0>>(h-d)
            if p^1 not in nodes:
                sibling=pi[cursor:cursor+width]
                need(len(sibling)==width,'truncated sibling')
                cursor+=width
                nodes[p^1]=sibling[:24]+bytes(32-width)+sibling[24:]
            known[p>>1]=opening(nodes[p&~1]+nodes[p|1],d-1,p>>1)
    co=(1512,9888,10336)[i]
    need(known=={0:front[co:co+32]},'commitment root')
    need(cursor-offset==cost(i,positions) and idx-start==ROWS[i]*(h+1),'tree dimensions')
    return idx,cursor

def verify_wire(s,layout,basis,vk,c):
    from rfh.digest import leaf_stmt,node_stmt
    pi,trace=s.pi,s.trace
    need(len(trace)==1943 and s.idx < 65536,'transcript shape')
    need(Counter(len(q) for q,_ in trace)=={7:1,32:148,40:57,69:1509,72:105,88:33,104:13,
         120:2,128:1,160:1,261:38,349:30,360:1,752:1,856:1,1048:1,4192:1},'query lengths')
    front,nonce=unpack(pi,layout)
    need(front[88:120]==vk and node_stmt(front[56:88],leaf_stmt(front[24:56],131072))==c,'public statement or key')
    need(trace[0][0]==b'lvm6/1\0' and trace[1][0]==trace[0][1]+front[:824],'seed binding')
    answers={}
    for q,a in trace:
        need(answers.setdefault(q,a)==a,'inconsistent repeated query')
    st=trace[1][1]
    current=824
    idx=2
    cursor=FRONT
    sizes=[]
    limits={0:U,5:U//2,6:U//4,8:U//16,19:BATCH}
    while idx<len(trace):
        q,a=trace[idx]
        tree=len(sizes)
        if tree<3 and len(q)==LEAF[tree]+5:
            need(current==(9968,10416,14888)[tree],'opening frame boundary')
            idx,end=check_tree(tree,front,basis,trace,idx,pi,cursor)
            sizes.append(end-cursor)
            cursor=end
            continue
        need(32<=len(q)<=4192 and len(q)%8==0 and q[:32]==st,'chain linkage')
        end=current+len(q)-32
        need(end<=len(front) and q[32:]==front[current:end],'absorbed message')
        for k in range(current,end,8):
            if k in nonce:
                width=nonce.pop(k)
                need(k+8==end,'nonce placement')
                threshold=(QUERY[tree] if width==30 else
                           FOLD[tree] if width in (17,18) else limits[width])
                need(le(a[16:24])<threshold,'proof of work')
        current,st,idx=end,a,idx+1
    need(len(sizes)==3 and not nonce and current==14888 and cursor==len(pi),'exact consumption')
    return sizes

def trace_digest(s):
    from rfh.keccak import keccak256
    return keccak256(b'T'+b''.join(u64(len(q))+q+a for q,a in s.trace))

def signed_root(s,digest):
    # Contract/Signature.lean, base-4 WOTS with 5 checksum digits.
    from rfh.keccak import keccak256
    digits=[(le(digest)>>(2*i))&3 for i in range(128)]
    checksum=sum(3-x for x in digits)
    digits.extend((checksum>>(2*i))&3 for i in range(5))
    ends=bytearray()
    for i,(z,d) in enumerate(zip(s.ots,digits,strict=True)):
        for step in range(d,3):
            z=keccak256(b'W'+u64(s.idx)+bytes([i,step])+z)
        ends.extend(z)
    root=keccak256(b'K'+u64(s.idx)+ends)
    for d,z in enumerate(s.path):
        root=keccak256(b'M'+(z+root if s.idx>>d&1 else root+z))
    return root

def parse_signed(data):
    from rfh import signed
    need(len(data)<=64<<20,'file cap')
    s=signed.parse(data)
    need(s is not None and s.encode()==data,'signed framing')
    need(len(s.pi)<=1<<20 and len(s.trace)<=16384 and s.idx<65536 and
         all(len(q)<=1<<20 for q,_ in s.trace),'signed bounds')
    return s

def check_test_oracle(s):
    from rfh.keccak import keyed
    # Only for the published full6.rs development oracle.
    need(all(keyed(bytes([0x5a])*32,q)==a for q,a in s.trace),'development oracle answers')

def check_children(directory,s,vk,c):
    from rfh.digest import leaf_stmt,node_stmt
    leaves=[]
    for name in ('leaf','leaf2'):
        child=parse_signed((directory/name/'full6.signed').read_bytes())
        need(len(child.pi)==284936 and len(child.trace)==3340 and signed_root(child,trace_digest(child))==vk,'child signature')
        check_test_oracle(child)
        hdr=child.trace[1][0][32:]
        need(child.trace[0][0]==b'lvm6/1\0' and child.trace[1][0][:32]==child.trace[0][1] and
             hdr==child.pi[:824] and hdr[:8]==b'Slvm6\0\0\x01','child seed binding')
        need(hdr[8:24]==bytes(8)+u64(131072) and hdr[88:120]==vk and hdr[56:88]==bytes(32),'child header')
        leaves.append(leaf_stmt(hdr[24:56],131072))
    need(leaves[0]==s.pi[40:72] and leaves[1]==leaf_stmt(s.pi[8:40],131072) and
         node_stmt(*leaves)==c,'recursive statement links')
    print('Both child signatures, development oracle answers and statement links passed.')

def check_fixture(path,layout,basis,vk,c,full6=False,children=False):
    from rfh import signed
    data=path.read_bytes()
    s=parse_signed(data)
    sizes=verify_wire(s,layout,basis,vk,c)
    digest=trace_digest(s)
    need(signed_root(s,digest)==vk,'trace signature')
    if full6:
        check_test_oracle(s)
        print('All terminal development oracle answers passed.')
    if children:
        need(full6 and path.parent.name=='node','children requires full6 fixture directory')
        check_children(path.parent.parent,s,vk,c)
    print(f'{path.name}: {len(data)} B signed, {len(s.pi)} B proof = {FRONT} + {sizes}, {len(s.trace)} queries, idx {s.idx}.')
    print(f'Query nonces {[le(unpack(s.pi,layout)[0][k:k+8]) for k in (9960,10408,14880)]}.')
    def flip(b,k,mask=1):
        return b[:k]+bytes([b[k]^mask])+b[k+1:]
    for invalid in [data[:-1],data+b'\0',u64(1<<30)+data[8:]]:
        need(signed.parse(invalid) is None,'harness accepted malformed frame')
    cases=3
    def reject(s2,k=vk,d=c):
        nonlocal cases
        try:
            verify_wire(s2,layout,basis,k,d)
        except ValueError:
            cases+=1
        else:
            raise RuntimeError('unexpectedly accepted mutation '+str(cases))
    reject(s,flip(vk,0))
    reject(s,d=flip(c,0))
    from dataclasses import replace
    for k in [0,7,8,40,72,13176,FRONT,FRONT+340,FRONT+sum(sizes[:2]),len(s.pi)-1]:
        reject(replace(s,pi=flip(s.pi,k)))
    for mutated in [flip(s.pi,FRONT-1,4),s.pi[:-1],s.pi+b'\0',s.pi.ljust(MAX+1,b'\0')]:
        reject(replace(s,pi=mutated))
    for size in (349,261,69):
        j=next(j for j,(q,a) in enumerate(s.trace) if len(q)==size)
        q,a=s.trace[j]
        for qa in [(flip(q,len(q)-5),a),(flip(q,len(q)-1),a),(q,flip(a,0))]:
            tr=s.trace.copy()
            tr[j]=qa
            reject(replace(s,trace=tr))
    for k in [len(data)-1,len(data)-4768]:
        need(signed_root(parse_signed(flip(data,k)),digest)!=vk,'signature mutation')
        cases+=1
    print(f'All {cases} malformed envelope, proof, binding and position/width/answer/signature mutations rejected.')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('entry',type=Path,nargs='?',default=Path(__file__).resolve().parents[1])
    p.add_argument('--signed',type=Path)
    p.add_argument('--harness',type=Path)
    p.add_argument('--full6',action='store_true',help='Use public diagnostic oracle and adjacent node/meta.txt')
    p.add_argument('--children',action='store_true',help='Also validate both full6 child signatures and statement links')
    p.add_argument('--vk')
    p.add_argument('--statement')
    args=p.parse_args()
    layout,basis=audit_entry(args.entry.resolve())
    need(args.signed or not any([args.children,args.full6,args.vk,args.statement]),'expected --signed')
    if args.signed:
        if args.full6 and not (args.vk and args.statement):
            meta=args.signed.with_name('meta.txt').read_text()
            args.vk=args.vk or one(r'^vk ([0-9a-f]{64})$',meta)
            args.statement=args.statement or one(r'^c ([0-9a-f]{64})$',meta)
        need(args.harness and args.vk and args.statement,'fixture requires trusted --harness, --vk and --statement')
        sys.path.insert(0,str(args.harness.resolve()))
        vk,c=bytes.fromhex(args.vk),bytes.fromhex(args.statement)
        need(len(vk)==len(c)==32,'expected 32-byte vk and statement')
        check_fixture(args.signed,layout,basis,vk,c,args.full6,args.children)

if __name__=='__main__':
    main()
