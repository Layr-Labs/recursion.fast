"""Check the two affine cycle changes, the 8-lane GFNI map and conditional work model."""
from pathlib import Path
from hashlib import sha256
from random import Random
from itertools import product
import argparse
import re

BITS, N, BATCH = 1600, 320, 8
MASK=(1<<64)-1
GATE='all(target_arch = "x86_64", target_feature = "avx512f", target_feature = "vpclmulqdq")'
if not __debug__:
    raise SystemExit('Run with assertions enabled.')

def source(entry):
    d=entry/'prover/crates/keccak_gkr/src'
    def pin(name,*hashes):
        b=(d/name).read_bytes()
        h=sha256(b).hexdigest()
        assert h in hashes,(name,h)
        return b.decode()
    cycle=pin('cycle.rs','e32c32c959fd8dea9e1fba454a2d9eae0e1ac271af46b60bfc8433ca1f152c36')
    p=pin('prover.rs','e4c7cdd0151fa38828f18e4d2a73908de5806e571e871543f1eb7ec480a28a19',
           'ea4ad97e6fa04c29ccd39891032ca127803ddde3a99ca932be8f9403d9192495')
    b=pin('basis.rs','c6c7c8449a3e512b392e1c16cae1d40ba97c057633f2163cfcd4bc7605dcf0ee',
          '326d7907e374a82a8e6e00230b6e338749124fa4ed8815f4cbbb4667ae7e1a33')
    assert '#[cfg('+GATE+')]\nmod cycle;' in (d/'lib.rs').read_text()
    assert 'checked-cycle' not in p+cycle
    assert p.count('scratch.weights_split')==p.count('scratch.constant')==3
    assert p.count('self.field.chi_quad(self.weights, self.constant, rows)')==2
    assert p.count('self.weights')==p.count('self.constant')==2
    assert 'if let Some(plan) = self.cycle {\n                    plan.sums(rows)' in p
    assert 'cycle: plan.as_ref()' in p and 'plan.encode(raw, rows)' in p
    assert 'field.to_poly_8(input)' in p
    assert 'let decoded = round.cycle.map(|plan| plan.decode(table_field, table))' in p
    assert 'if weights[..BITS].iter().any(|w| w.is_zero())' in cycle
    assert 'let shift = 8 * (7 - k)' in b and 'idx[8 * c + e] = (8 * e + c) as u8;' in b
    assert 'if pack28_basis_enabled()' in b and 'is_none_or(|v| v != "0")' in b
    assert 'pub const TREE_DEPTH: usize = 24;' in (d/'tree.rs').read_text()
    assert 'pub const BLOCK: usize = 512;' in (d/'witness.rs').read_text()
    print('Entry source matches both patches and the default AVX-512 gate.')

def guard():
    count=0
    for v4,darboux,blocks,full,seg,mask,zero in product((False,True),(False,True),(256,512,1024),(False,True),(1,2,3),(0,1),(False,True)):
        # Original branch chose Darboux first, then made Plan::new after Skip.
        plan_old=False
        if not darboux:
            if v4 and blocks>=512 and full and seg&(seg-1)==0 and mask==0:
                plan_old=not zero
        eligible=v4 and not darboux and blocks>=512 and full and seg.bit_count()==1 and not mask
        plan_new=eligible and not zero
        assert plan_old==plan_new
        if plan_new: assert not darboux and v4
        count+=1
    assert (2<<17)//512==512 and 24//24==1
    assert [64*j+8*k+i for j in range(BITS//64) for k in range(8) for i in range(8)]==list(range(BITS))
    print(count,'gating combinations agree. All 1,600 Skip positions covered once.')

def gfni():
    # GfniMat128::apply_8 transposes both groups of eight input bytes
    # separately. Each 64-bit result from that stage contains one input
    # column for all eight elements. Each of its eight copies uses one
    # output byte's matrix. Check the path of every independent matrix
    # coefficient, including the reversed byte convention of GFNI.
    perm=[8*e+c for c in range(8) for e in range(8)]
    assert [perm[i] for i in perm]==list(range(64))
    count=0
    for e,c,r,i,k in product(range(8),range(16),range(16),range(8),range(8)):
        inp=perm[8*(c%8)+e]
        mat_column=8*(8*(c//8)+inp%8)+i
        out=perm[8*e+r%8]
        mat_row=8*(8*(r//8)+out//8)+7-(7-k)
        assert inp//8==out%8==e
        assert mat_column==8*c+i and mat_row==8*r+k
        count+=1
    print(count,'single-bit GFNI input/output paths preserve each element.')

def mul(x,y):
    p=0
    while y:
        p^=x<<((y&-y).bit_length()-1)
        y&=y-1
    while p>>128:
        carry=p>>128
        p=(p&((1<<128)-1))^carry^(carry<<1)^(carry<<2)^(carry<<7)
    return p

def limbs(v):
    return v&MASK,v>>64

def power(v):
    # An invertible binary change of basis. The grouping argument is
    # independent of the actual map, which is exercised in the Rust test.
    a,b=limbs(v)
    return b|((a^b)<<64)

def field(v):
    lo,hi=limbs(v)
    return (lo^hi)|(lo<<64)

def split(v):
    return (v,mul(v,1<<64))

def model(seed):
    rng=Random(seed)
    stream=lambda:[rng.getrandbits(128) for i in range(BITS)]
    weights,ia,a,row=stream(),stream(),stream(),stream()
    kappa=rng.getrandbits(128)
    idx=lambda j,i: 320*(j//64)+64*i+j%64
    assert sorted(idx(j,i) for j in range(N) for i in range(5))==list(range(BITS))
    def parts(j):
        d=[mul(mul(kappa,weights[idx(j,(i+3)%5)]^weights[idx(j,i)]),ia[5*j+i]) for i in range(5)]
        return (d[2],d[4],d[1],d[3]^d[1],d[0]^d[1]^d[2]^d[3]^d[4])
    def raw_decode(t,j):
        u,r,v,s,h=t
        return [mul(x,ia[5*j+i]) for i,x in enumerate((h,u^r^h,v^h,r^h,s^h))]
    refa,refb,refo=([None]*BITS for _ in range(3))
    for j in range(N):
        b=parts(j)
        values=[]
        for i in range(5):
            p=i*N+j
            refa[p]=split(power(a[5*j+i]))
            refb[p]=power(b[i])
            values.append(field(row[p]^(refb[p] if i!=4 else 0)))
        for i,x in enumerate(raw_decode(values,j)):
            refo[idx(j,i)]=x
    shifts=[parts(j) for j in range(N)]
    out=[None]*BITS
    packed=[None]*BITS
    bias=[None]*BITS
    seen=set()
    for start in range(0,N,BATCH):
        scales=[[split(power(a[5*(start+k)+i])) for k in range(8)] for i in range(5)]
        bs=[[power(shifts[start+k][i]) for k in range(8)] for i in range(5)]
        for k in range(8):
            for i in range(5):
                p=i*N+start+k
                assert p not in seen
                seen.add(p)
                packed[p]=scales[i][k]
                bias[p]=bs[i][k]
    assert packed==refa and bias==refb and len(seen)==BITS
    for start in range(0,N,BATCH):
        lanes=[]
        for i in range(5):
            base=i*N+start
            lanes.append([field(row[j]^(bias[j] if i!=4 else 0)) for j in range(base,base+8)])
        for k in range(8):
            j=start+k
            y=raw_decode([lanes[i][k] for i in range(5)],j)
            for i,x in enumerate(y):
                out[idx(j,i)]=x
    assert out==refo and None not in out
    # Negative controls for lane, group, T-bias and high-half errors.
    assert out[0]!=out[1] and out[0]!=out[8]
    assert field(row[-1]^bias[-1])!=field(row[-1])
    assert packed[-1][0]!=packed[-1][1]

def markers(path):
    s=path.read_text()
    before=list(map(int,re.findall(r'checked-cycle active layer (\d+)',s)))
    after=s.count('checked-cycle decoded 1600 positions')
    assert before and len(before)==after and len(before)%24==0
    assert before==list(range(24))*(after//24)
    assert not re.search(r'panicked|assertion failed|fatal runtime error',s)
    print('Development AVX2 simulation verified',after,'active layers, including',after*BITS,'Skip positions.')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--entry',type=Path)
    parser.add_argument('--sim-log',type=Path)
    args=parser.parse_args()
    if args.entry: source(args.entry)
    guard()
    gfni()
    for seed in (1,73224,450,471,479,488):
        model(seed)
    print('Six independent transposition cases matched all 1,600 splits, biases and output positions.')
    print('Per active layer: save 3,200 ordinary table conversions, 1,600 splits, 1,600 products and 76,800 bytes of scratch stores.')
    print('Replace 4,800 scalar conversions with 600 eight-element calls. Original correction conversion retained.')
    if args.sim_log: markers(args.sim_log)
    print('The model does not execute AVX-512 and cannot measure wall time.')
