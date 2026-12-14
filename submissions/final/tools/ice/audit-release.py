"""Cross-check the released encoder, proof ledger and stopping table."""
from pathlib import Path
import json, re
here=Path(__file__).resolve().parent
entry=here.parents[1]
def read(n): return (entry/n).read_text()
def numbers(s): return list(map(int,re.findall(r'[0-9]+',s.replace('_',''))))
def rhs(s,t): return s.split(t,1)[1].splitlines()[0]
def array(s,t): return numbers(rhs(s,t).split('[')[-1].split(']')[0])
lean=read('lean/CompactBVerify.lean')
sf=read('lean/ShortFrontBDef.lean')
p=read('lean/Lvm6Params17BS.lean')
r=read('prover/crates/fs6/src/params.rs')
q=read('prover/crates/r3core/src/open6/reserve.rs')
front=numbers(rhs(sf,'abbrev shortFrontBytes : Nat :='))[0]
cap=numbers(rhs(lean,'def payloadBytes : Nat :='))[0]
assert front==numbers(rhs(r,'PB_COMPACT_SHORT_FRONT: usize ='))[0]==13346
assert cap==numbers(rhs(r,'PB_COMPACT_PAYLOAD: usize ='))[0]==43998
cuts=array(lean,'def cutsBC : List Nat :=')
assert cuts==array(r,'PB_COMPACT_CUTS: &[usize] =')==[0,114,314]
sizes=[front+cap-k for k in cuts]
assert max(sizes)==56*1024
needs=array(p,'def foldNeed : List ℕ :=')
lists=array(p,'theorem lists_eq : levels.map listOf =')
W=array(p,'def queries : List ℕ :=')
assert (needs,lists,W)==([12768,12793,8286],[2326,2970,2403],[21,16,13])
powR=r.split('pub const PB_POW: PbPow = PbPow {',1)[1]
T=array(p,'def queryT : List ℕ :=')
F=array(p,'def foldT : List ℕ :=')
assert T==array(powR,'query: [') and F==array(powR,'fold: [')
assert F==[25*2**64//(32*b) for b in needs]
assert numbers(rhs(p,'def batchT : ℕ :='))[0]==numbers(rhs(powR,'batch: '))[0]==25*2**64//(32*8*lists[0])
for h,w,a,l,t in zip((26,25,24),W,(2111260,376496,69492),lists[1:]+[0],T):
 assert t==25*2**64*2**(h*w)//(32*((a-1)**w*2**128+(w+2)*l*2**(h*w)))
d=json.loads((here/'policy.json').read_text())
assert d['first']==numbers(rhs(q,'const FIRST: usize ='))[0]==20378
assert d['rows']==[[int(a),int(b)] for a,b in re.findall(r'^    \((\d+),(\d+)\),',q,re.M)]
assert sum(int(v) for v in re.findall(r'\(3, (\d+)\)',sf.split('def frontSpec')[1].split(']')[0]))==1536
print("Certified lengths",sizes,"query thresholds",T,"policy intervals",len(d['rows']))

# Reconstruct both polynomial offsets from the omitted opening frames.
widths=[464,256,256]
heights=[26,25,24]
frames=[tuple(map(int,pair)) for pair in re.findall(r'\((\d+), (\d+)\)',lean.split('def frames : Array (Nat × Nat) :=',1)[1].split(']',1)[0])]
regions=[tuple(map(int,v)) for v in re.findall(r'\((\d+), (\d+), (\d+)\)',lean.split('def regions : List (Nat × Nat × Nat) :=',1)[1].split(']',1)[0])]
assert len(frames)==3 and len(regions)==4
raw=packed=0
for i,(start,end,off) in enumerate(regions):
 assert start==raw and off==packed and end>=start
 packed+=end-start
 raw=end
 if i<3:
  length=W[i]*(widths[i]+32*heights[i])
  assert frames[i]==(end,length)
  raw+=length
assert raw==72360 and packed==14936
before_coeff=4*(4*16+8)
coeff_raw=regions[2][0]+before_coeff
coeff_front=regions[2][2]+before_coeff
assert coeff_raw==numbers(rhs(lean,'def coeffRawOff : Nat :='))[0]
assert coeff_front==numbers(rhs(lean,'def coeffFrontOff : Nat :='))[0]
assert coeff_front+16*260+8==regions[3][2]
print('Final polynomial offsets in raw and expanded front',coeff_raw,coeff_front)

# The prover and the Lean region verifier must map the same 1,664 block indices.
view=read('lean/Lvm6NodeBView.lean')
layout=read('prover/crates/r3core/src/layout.rs')
perm=numbers(layout.split('FORWARD: [u16; 1664] = [',1)[1].split(']',1)[0])
bits=int(rhs(view,'def forwardTable : Nat := '),16)
assert sorted(perm)==list(range(1664))
assert perm==[(bits>>(11*i))&2047 for i in range(1664)]
used=set()
for j in perm:
 for cp in (0,1):
  k=2*j+cp
  block=3600+k if k<112 else 3780+k-112 if k<172 else 4096+k-172
  assert block not in used
  used.add(block)
assert used==set(range(3600,3712))|set(range(3780,3840))|set(range(4096,7252))
assert numbers(rhs(lean,'def omittedBytes : Nat :='))[0]==84
assert numbers(rhs(lean,'def wireBytes : Nat :='))[0]==41*8+13*4==380
print("Checked both block maps, all 3328 targets and the first-level wire width")
