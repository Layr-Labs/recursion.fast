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
assert front==numbers(rhs(r,'PB_COMPACT_SHORT_FRONT: usize ='))[0]==14048
assert cap==numbers(rhs(r,'PB_COMPACT_PAYLOAD: usize ='))[0]==47391
cuts=array(lean,'def cutsBC : List Nat :=')
assert cuts==array(r,'PB_COMPACT_CUTS: &[usize] =')==[0,171,428]
sizes=[front+cap-k for k in cuts]
assert max(sizes)<60*1024
needs=array(p,'def foldNeed : List ℕ :=')
lists=array(p,'theorem lists_eq : levels.map listOf =')
W=array(p,'def queries : List ℕ :=')
assert (needs,lists,W)==([6400,6398,5458],[1622,1962,1698],[23,18,14])
powR=r.split('pub const PB_POW: PbPow = PbPow {',1)[1]
T=array(p,'def queryT : List ℕ :=')
F=array(p,'def foldT : List ℕ :=')
assert T==array(powR,'query: [') and F==array(powR,'fold: [')
assert F==[25*2**64//(32*b) for b in needs]
assert numbers(rhs(p,'def batchT : ℕ :='))[0]==numbers(rhs(powR,'batch: '))[0]==25*2**64//(32*8*lists[0])
for h,w,a,l,t in zip((25,24,23),W,(1492891,266486,49137),lists[1:]+[0],T):
 assert t==25*2**64*2**(h*w)//(32*((a-1)**w*2**128+(w+2)*l*2**(h*w)))
d=json.loads((here/'policy.json').read_text())
assert d['first']==numbers(rhs(q,'const FIRST: usize ='))[0]==22720
assert d['rows']==[[int(a),int(b)] for a,b in re.findall(r'^    \((\d+),(\d+)\),',q,re.M)]
assert sum(int(v) for v in re.findall(r'\(3, (\d+)\)',sf.split('def frontSpec')[1].split(']')[0]))==1520
print("Certified lengths",sizes,"query thresholds",T,"policy intervals",len(d['rows']))
