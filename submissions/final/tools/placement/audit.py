"""Match both compiled row descriptions and both public correction tables to the circuit."""
from pathlib import Path
import array, json, re, sys
from verify import verify
here=Path(__file__).resolve().parent
entry=Path(sys.argv[1])
def load(f):return (entry/f).read_text()
p=here/'c35-228.json'
maps=verify(p)
runs=json.loads(p.read_text())['runs']
lean=re.search(r'let runs := "([^"]+)"',load('lean/Lvm6NodeBView.lean'))[1]
assert runs==[list(map(int,x.split())) for x in lean.split(',')]
rs=load('prover-src/crates/r3core/src/layout.rs').split('pub const RESULT_RUNS:')[1].split('= [')[1].split('];')[0]
assert runs==[list(map(int,t)) for t in re.findall(r'\((\d+), (\d+), (\d+)\)',rs)]
for row in (here/'c35-reads.txt').read_text().splitlines():
 off,count=map(int,row.split())
 if count>=32:
  for m in maps:
   k=off//64*4
   assert m[k]>=0 and m[k]%64==0
   assert m[k:k+4]==[m[k]+16*d for d in range(4)]
t=load('lean/CompactBVerify.lean')
v=[int(x) for block in re.findall(r'offsetBlock "([0-9 ]+)"',t) for x in block.split()]
rs=load('prover-src/crates/fs6/src/fixed.rs').split('const DELTA:')[1].split('= [')[1].split('];')[0]
assert len(v)==2146 and v==[int(x,16) for x in re.findall('0x[0-9a-f]+',rs)]
assert v==list(array.array('Q',(here/'two-blocks.bin').read_bytes()))
print('Both forward maps, all 64-word lookup covers and both 2,146-word correction tables agree.')
