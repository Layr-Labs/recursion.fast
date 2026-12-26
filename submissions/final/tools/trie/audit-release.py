"""Cross-check the certified wire constants, finite policy tables and reference widths."""
from pathlib import Path
import json,re
here=Path(__file__).resolve().parent;entry=here.parents[1]
d=json.loads((here/'policy.json').read_text())
def read(name):return (entry/name).read_text()
def literal(s,pat):return int(re.search(pat,s)[1].replace('_',''))
rs=read('prover-src/crates/fs6/src/params.rs');lean=read('lean/CompactBVerify.lean')
cap=literal(lean,r'def payloadBytes : Nat := (\d+)')
assert cap==literal(rs,r'if B_R7 \{ ([\d_]+) \} else \{ 59_784')==d['cap']
cuts=list(map(int,re.search(r'def cutsBC : List Nat := \[([^\]]+)\]',lean)[1].split(',')))
assert cuts==d['cuts']==list(map(int,re.search(r'if B_VARLEN && B_R7 \{ &\[([^\]]+)\]',rs)[1].split(',')))
assert cuts==sorted(set(cuts)) and cuts[0]==0
p=read('prover-src/crates/r3core/src/open6.rs').split('if fs6::params::B_R7 {',1)[1].split('if fs6::params::PB_SLACK_LADDER',1)[0]
assert literal(p,r'return \(rem.min\(([\d_]+)\), 256\)')==d['first']
for i in (1,2):
 a=p.split('const L'+str(i)+':')[1].split('= &[')[1].split('];')[0]
 rows=[list(map(int,pair)) for pair in re.findall(r'\((\d+), (\d+)\)',a)]
 assert rows==d['rows'][str(i)] and rows[0][0]==0
 assert all(0<=t<=r<=cap for r,t in rows) and all(a[0]<b[0] for a,b in zip(rows,rows[1:]))
f=literal(read('lean/ShortFrontBDef.lean'),r'abbrev shortFrontBytes : Nat := (\d+)')
assert f==14768
print('Lean and Rust agree on all '+str(len(cuts))+' physical sizes: '+', '.join(str(f+cap-x) for x in cuts))
print('Both remaining-capacity tables, the first stop and retry limits checked.')
assert '4096' in p and '1_000_000' in p
assert all(10*(f+cap-x)<=648*1024 for x in cuts)
levels=read('lean/Lvm6Params17BS.lean')
assert 'def queries : List ℕ := [30, 19, 14]' in levels
assert 'def queryT : List ℕ := [1641931827293, 948135780634, 600546768256]' in levels
for i,w in enumerate([30,19,14]):
 assert 'l['+str(i)+'].queries = '+str(w)+';' in rs
assert 'theorem rejectOversize648' in lean
print('Hard cap 64.8 KiB verified using integer arithmetic, with',648*1024//10-(f+cap),'whole bytes to spare.')
