"""Check decisions in both compact-opening tables against the H19 model."""
import ast,re,struct
from pathlib import Path
import occupancy as occ
import opening_policy as op
root=Path(__file__).resolve().parents[1]
lens,regular=occ.policy(root)
goals=op.fit([73084-14767])
shift=73626-73084
goals=[[(r+shift,v) for r,v in t] for t in goals]
src=op.RUST.read_text()
for i,expected in enumerate(goals):
    values=src.split(f'const B{i}:')[1].split('= &[')[1].split('];')[0]
    assert ast.literal_eval('['+values+']')==expected
assert '(table[k-1].1, [6, 30, 75][i])' in src
print('All strict target tables match the model.',[len(t) for t in goals])
for tier in ('v4','v4p','v2'):
    data=(root/'prover'/f'prover-{tier}.s').read_text()
    literals=[ast.literal_eval('b'+m[2])+(b'\0' if m[1]=='asciz' else b'') for m in re.finditer(r'^\s*\.(ascii|asciz)\s+(".*")$',data,re.M) if len(m[2])>=16]
    for i,table in enumerate(goals):
        packed=b''.join(struct.pack('<QQ',*row) for row in table)
        assert any(packed in item for item in literals) or (i==0 and '$25329' in data), (tier,i)
    print(tier, 'strict thresholds agree.')
