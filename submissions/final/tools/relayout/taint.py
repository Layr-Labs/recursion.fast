#!/usr/bin/env python3
"""taint.py PROG_NEW.txt ALIGN.json WMAP_NEW.bin OUT.json: the glue cells (blocks 96..) of the NEW program whose value
depends on a new row (no old row) or a re-pointed row (tools/progalign.py `rew`), by forward propagation over the
rows' operands. Writes {"new": [words], "rewired": [words], "downstream": [words]} (com words of those cells) for
classify2.py --taint: a tainted word that was carried in a pair or const page may no longer be equal across copies."""
import json, struct, sys
from array import array
prog, align, wmap, out = sys.argv[1:5]
A = json.load(open(align)); S, cn, n2o = A['S'], A['cn'], A['n2o']
rew = {j for _, j, _ in A['rew']}
b = open(wmap, 'rb').read(); nk, ne, na = struct.unpack_from('<3I', b, 0); v = array('I'); v.frombytes(b[12:12 + 4 * nk])
rows = []
for l in open(prog):
    if l[0] == 'R':
        a, _, c = l.rstrip('\n').split(' | '); w = a.split(' ', 3)
        if int(w[1]) >= 96:
            rows.append([int(x[2:]) for x in c.split()])
assert len(rows) == len(cn)
t_new, t_rew, t_down = set(), set(), set()
taint = set()
for j, ops in enumerate(rows):
    c = cn[j]
    src = 'new' if n2o[j] < 0 else 'rew' if j in rew else 'down' if any(x in taint for x in ops) else None
    if src is None or c < 0:
        continue
    taint.add(c)
    (t_new if src == 'new' else t_rew if src == 'rew' else t_down).add(c)
W = lambda s: sorted({v[c] for c in s if v[c] != 0xFFFFFFFF})
json.dump({'new': W(t_new), 'rewired': W(t_rew), 'downstream': W(t_down)}, open(out, 'w'))
print(f'glue rows {len(rows)}; tainted cells: new {len(t_new)}, rewired {len(t_rew)}, downstream {len(t_down)}; '
      f'asserts reading a tainted cell {sum(1 for j, ops in enumerate(rows) if cn[j] < 0 and any(x in taint for x in ops))}')
