#!/usr/bin/env python3
"""progalign.py BASE.txt NEW.txt OUT.json: align the glue rows of blocks 96.. of two ProgDump outputs.

Rows are matched in order (two-pointer walk). Two rows match when the op kind, result type and arity agree and every
operand agrees: a result cell of blocks 96.. must be the image of the old cell under the alignment built so far; a
stream input cell (K cell < 65536) may differ (the stream layout moved); any other cell must be equal. Op constants
may differ (reported). On a mismatch the walk looks for the shortest insertion (new rows) or deletion (old rows) after
which WIN consecutive rows match. Output: per old glue row its new row (or -1), per new row its old row (or -1), as
global row indices over blocks 96.. concatenated, and the K-cell map."""
import sys, json, collections
G0 = 96; WIN = 16; REW = 8; MAXGAP = 3000
def load(p):
    rows, st, blk = [], {}, {}
    for l in open(p):
        if l[0] == 'B':
            w = l.split(); k = int(w[1]); dims = l[l.index('['):l.index(']') + 1]; t = l[l.index(']') + 1:].split()
            blk[k] = dict(rows=int(t[0]), stK=int(t[1]), twK=int(t[2]))
        elif l[0] == 'R':
            a, b, c = l.rstrip('\n').split(' | '); w = a.split(' ', 3)
            if int(w[1]) >= G0:
                op = w[3]; kind = op.split()[0] + (':' + op.split()[1].strip('(') if 'e2' in op.split()[0] else '')
                rows.append((kind, b, tuple((x[0], int(x[2:])) for x in c.split()), op, int(w[1]), int(w[2])))
    return rows, blk
def cells(rows, st):
    out, c = [], st
    for r in rows:
        if r[0].endswith('assert0'): out.append(-1)
        else: out.append(c); c += 1      # every non-assert row of these blocks writes K (asserted below)
    return out, c
A, BA = load(sys.argv[1]); N, BN = load(sys.argv[2])
S = BA[G0]['stK']; assert S == BN[G0]['stK']
assert all(r[1] == 'K' for r in A + N)
ca, ea = cells(A, S); cn, en = cells(N, S)
assert ea == BA[98]['stK'] + BA[98]['twK'] and en == BN[98]['stK'] + BN[98]['twK'], (ea, en)
cmap = {}
def match(i, j, tent=None):
    """None: different kind/arity or a non-glue operand differs; else the number of glue operands whose old cell's
    image is not the new operand (0 = exact)."""
    a, n = A[i], N[j]
    if a[0] != n[0] or len(a[2]) != len(n[2]): return None
    bad = 0
    for (t1, x), (t2, y) in zip(a[2], n[2]):
        if t1 != t2: return None
        if x >= S or y >= S:
            m = cmap.get(x) if tent is None else tent.get(x, cmap.get(x))
            if m != y: bad += 1
        elif x != y and not (x < 65536 and y < 65536): return None
    return bad
def run_ok(i, j):
    """WIN rows from (i, j) pair up with at most REW rewired operands in all."""
    tent = {}; bad = 0
    for d in range(WIN):
        if i + d >= len(A) or j + d >= len(N): return (i + d >= len(A)) == (j + d >= len(N))
        m = match(i + d, j + d, tent)
        if m is None: return False
        bad += m
        if bad > REW: return False
        if ca[i + d] >= 0: tent[ca[i + d]] = cn[j + d]
    return True
o2n = [-1] * len(A); n2o = [-1] * len(N); ev = []; i = j = 0; constdiff = 0; streamdiff = collections.Counter(); rew = []
def take(i, j, m):
    global constdiff
    o2n[i] = j; n2o[j] = i
    if ca[i] >= 0: cmap[ca[i]] = cn[j]
    if m: rew.append((i, j, m))
    if A[i][3] != N[j][3]: constdiff += 1
    for (t, x), (_, y) in zip(A[i][2], N[j][2]):
        if x < 65536 and x != y: streamdiff[y - x] += 1
while i < len(A) and j < len(N):
    m = match(i, j)
    if m == 0: take(i, j, 0); i += 1; j += 1; continue
    for g in range(0, MAXGAP):
        if j + g < len(N) and run_ok(i, j + g):
            if g: ev.append(('ins', i, j, g, A[i][4], N[j][4], N[j][5]))
            j += g; break
        if g and i + g < len(A) and run_ok(i + g, j): ev.append(('del', i, j, g, A[i][4], N[j][4], A[i][5])); i += g; break
    else:
        for e in ev: print(e)
        sys.exit(f"no resync at old {i} new {j}: {A[i][:3]} / {N[j][:3]}")
    take(i, j, match(i, j)); i += 1; j += 1
if j < len(N): ev.append(('ins', i, j, len(N) - j, -1, N[j][4], N[j][5]))
if i < len(A): ev.append(('del', i, j, len(A) - i, A[i][4], -1, A[i][5]))
print("old rows", len(A), "new rows", len(N), "matched", sum(1 for x in o2n if x >= 0), "const-only op differences", constdiff)
print("rewired rows (matched, some glue operand re-pointed):", len(rew), rew[:12])
print("stream operand shifts (new - old):", sorted(streamdiff.items()))
for e in ev: print("  %s at old row %d / new row %d: %d rows (old blk %d, new blk %d, row-in-blk %d)" % e)
ins_rows = [j for j in range(len(N)) if n2o[j] < 0]
print("new rows unmatched", len(ins_rows), "of them writers", sum(1 for j in ins_rows if cn[j] >= 0), "kinds", collections.Counter(N[j][0] for j in ins_rows).most_common())
print("old rows unmatched", sum(1 for x in o2n if x < 0))
json.dump(dict(rew=rew, S=S, o2n=o2n, n2o=n2o, ca=ca, cn=cn, blkA={k: v for k, v in BA.items() if k >= G0}, blkN={k: v for k, v in BN.items() if k >= G0}), open(sys.argv[3], "w"))
