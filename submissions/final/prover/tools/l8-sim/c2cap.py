# c2cap.py FIT VAL: C2 full's payload cap under the P-neutral rule (expected step-16 grind hashes <= L8's) and its
# DP opening tables; also the S-optimal cap at r = 10 / 14.7 / 20 ms per Mi. FIT = l9r/sim/s1.txt (pol2 IDX layout),
# VAL = val.txt (sim2 400000 777 val.txt 24:36 23:22 22:16 22:17: indices 0..3).
import sys, math, bisect, collections
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from pol2 import dist, dp, F, mean, Mi
import pol2
FIT, VAL = sys.argv[1], sys.argv[2]
FRONT = {'L8': 17641}
for a in sys.argv[3:]:
    k, v = a.split('='); FRONT[k] = int(v)
def vdist(level_idx, wl):
    c = collections.Counter()
    for line in open(VAL):
        i, u, s = map(int, line.split())
        if i == level_idx: c[u * wl + (228 * s + 7) // 8] += 1
    n = sum(c.values()); xs = sorted(c); ps = [c[x] / n for x in xs]; cum = []; t = 0
    for p in ps: t += p; cum.append(t)
    return (xs, ps, cum)
def one(gf, gO, gb):  # one-shot grinds of the WHIR part: fold 5 rounds per level, OOD per level, batch
    return sum(5 * 2 ** g for g in gf) + sum(2 ** g for g in gO) + 2 ** gb
D8 = [dist(FIT, 0, 36), dist(FIT, 1, 22), dist(FIT, 2, 17)]
c8 = [2**22, 2**20, 2**16]
E8 = dp(D8, 64232, c8)[0]; ONE8 = one([10, 10, 10], [18, 20, 19], 18); BASE = E8 + ONE8
print(f'L8: cap 64232 E_query {E8/Mi:.4f} Mi one-shot {ONE8/Mi:.4f} Mi total {BASE/Mi:.4f} Mi; means {[round(mean(d),1) for d in D8]}')
D2 = [D8[0], D8[1], dist(FIT, 2, 16)]
c2 = [2**21, 2**20, 2**20]; ONE2 = one([10, 10, 12], [20, 20, 21], 19)
print(f'C2: one-shot {ONE2/Mi:.4f} Mi; L2-16 mean {mean(D2[2]):.1f} (L2-17 {mean(D8[2]):.1f})')
def tot(C): return dp(D2, C, c2)[0] + ONE2
lo, hi = 62000, 65000
assert tot(hi) <= BASE
while hi - lo > 8:
    mid = (lo + hi) // 16 * 8
    if tot(mid) <= BASE: hi = mid
    else: lo = mid
Cn = hi
print(f'C2 least cap (multiple of 8) with total <= L8: {Cn}: E_query {dp(D2, Cn, c2)[0]/Mi:.4f} total {tot(Cn)/Mi:.4f} Mi; cap-8 total {tot(Cn-8)/Mi:.4f}')
for C in range(Cn - 40, Cn + 48, 8): print(f'   C {C}: total {tot(C)/Mi:.4f} Mi')
P0 = 8.087
for name, F0 in FRONT.items():
    if name == 'L8': continue
    S8 = P0 * (17641 + 64232)
    for r in (10.0, 14.7, 20.0):
        best = None
        for C in range(Cn - 800, Cn + 1601, 8):
            dPs = r / 1000 * (tot(C) - BASE) / Mi; Sv = (P0 + dPs) * (F0 + C)
            if best is None or Sv < best[0]: best = (Sv, C, dPs)
        Sn = P0 * (F0 + Cn)
        print(f'{name} front {F0}: r {r}: S-opt cap {best[1]} |pi| {F0+best[1]} dP {1000*best[2]:+.1f} ms dS vs L8 {100*(best[0]/S8-1):+.3f}% '
              f'(P-neutral cap {Cn}: |pi| {F0+Cn} dS {100*(Sn/S8-1):+.3f}%)')
# tables at Cn (as tools/l8-sim/tables.py), evaluated on VAL
pass
from tables import build, policy_eval
best, T0, runs, T1 = build(D2, Cn, c2)
Dv = [vdist(0, 200), vdist(1, 512), vdist(2, 496)]
print(f'tables at C {Cn}: dp-fit {best/Mi:.4f} Mi T0 {T0} runs {len(runs)}')
for D, tag in [(D2, 'fit'), (Dv, 'val')]:
    e, pf = policy_eval(D, Cn, T0, T1, (256, 4096, 1_000_000), c2)
    print(f'   {tag}: E_query {e/Mi:.4f} Mi (+one-shot {ONE2/Mi:.4f} = {(e+ONE2)/Mi:.4f} vs L8 {BASE/Mi:.4f}) pfail {pf:.1e}')
with open('table-c2.rs', 'w') as f:
    f.write(f'// c2cap.py from {FIT}: C {Cn}, prices 2^{[int(math.log2(x)) for x in c2]}\n')
    f.write(f'const T0_C2: usize = {T0};\n')
    f.write('const L1_T_C2: &[(usize, usize)] = &[' + ', '.join(f'({a}, {b})' for a, b in runs) + '];\n')
