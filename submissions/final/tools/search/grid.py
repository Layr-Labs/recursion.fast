"""grid.py ROW0 BAR BETA LAM K0,K1,K2 BUD1,BUD2,... : gen.py's exact table rule (constant stopping size per tree, recall of
the shortest draw, caps K) simulated with per-draw candidate costs (geometric gaps of mean U) under each shared budget
(millions of nonce candidates; 0 = none). One line per budget: mean bytes, P(<= BAR), candidates q50/q99/q999/max."""
import sys, random, bisect
from itertools import accumulate
K = [int(x) for x in sys.argv[5].split(',')]
BUDS = [float(x) for x in sys.argv[6].split(',')]
LAM = float(sys.argv[4])
sys.argv = sys.argv[:4]
import dp
dp.K[:] = K
V0, T0, T1, T2, v2 = dp.run(LAM)
x0, x1, x2 = dp.D[0][0], dp.D[1][0], dp.D[2][0]
B = dp.BAR - dp.FRONT
f = lambda xs, i: xs[i] if i is not None and i >= 0 else xs[0] - 1
t0 = f(x0, T0[1])
L1_BASE = x0[0]; L1 = []
for s in range(x0[0], x0[-1] + 1):
    k = x0[max(0, bisect.bisect_right(x0, s) - 1)]
    L1.append(f(x1, T1[k][1]))
L2_BASE = x2[0] - 1; L2 = []
for r in range(L2_BASE, x2[-1] + 1):
    L2.append(f(x2, T2[v2(r)][1]))
def l1(used): return L1[min(max(used - L1_BASE, 0), len(L1) - 1)]
def l2(used):
    r = B - used
    return L2[min(max(r - L2_BASE, 0), len(L2) - 1)]
cum = [list(accumulate(p)) for _, p in dp.D]
def sim(bud, n=300000, seed=11):
    rng = random.Random(seed); rc = random.Random(seed ^ 0x5EED)
    def draw(i): return dp.D[i][0][min(bisect.bisect_left(cum[i], rng.random()), len(cum[i]) - 1)]
    def level(i, thr, room):
        best = None; k = 0; c = 0.0
        while True:
            g = rc.expovariate(1 / dp.U[i])
            if room is not None and best is not None and c + g > room: return best, max(room, 0.0)
            c += g; k += 1; d = draw(i); best = d if best is None or d < best else best
            if d <= thr or k >= K[i]: return best, c
    tot = []; cands = []
    for _ in range(n):
        R = bud if bud > 0 else None
        s0, c0 = level(0, t0, R)
        s1, c1 = level(1, l1(s0), None if R is None else R - c0)
        s2, c2 = level(2, l2(s0 + s1), None if R is None else R - c0 - c1)
        tot.append(dp.FRONT + s0 + s1 + s2); cands.append(c0 + c1 + c2)
    p = sum(t <= dp.BAR for t in tot) / n; m = sum(tot) / n; mc = sum(cands) / n
    tot.sort(); cands.sort()
    q = lambda a, x: a[min(int(x * n), n - 1)]
    over = {x: sum(c > x for c in cands) / n for x in (180, 200, 220)}
    return m, p, mc, q(cands, .5), q(cands, .99), q(cands, .999), cands[-1], q(tot, .5), q(tot, .99), tot[-1], over
for bud in BUDS:
    m, p, mc, c50, c99, c999, cmax, b50, b99, bmax, over = sim(bud)
    print(f"K={','.join(map(str, K))} bar {dp.BAR} beta {dp.BETA:g} lam {LAM:g} budget {bud:g}M | mean {m:.1f} B P {p:.4f} q50 {b50} q99 {b99} max {bmax}"
          f" | cand mean {mc:.1f} q50 {c50:.0f} q99 {c99:.0f} q999 {c999:.0f} max {cmax:.0f} M | t0 {t0}"
          f" | P(cand>180/200/220M) {over[180]:.5f} {over[200]:.5f} {over[220]:.5f}", flush=True)
