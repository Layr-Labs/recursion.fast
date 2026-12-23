"""gen.py ROW0 BAR BETA LAM [OUT.rs]: fit the coupled search (dp.py), simulate the exact table rule the prover runs
(constant thresholds per level, recall of the shortest draw, caps 8/32/32) and write the Rust tables."""
import sys, random, bisect, os
from itertools import accumulate
# BUDGET (env, millions of nonce candidates): the three trees' shared budget; once a redraw would pass it, a tree keeps
# its best draw and later trees take their first passing draw (the prover's nonce limit). Unset: no budget.
BUDGET_M = float(os.environ['BUDGET']) if os.environ.get('BUDGET') else None
out = sys.argv[5] if len(sys.argv) > 5 else None
LAM = float(sys.argv[4])
sys.argv = sys.argv[:4]
import dp
V0, T0, T1, T2, v2 = dp.run(LAM)
x0, x1, x2 = dp.D[0][0], dp.D[1][0], dp.D[2][0]
B = dp.BAR - dp.FRONT
f = lambda xs, i: xs[i] if i is not None and i >= 0 else xs[0] - 1     # "never stop early": below the support
t0 = f(x0, T0[1])
# level 1: dense over used = s0
L1_BASE = x0[0]; L1 = []
for s in range(x0[0], x0[-1] + 1):
    k = x0[max(0, bisect.bisect_right(x0, s) - 1)]
    L1.append(f(x1, T1[k][1]))
# level 2: dense over r = B - used
L2_BASE = x2[0] - 1; L2 = []
for r in range(L2_BASE, x2[-1] + 1):
    L2.append(f(x2, T2[v2(r)][1]))
def l1(used): return L1[min(max(used - L1_BASE, 0), len(L1) - 1)]
def l2(used):
    r = B - used
    return L2[min(max(r - L2_BASE, 0), len(L2) - 1)]
def sim(n=400000, seed=11):
    rng = random.Random(seed)
    cum = [list(accumulate(p)) for _, p in dp.D]
    def draw(i): return dp.D[i][0][min(bisect.bisect_left(cum[i], rng.random()), len(cum[i]) - 1)]
    rc = random.Random(seed ^ 0x5EED)       # per-draw candidate costs (geometric gaps), only with a budget
    def level(i, thr, room=None):
        best = None; k = 0; c = 0.0
        while True:
            if room is not None:
                g = rc.expovariate(1 / dp.U[i])
                if best is not None and c + g > room: return best, k, max(room, 0.0)
                c += g
            k += 1; d = draw(i); best = d if best is None or d < best else best
            if d <= thr or k >= dp.K[i]: return best, k, c
    tot = []; tt = 0.0; ok = 0; kk = [0, 0, 0]; mx = 0.0; cands = []
    for _ in range(n):
        if BUDGET_M is None:
            s0, k0, _ = level(0, t0); s1, k1, _ = level(1, l1(s0)); s2, k2, _ = level(2, l2(s0 + s1))
            tr = k0 * dp.U[0] + k1 * dp.U[1] + k2 * dp.U[2]
        else:
            s0, k0, c0 = level(0, t0, BUDGET_M); s1, k1, c1 = level(1, l1(s0), BUDGET_M - c0)
            s2, k2, c2 = level(2, l2(s0 + s1), BUDGET_M - c0 - c1); tr = c0 + c1 + c2; cands.append(tr)
        t = dp.FRONT + s0 + s1 + s2; tot.append(t); tt += tr; mx = max(mx, tr)
        ok += t <= dp.BAR; kk[0] += k0; kk[1] += k1; kk[2] += k2
    tot.sort()
    if cands:
        cands.sort(); print(f'budget {BUDGET_M:g} M: candidates q50 {cands[n // 2]:.1f} q99 {cands[int(.99 * n)]:.1f} q999 {cands[int(.999 * n)]:.1f} max {cands[-1]:.1f} M')
    return dict(mean=sum(tot) / n, trials=tt / n, p=ok / n, q50=tot[n // 2], q90=tot[int(.9 * n)], q99=tot[int(.99 * n)], q999=tot[int(.999 * n)], max=tot[-1],
                draws=[k / n for k in kk], worst_draw_trials=sum(dp.K[i] * dp.U[i] for i in range(3)))
s = sim()
print(f'row {dp.row0} bar {dp.BAR} beta {dp.BETA} lam {LAM}: t0 {t0}, xi1 {max(L1)}, xi2 {max(L2)}')
print('table rule:', {k: (round(v, 4) if isinstance(v, float) else v) for k, v in s.items()})
if out:
    with open(out, 'w') as fh:
        fh.write(f'''//! The coupled opening search of shape B's three terminal trees (generated: `tools/search/gen.py {dp.row0} {dp.BAR} {dp.BETA} {LAM}`).
//! A level stops at the first passing draw whose opening is at most its stopping size and otherwise keeps the shortest
//! of its draws (caps {" / ".join(map(str, dp.K))}). Level 0's stopping size is a constant; level 1's is a table of the payload bytes
//! already used (level 0's opening); level 2's a table of the bytes left under the payload target. The tables are the
//! first-draw thresholds of the exact optimal-stopping recursion on sampled opening sizes (10^6 position sets a
//! tree), at a price of {dp.BETA} bytes per million nonce candidates and a penalty of {LAM} bytes above the target.
//! Model at these tables: mean {s['mean']:.1f} B, {s['trials']:.2f} M candidates, P(|pi| <= {dp.BAR}) = {s['p']:.4f}, largest {s['max']} B.
//! The verifier accepts any passing nonce: the tables only choose among valid proofs.

/// The level-0 wire row the tables were fitted for.
pub const ROW0: usize = {dp.row0};
/// Target of the compact proof length (front + payload) and of the payload alone.
pub const TARGET: usize = {dp.BAR};
pub const PAYLOAD_TARGET: usize = {B};
/// Passing draws considered per level at most.
pub const TRIES: [usize; 3] = [{dp.K[0]}, {dp.K[1]}, {dp.K[2]}];
/// Nonce candidates the three trees share (`BUDGET`): past it a tree keeps its best draw and later trees take their
/// first passing draw. Counted in nonce indices, identically by the local search and the service's windows.
pub const BUDGET: u64 = {f"{int(BUDGET_M * 1e6)}" if BUDGET_M is not None else "u64::MAX"};
/// Level 0's stopping size.
pub const L0_STOP: usize = {t0};
/// Level 1's stopping size by `used - L1_BASE` (clamped): `used` is the payload so far.
pub const L1_BASE: usize = {L1_BASE};
pub static L1_STOP: [u16; {len(L1)}] = {L1};
/// Level 2's stopping size by `PAYLOAD_TARGET - used - L2_BASE` (clamped).
pub const L2_BASE: usize = {L2_BASE};
pub static L2_STOP: [u16; {len(L2)}] = {L2};

/// The stopping size of `tree` when `used` payload bytes are written.
pub fn stop(tree: usize, used: usize) -> usize {{
    match tree {{
        0 => L0_STOP,
        1 => usize::from(L1_STOP[used.saturating_sub(L1_BASE).min(L1_STOP.len() - 1)]),
        _ => usize::from(L2_STOP[PAYLOAD_TARGET.saturating_sub(used).saturating_sub(L2_BASE).min(L2_STOP.len() - 1)]),
    }}
}}
''')
    print('wrote', out)
