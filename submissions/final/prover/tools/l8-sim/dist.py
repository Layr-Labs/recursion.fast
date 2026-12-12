# dist.py: Monte Carlo of the pruned multiproof per level of d1fe85b6's shape-B WHIR (heights 24/23/22, queries 36/22/17,
# wire leaves 200/512/496 B). Saves per-sample (unique leaves, siblings) arrays to sim/dist-L{i}.npz.
import os, sys
import numpy as np
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 12345)
S = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000
LEVELS = [(24, 36, 200), (23, 22, 512), (22, 17, 496)]
def nuniq(a):  # a sorted along axis 1
    return 1 + (np.diff(a, axis=1) != 0).sum(axis=1)
for i, (ht, t, wl) in enumerate(LEVELS):
    us, ss = [], []
    for c in range(0, S, 200_000):
        n = min(200_000, S - c)
        p = np.sort(rng.integers(0, 1 << ht, size=(n, t), dtype=np.int64), axis=1)
        u = nuniq(p); sib = np.zeros(n, dtype=np.int64); cur = p; nc = u
        for lvl in range(ht):
            par = cur >> 1; npar = nuniq(par)
            sib += 2 * npar - nc
            cur, nc = par, npar
        us.append(u); ss.append(sib)
    u = np.concatenate(us); s = np.concatenate(ss)
    np.savez(os.path.join(os.path.dirname(os.path.abspath(__file__)), f'dist-L{i}.npz'), u=u, s=s)
    b29 = u * wl + 29 * s; b228 = u * wl + (228 * s + 7) // 8
    print(f'L{i}: ht {ht} t {t} uniq mean {u.mean():.3f} sibs mean {s.mean():.2f} sd {s.std():.2f}; bytes29 mean {b29.mean():.1f} p50 {np.median(b29):.0f}; bytes228 mean {b228.mean():.1f}; saving mean {(b29-b228).mean():.1f}')
