# pol2.py: generalized shape-B payload policies (cascade, DP) over sim2 samples. Sizes as fs6 compact_batch_bytes.
# L9: copied from the l9 research sims (pol2: generalized policies over sim2 samples; wit2: witnesses at a given fold grind).
import bisect, math, collections
WL = {0: 200, 1: 512, 2: 496}
IDX = {(0,37):9,(0,36):0,(1,22):1,(2,17):2,(2,16):3,(2,15):4,(1,21):5,(0,35):6,(2,18):7,(1,23):8}
_raw = {}
def raw(path):
    if path not in _raw:
        d = collections.defaultdict(collections.Counter)
        for line in open(path):
            i, u, s = map(int, line.split()); d[i][(u, s)] += 1
        _raw[path] = d
    return _raw[path]
def dist(path, level, q, bits=228, wl=None):
    c = raw(path)[IDX[(level, q)]]; wl = WL[level] if wl is None else wl
    b = collections.Counter()
    for (u, s), k in c.items():
        b[u * wl + ((bits * s + 7) // 8 if bits != 232 else 29 * s)] += k
    n = sum(b.values()); xs = sorted(b); ps = [b[x] / n for x in xs]
    cum = []; t = 0
    for p in ps: t += p; cum.append(t)
    return (xs, ps, cum)
def mean(D): return sum(x * p for x, p in zip(D[0], D[1]))
def F(D, r):
    xs, ps, cum = D; k = bisect.bisect_right(xs, r); return cum[k - 1] if k else 0.0
def dp(D, C, c):
    """optimal stopping: V0(C) with L0, L1 thresholds; L2 draws until fit. returns E hashes, T0, V1."""
    xs1, ps1, _ = D[1]; V1c = {}
    def V2(r): p = F(D[2], r); return c[2] / p if p > 0 else math.inf
    def V1(r):
        if r in V1c: return V1c[r]
        best = math.inf; bestT = None; num = c[1]; den = 0.0
        for x, p in zip(xs1, ps1):
            if x > r: break
            v = V2(r - x)
            if v == math.inf: break
            num += p * v; den += p; val = num / den
            if val < best: best, bestT = val, x
        V1c[r] = (best, bestT); return V1c[r]
    xs0, ps0, _ = D[0]; best = math.inf; bestT = None; num = c[0]; den = 0.0
    for x, p in zip(xs0, ps0):
        v = V1(C - x)[0]
        if v == math.inf: break
        num += p * v; den += p; val = num / den
        if val < best: best, bestT = val, x
    return best, bestT, V1
def cascade(D, C, res, tries, c, last_tries=100000):
    def level(dist, target, k, ci):
        xs, ps, cum = dist; p = F(dist, target); accept = {}
        for x, q in zip(xs, ps):
            if x <= target and p > 0: accept[x] = accept.get(x, 0) + q * (1 - (1 - p) ** k) / p
        if p < 1:
            prev = 1.0
            for x, q in zip(xs, ps):
                if x <= target: continue
                tail = ((1 - F(dist, x)) / (1 - p)) ** k
                accept[x] = accept.get(x, 0) + (1 - p) ** k * (prev - tail); prev = tail
        return accept, ci * sum((1 - p) ** j for j in range(k))
    a0, e0 = level(D[0], C - res[0], tries[0], c[0]); tot = e0; cache = {}; pf = 0
    for s0, q0 in a0.items():
        r1 = C - s0
        if r1 not in cache:
            a1, e1 = level(D[1], r1 - res[1], tries[1], c[1]); e2 = 0; f = 0
            for s1, q1 in a1.items():
                p2 = F(D[2], r1 - s1)
                if p2 <= 0: f += q1; continue
                e2 += q1 * c[2] / p2; f += q1 * (1 - p2) ** last_tries
            cache[r1] = (e1, e2, f)
        e1, e2, f = cache[r1]; tot += q0 * (e1 + e2); pf += q0 * f
    return tot, pf
Mi = 2 ** 20
