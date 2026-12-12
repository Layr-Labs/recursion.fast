# policy.py: expected query-PoW cost (hashes) of shape-B opening policies at d1fe85b6's levels, from sim samples.
#  cascade(C, res, tries): d1fe85b6's compact_level_budget (first passing nonce under rem-reserve among `tries`, else the
#     smallest; final level: draw until it fits), exact expectation over the empirical distributions (enumerated).
#  dp(C): the optimal threshold policy (081de799's form): accept s at level i iff it minimises expected remaining cost.
import sys, bisect, math
from collections import Counter
WL = [200, 512, 496]
def load(path, l228):
    d = [Counter(), Counter(), Counter()]
    for line in open(path):
        i, u, s = map(int, line.split())
        d[i][u * WL[i] + ((228 * s + 7) // 8 if l228 else 29 * s)] += 1
    out = []
    for c in d:
        n = sum(c.values()); xs = sorted(c); ps = [c[x] / n for x in xs]
        cum = []; t = 0
        for p in ps: t += p; cum.append(t)
        out.append((xs, ps, cum))
    return out
def F(dist, r):  # P(s <= r)
    xs, ps, cum = dist; k = bisect.bisect_right(xs, r); return cum[k - 1] if k else 0.0
def V2(dist, r, c2):
    p = F(dist, r); return c2 / p if p > 0 else math.inf
def cascade(D, C, res, tries, c):
    # level 0 and 1: try `tries` passing nonces; first with s <= target, else min. Expected cost per level =
    # c * E[#tries]; the accepted s distribution computed exactly by enumeration of (k-th try outcomes).
    def level(dist, target, k, ci):
        xs, ps, cum = dist
        p = F(dist, target)
        # accepted-size distribution: with prob 1-(1-p)^k it is a draw conditioned on <= target; else min of k draws > target
        accept = {}
        for x, q in zip(xs, ps):
            if x <= target: accept[x] = accept.get(x, 0) + q * (1 - (1 - p) ** k) / p if p > 0 else 0
        # min of k iid draws conditioned all > target: P(min > y) = ((1-F(y))/(1-p))^k for y >= target
        if p < 1:
            prev = 1.0
            for x, q in zip(xs, ps):
                if x <= target: continue
                Fx = F(dist, x); tail = ((1 - Fx) / (1 - p)) ** k
                accept[x] = accept.get(x, 0) + (1 - p) ** k * (prev - tail); prev = tail
        et = sum((1 - p) ** j for j in range(k))  # E[#tries] = sum_{j<k} P(first j all fail)
        return accept, ci * et
    a0, e0 = level(D[0], C - res[0], tries[0], c[0])
    total = e0; e1t = 0; e2t = 0; pfail = 0
    cache = {}
    for s0, q0 in a0.items():
        r1 = C - s0
        if r1 not in cache:
            a1, e1 = level(D[1], r1 - res[1], tries[1], c[1])
            e2 = 0; pf = 0
            for s1, q1 in a1.items():
                r2 = r1 - s1; p2 = F(D[2], r2)
                if p2 <= 0: pf += q1; continue
                e2 += q1 * c[2] / p2
                pf += q1 * (1 - p2) ** 100_000
            cache[r1] = (e1, e2, pf)
        e1, e2, pf = cache[r1]
        e1t += q0 * e1; e2t += q0 * e2; pfail += q0 * pf
    return e0 + e1t + e2t, (e0, e1t, e2t), pfail
def dp(D, C, c, grid=1):
    # V1(r) = min_T (c1 + sum_{s<=T} f1(s) V2(r-s)) / F1(T); V0(C) likewise with V1.
    xs1, ps1, _ = D[1]
    V1c = {}
    def V1(r):
        if r in V1c: return V1c[r]
        best = math.inf; bestT = None; num = c[1]; den = 0.0
        for x, p in zip(xs1, ps1):
            if x > r: break
            v = V2(D[2], r - x, c[2])
            if v == math.inf: break
            num += p * v; den += p
            val = num / den
            if val < best: best, bestT = val, x
        V1c[r] = (best, bestT); return V1c[r]
    xs0, ps0, _ = D[0]
    best = math.inf; bestT = None; num = c[0]; den = 0.0
    for x, p in zip(xs0, ps0):
        v = V1(C - x)[0]
        if v == math.inf: break
        num += p * v; den += p
        val = num / den
        if val < best: best, bestT = val, x
    return best, bestT, V1
if __name__ == '__main__':
    S = sys.argv[1]
    c = [2 ** 22, 2 ** 22, 2 ** 18]
    D29 = load(S, False); D228 = load(S, True)
    base, parts, pf = cascade(D29, 65280, (39097, 16581), (3, 3), c)
    print(f'baseline d1fe cascade C 65280: E {base/2**20:.2f} Mi-hashes parts {[round(x/2**20,2) for x in parts]} pfail {pf:.2e}')
    for C in range(65280, 64000, -64):
        e, _, _ = dp(D29, C, c); print(f'  dp29 C {C}: E {e/2**20:.2f} Mi')
        if e > base * 1.6: break
