# wit2.py: witness search (as tmp/l8/sim/witness.py) at a given fold grind; least admissible Aend per level.
# L9: copied from the l9 research sims (pol2: generalized policies over sim2 samples; wit2: witnesses at a given fold grind).
import sys, math
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from whir import *
MMAX = int(__import__("os").environ.get("MMAX", "64"))
def part1(n, d, A, m, D):
    M = bigM(d, A, m, D)
    return 1 <= M and n * sixSum(m, 1, D + 1, min(sub(m, 1), M)) < sixSum(sub(m * A, D), d, D + 1, M)
def findB(k, R, kk, Aend, j, m, D, budget):
    n = roundN(k, R); d = roundD(k, kk); A = roundA(kk, Aend, j)
    lo = max(d + 2, math.isqrt(n * (d + 1)) + 1)
    for gap in [2 ** e for e in range(0, 22)]:
        B = A - gap
        if B < lo: break
        if foldRoundOK(k, R, kk, Aend, j, m, D, B, budget): return B
    # finer: bisect-ish scan between lo and A
    return None
def witness(k, R, kk, Aend, j, budget, mmax=MMAX):
    n = roundN(k, R); d = roundD(k, kk); A = roundA(kk, Aend, j)
    if not n * d < sub(A, 1) ** 2: return None
    Ds = sorted(set([int(1.05 ** e) for e in range(0, 420)]))
    for m in range(1, mmax + 1):
        hits = [D for D in Ds if part1(n, d, A, m, D)]
        for D in hits[:: max(1, len(hits) // 12)] + hits[-3:]:
            B = findB(k, R, kk, Aend, j, m, D, budget)
            if B is not None: return (m, D, B)
    return None
def levelWit(k, R, kk, Aend, budget):
    ws = []
    for j in range(1, kk + 1):
        w = witness(k, R, kk, Aend, j, budget)
        if w is None: return None
        ws.append(w)
    return ws
def least_aend(k, R, kk, hi, g):
    budget = foldBudget(g)
    assert levelWit(k, R, kk, hi, budget) is not None, 'hi not admissible'
    lo = math.isqrt(roundN(k, R) * roundD(k, kk))
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if levelWit(k, R, kk, mid, budget) is not None: hi = mid
        else: lo = mid
    return hi
if __name__ == '__main__':
    i = int(sys.argv[1]); gs = [int(x) for x in sys.argv[2:]]
    LV = [(18, 6, 5, 2149686), (13, 10, 5, 277432), (8, 14, 5, 43251)]
    k, R, kk, A = LV[i]
    for g in gs:
        la = least_aend(k, R, kk, A, g)
        lv = (k, R, kk, la, [])
        print(f'L{i} gfold {g}: least Aend {la} list {listOf(lv)} johnson {math.isqrt(roundN(k,R)*roundD(k,kk))} wit {levelWit(k,R,kk,la,foldBudget(g))[0]}', flush=True)
