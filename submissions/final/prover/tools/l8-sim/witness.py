# witness.py: search (m, D, B) witnesses for foldRoundOK (transcribed from Lvm6Params17B) and the least admissible Aend.
import os, sys, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from whir import *
BUDGET = foldBudget(10)
def part1(n, d, A, m, D):
    M = bigM(d, A, m, D)
    return 1 <= M and n * sixSum(m, 1, D + 1, min(sub(m, 1), M)) < sixSum(sub(m * A, D), d, D + 1, M)
def findB(k, R, kk, Aend, j, m, D):
    n = roundN(k, R); d = roundD(k, kk); A = roundA(kk, Aend, j)
    lo = max(d + 2, math.isqrt(n * (d + 1)) + 1)
    # try B from near A downwards on a coarse geometric grid, then accept the first that passes the full check
    for gap in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144]:
        B = A - gap
        if B < lo: break
        if foldRoundOK(k, R, kk, Aend, j, m, D, B, BUDGET): return B
    return None
def witness(k, R, kk, Aend, j, mmax=64):
    n = roundN(k, R); d = roundD(k, kk); A = roundA(kk, Aend, j)
    if not n * d < sub(A, 1) ** 2: return None
    for m in range(1, mmax + 1):
        # part1 holds on an interval of D (empirically); scan a geometric grid then refine linearly near hits
        Ds = sorted(set([int(1.05 ** e) for e in range(0, 260)]))
        hits = [D for D in Ds if part1(n, d, A, m, D)]
        for D in hits[:: max(1, len(hits) // 12)] + hits[-3:]:
            B = findB(k, R, kk, Aend, j, m, D)
            if B is not None: return (m, D, B)
    return None
def levelWit(k, R, kk, Aend):
    ws = []
    for j in range(1, kk + 1):
        w = witness(k, R, kk, Aend, j)
        if w is None: return None
        ws.append(w)
    return ws
if __name__ == '__main__':
    for i, lv in enumerate(D1FE['levels']):
        k, R, kk, Aend, ws0 = lv
        ws = levelWit(k, R, kk, Aend)
        print(f'L{i} at d1fe Aend {Aend}: found {ws} ok {ws is not None and levelRoundsOK((k, R, kk, Aend, ws), 10)}', flush=True)
