# c2.py: C2 full's ladder against the transcribed Params17B checks (whir.py), with fresh witnesses (wit2.levelWit).
import sys, math, os
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from whir import *
from wit2 import levelWit
from fractions import Fraction as Fr
L0 = (18, 6, 5, 2149686, [(19, 11365, 2119298), (19, 11362, 2119298), (19, 11359, 2119299), (19, 11356, 2119299), (19, 11353, 2119299)])
def mk(k, R, kk, A, g):
    ws = levelWit(k, R, kk, A, foldBudget(g)); assert ws, (k, A, g); return (k, R, kk, A, ws)
def report(name, levels, queries, foldG, oodG, queryG, maxList0, batchGrind):
    print(name, 'whirOK', whirOK(levels, queries, foldG, oodG, queryG, maxList0, batchGrind))
    for i, lv in enumerate(levels):
        k, R, kk, A, ws = lv; n = roundN(k, R); d = roundD(k, kk); l = listOf(lv)
        lp = listOf(levels[i + 1]) if i + 1 < len(levels) else 0
        q = Fr(8 * (A - 1) ** queries[i] * QE + 8 * (queries[i] + 1) * lp * n ** queries[i], 7 * 2 ** queryG[i] * n ** queries[i])
        qm = Fr(8 * (A - 1) ** (queries[i]-1) * QE + 8 * (queries[i]) * lp * n ** (queries[i]-1), 7 * 2 ** queryG[i] * n ** (queries[i]-1))
        o = Fr(8 * (l * (l - 1) // 2) * (k + kk), 7 * 2 ** oodG[i])
        # fold rows: worst (t + slack term)/budget
        fr = []
        for j, (m, D, B) in enumerate(ws):
            jj = j + 1; Aj = roundA(kk, A, jj); bud = foldBudget(foldG[i]); t = jl(n, B, d + 1) + 2 * jl(n, Aj - 1, d)
            lhs = D ** 2 * (Aj - B) ** 2 + 4 * d ** 2 * bigM(d, Aj, m, D) ** 2 * D ** 3 * n ** 2
            fr.append(float(Fr(t, 1) / bud + Fr(lhs, QE * (Aj - B) ** 2) / bud))
        extra = ''
        if i == 0:
            extra = f'; list {l} vs maxList0 {maxList0}; batch row ({J0}+{RSN}-1)*l = {(J0+RSN-1)*l} vs 7*2^({batchGrind}-3) -> {float(Fr(8*(J0+RSN-1)*l, 7*2**batchGrind)):.5f}'
        print(f'  L{i} A {A} w {queries[i]} gq {queryG[i]} gO {oodG[i]} gf {foldG[i]}: rows {rows(levels, queries, foldG, oodG, queryG, maxList0, batchGrind)[i]}; '
              f'query lhs/rhs {float(q):.6f} (w-1: {float(qm):.4f}); list {l} OOD lhs/rhs {float(o):.5f}; fold max (t+aff)/budget {max(fr):.5f}; wit {ws}{extra}')
if __name__ == '__main__':
    L8 = [L0, (13, 10, 5, 277432, [(10, 7544, 277427), (10, 7544, 277428), (10, 7185, 277429), (10, 7185, 277430), (10, 7185, 277431)]),
          (8, 14, 5, 43251, [(2, 1020, 43246), (2, 1020, 43247), (2, 1020, 43248), (2, 1020, 43249), (2, 1020, 43250)])]
    report('L8', L8, [36, 22, 17], [10, 10, 10], [18, 20, 19], [22, 20, 16], 166, 18)
    A1, A2 = int(os.environ.get('A1', 277378)), int(os.environ.get('A2', 38645))
    C2 = [L0, mk(13, 10, 5, A1, 10), mk(8, 14, 5, A2, 12)]
    report('C2full', C2, [36, 22, 16], [10, 10, 12], [20, 20, 21], [21, 20, 20], 10**9, 19)
    report('C2full-with-maxList0', C2, [36, 22, 16], [10, 10, 12], [20, 20, 21], [21, 20, 20], 166, 19)
    report('C2full-L0ood18', C2, [36, 22, 16], [10, 10, 12], [18, 20, 21], [21, 20, 20], 10**9, 19)
    report('C2full-gb18', C2, [36, 22, 16], [10, 10, 12], [20, 20, 21], [21, 20, 20], 10**9, 18)
