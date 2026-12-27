# whir.py: exact transcription of Lvm6Params17B's WHIR admission checks (Nat truncating subtraction, floor division).
def sub(a, b): return a - b if a > b else 0
def jl(n, a, r):
    den = sub(a * a, n * r)
    return 0 if den == 0 else (n * sub(a, r)) // den     # Lean Nat div by 0 = 0
def bigM(d, A, m, D): return min(D, (sub(sub(m * A, D), 1)) // d)
QE = 2 ** 128
def roundN(k, R): return 2 ** (k + R)
def roundD(k, kk): return 2 ** k - 1 + kk
def roundA(kk, Aend, j): return sub(Aend, sub(kk, j))
def sixSum(c, d, e, N):
    return 6 * c * e * (N + 1) + d * N * (N + 1) * (2 * N + 1) - 3 * (c + d * e) * N * (N + 1)
def admissibleFast(n, d, A, m, D, B):
    M = bigM(d, A, m, D)
    return (1 <= d and A <= n and 1 <= m and 1 <= M and
            n * sixSum(m, 1, D + 1, min(sub(m, 1), M)) < sixSum(sub(m * A, D), d, D + 1, M) and
            d + 1 < B and B < A and n * (d + 1) < B * B)
def foldRoundOK(k, R, kk, Aend, j, m, D, B, budget):
    n = roundN(k, R); d = roundD(k, kk); A = roundA(kk, Aend, j)
    if not admissibleFast(n, d, A, m, D, B): return False
    if not n * d < sub(A, 1) ** 2: return False
    if not n * (n - 1) // 2 <= QE: return False
    t = jl(n, B, d + 1) + 2 * jl(n, sub(A, 1), d)
    if not t <= budget: return False
    return D ** 2 * sub(A, B) ** 2 + 4 * d ** 2 * bigM(d, A, m, D) ** 2 * D ** 3 * n ** 2 <= sub(budget, t) * QE * sub(A, B) ** 2
def admits(c, g): return 8 * c <= 7 * 2 ** g
def foldBudget(g): return 7 * 2 ** sub(g, 3)
def levelRoundsOK(lv, g):
    k, R, kk, Aend, ws = lv
    return 3 <= g and len(ws) == kk and all(foldRoundOK(k, R, kk, Aend, j + 1, m, D, B, foldBudget(g)) for j, (m, D, B) in enumerate(ws))
MAXLIST0, J0, RSN, BATCHG = 166, 1024, 4, 18
def listOK(first, lv, gOod, maxList0=MAXLIST0, batchGrind=BATCHG):
    k, R, kk, Aend, _ = lv; A0 = sub(Aend, kk); n = roundN(k, R); d = roundD(k, kk); l = jl(n, A0, d)
    return n * d < A0 * A0 and admits(l * sub(l, 1) // 2 * (k + kk), gOod) and \
        (not first or (l <= maxList0 and admits((J0 + RSN - 1) * l, batchGrind)))
def listOf(lv):
    k, R, kk, Aend, _ = lv
    return jl(roundN(k, R), sub(Aend, kk), roundD(k, kk))
def queryMsgOK(k, R, Aend, w, lp, g):
    n = roundN(k, R)
    return 8 * sub(Aend, 1) ** w * QE + 8 * (w + 1) * lp * n ** w <= 7 * 2 ** g * n ** w
def queryOK(lv, w, lp, g):
    k, R, kk, Aend, _ = lv
    return queryMsgOK(k, R, Aend, w, lp, g) and w <= roundN(k, R) and (w == 1 or not queryMsgOK(k, R, Aend, w - 1, lp, g))
def rows(levels, queries, foldG, oodG, queryG, maxList0=MAXLIST0, batchGrind=BATCHG):
    out = []
    for i, lv in enumerate(levels):
        lp = listOf(levels[i + 1]) if i + 1 < len(levels) else 0
        out.append((levelRoundsOK(lv, foldG[i]), listOK(i == 0, lv, oodG[i], maxList0, batchGrind), queryOK(lv, queries[i], lp, queryG[i])))
    return out
def whirOK(*a, **kw): return all(all(r) for r in rows(*a, **kw))
def minQueryGrind(levels, queries, i):
    lv = levels[i]; lp = listOf(levels[i + 1]) if i + 1 < len(levels) else 0
    k, R, kk, Aend, _ = lv
    for g in range(1, 64):
        if queryMsgOK(k, R, Aend, queries[i], lp, g): return g
def minOodGrind(levels, i, first):
    for g in range(1, 64):
        if listOK(first, levels[i], g): return g

D1FE = dict(levels=[(18, 6, 5, 2149686, [(19, 11365, 2119298), (19, 11362, 2119298), (19, 11359, 2119299), (19, 11356, 2119299), (19, 11353, 2119299)]),
    (13, 10, 5, 288744, [(6, 1687, 274219), (6, 1687, 274220), (6, 1687, 274220), (6, 1686, 274220), (6, 1686, 274220)]),
    (8, 14, 5, 45856, [(2, 540, 39462), (2, 540, 39462), (2, 540, 39463), (2, 540, 39463), (2, 540, 39463)])],
    queries=[36, 22, 17], foldG=[10, 10, 10], oodG=[18, 18, 18], queryG=[22, 22, 18])
B7C = dict(levels=[(18, 5, 5, 1507529, [(28, 16799, 1507521), (28, 16799, 1507522), (28, 16799, 1507523), (28, 16799, 1507524), (28, 16799, 1507525)]),
    (14, 8, 4, 274707, [(12, 4000, 274703), (12, 3990, 274704), (12, 3990, 274705), (12, 3990, 274706)]),
    (10, 11, 4, 52404, [(5, 1637, 52397), (5, 1635, 52398), (5, 1634, 52399), (5, 1632, 52400)]),
    (6, 14, 4, 11154, [(3, 759, 11147), (3, 759, 11148), (3, 758, 11149), (3, 758, 11150)])],
    queries=[43, 28, 20, 17], foldG=[10] * 4, oodG=[18] * 4, queryG=[22, 19, 22, 17])
NJ = dict(levels=[B7C['levels'][0], (14, 8, 4, 273850, [(13, 4556, 273846), (13, 4556, 273847), (13, 4556, 273848), (13, 4530, 273849)]),
    (10, 11, 4, 51068, [(7, 2481, 51064), (7, 2481, 51065), (7, 2481, 51066), (7, 2481, 51067)]),
    (6, 14, 4, 10381, [(4, 1730, 10377), (4, 1730, 10378), (4, 1722, 10379), (4, 1714, 10380)])],
    queries=[43, 28, 20, 17], foldG=[10] * 4, oodG=[18, 19, 19, 19], queryG=[22, 18, 21, 15])
if __name__ == '__main__':
    for name, P in [('d1fe85b6', D1FE), ('b7c6bbc6', B7C), ('081de799', NJ)]:
        L = P['levels']
        print(name, 'whirOK', whirOK(**P), rows(**P))
        print('   lists', [listOf(l) for l in L], 'min query grind', [minQueryGrind(L, P['queries'], i) for i in range(len(L))],
              'min OOD grind', [minOodGrind(L, i, i == 0) for i in range(len(L))])
    # negative controls
    import copy
    P = copy.deepcopy(D1FE); P['queryG'] = [22, 22, 17]; print('neg d1fe qG L2=17:', whirOK(**P))
    P = copy.deepcopy(NJ); P['oodG'] = [18, 18, 19, 19]; print('neg 081de799 oodG L1=18:', whirOK(**P))
