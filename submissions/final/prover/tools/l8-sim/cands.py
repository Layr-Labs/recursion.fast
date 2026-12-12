# cands.py: full candidate ladders for (b) on d1fe85b6 (lower L1/L2 query grinds), checked with whirOK, priced by the DP.
import os, sys, copy
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from whir import *
from witness import levelWit
from policy import load, cascade, dp
L = D1FE['levels']; Q = D1FE['queries']
def maxAend(i, g, lp, lo):
    k, R, kk, A, _ = L[i]; hi = A + 1
    ok = lambda a: queryOK((k, R, kk, a, []), Q[i], lp, g)
    if not ok(lo): return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid): lo = mid
        else: hi = mid
    return lo
def ladder(g1, g2):
    # level 2 first (its list feeds level 1's query), then level 1; level 0 unchanged (its list is fixed by Aend0)
    k, R, kk, _, _ = L[2]; a2 = maxAend(2, g2, 0, 40753); lv2 = (k, R, kk, a2, levelWit(k, R, kk, a2))
    k, R, kk, _, _ = L[1]; a1 = maxAend(1, g1, listOf(lv2), 276178); lv1 = (k, R, kk, a1, levelWit(k, R, kk, a1))
    lvls = [L[0], lv1, lv2]
    ood = [18] + [minOodGrind(lvls, i, False) for i in (1, 2)]
    P = dict(levels=lvls, queries=Q, foldG=[10] * 3, oodG=ood, queryG=[22, g1, g2])
    return P
S = sys.argv[1]
D = {False: load(S, False), True: load(S, True)}
base, _, _ = cascade(D[False], 65280, (39097, 16581), (3, 3), [2**22, 2**22, 2**18])
def minC(Dd, c, budget, lo=63000, hi=65600):
    while hi - lo > 8:
        mid = (lo + hi) // 16 * 8
        if dp(Dd, mid, c)[0] <= budget: hi = mid
        else: lo = mid
    return hi
print(f'baseline cost {base/2**20:.3f} Mi')
for g1, g2 in [(22, 18), (21, 18), (20, 18), (22, 17), (22, 16), (21, 17), (21, 16), (20, 17), (20, 16), (20, 15), (21, 15)]:
    P = ladder(g1, g2)
    ok = whirOK(**P)
    extra = sum(2 ** g - 2 ** 18 for g in P['oodG'])  # one-shot OOD grind increase
    c = [2 ** 22, 2 ** g1, 2 ** g2]
    r = [minC(D[l], c, base - extra) for l in (False, True)]
    print(f'q {[22, g1, g2]} ood {P["oodG"]} Aend {[l[3] for l in P["levels"]]} lists {[listOf(l) for l in P["levels"]]} whirOK {ok} '
          f'extra OOD {extra/2**20:.2f} Mi -> C29 {r[0]} ({r[0]-65280:+d}), C228 {r[1]} ({r[1]-65280:+d})', flush=True)
    if (g1, g2) in [(21, 16), (20, 16), (21, 17)]: print('   ', P['levels'][1], '\n   ', P['levels'][2])
