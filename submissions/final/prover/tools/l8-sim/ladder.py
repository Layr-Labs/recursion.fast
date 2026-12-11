# ladder.py: for d1fe85b6's 3-level shape-B ladder, the least admissible Aend per level and the grind trade-off:
# lowering Aend_i lowers level i's query grind but raises list l_i (level i's OOD grind; level i-1's query term).
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from whir import *
from witness import levelWit
L = D1FE['levels']; Q = D1FE['queries']
def least_aend(i):
    k, R, kk, A, _ = L[i]
    lo, hi = A // 2, A   # hi admissible
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if levelWit(k, R, kk, mid) is not None: hi = mid
        else: lo = mid
    return hi
for i in range(3):
    k, R, kk, A, _ = L[i]
    la = least_aend(i)
    print(f'L{i}: d1fe Aend {A}, least admissible Aend {la} ({100*(la/A-1):+.2f} %)', flush=True)
    # grind table: for Aend in a range, the least query grind (w fixed, ℓ' = d1fe's next list) and own list/OOD grind
    lp = listOf(L[i + 1]) if i + 1 < 3 else 0
    for g in range(D1FE['queryG'][i], D1FE['queryG'][i] - 6, -1):
        # the largest Aend with queryOK at grind g (with the d1fe next list)
        lo, hi = la, A + 1
        def ok(a): return queryOK((k, R, kk, a, []), Q[i], lp, g)
        if not ok(la): print(f'   g {g}: infeasible at least Aend'); break
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if ok(mid): lo = mid
            else: hi = mid
        lv = (k, R, kk, lo, [])
        print(f'   query grind {g}: Aend <= {lo}; list there {listOf(lv)}; least OOD grind {minOodGrind([lv], 0, i == 0)}'
              + (f' (L0 list cap 166, batch row: {admits((1024+3)*listOf(lv), 18)})' if i == 0 else ''), flush=True)
