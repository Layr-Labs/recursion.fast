import os, sys, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from policy import load, cascade, dp
S = sys.argv[1]
D = {False: load(S, False), True: load(S, True)}
base, _, _ = cascade(D[False], 65280, (39097, 16581), (3, 3), [2**22, 2**22, 2**18])
def minC(Dd, c, budget, lo=63000, hi=65600):
    # least multiple of 8 with dp cost <= budget (dp cost is decreasing in C)
    lo -= lo % 8
    while hi - lo > 8:
        mid = (lo + hi) // 16 * 8
        if dp(Dd, mid, c)[0] <= budget: hi = mid
        else: lo = mid
    return hi
print('baseline E %.3f Mi' % (base / 2**20))
for l228 in (False, True):
    for g in [(22, 22, 18), (22, 21, 18), (22, 20, 18), (22, 21, 17), (22, 20, 17), (22, 20, 16), (21, 21, 18), (21, 20, 17), (20, 20, 16)]:
        c = [2 ** x for x in g]
        print('228' if l228 else '29 ', g, 'min C at baseline cost:', minC(D[l228], c, base))
