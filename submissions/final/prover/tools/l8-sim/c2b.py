import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c2 import *
A0, A1, A2 = 2129678, 277378, 38645
C2 = [mk(18, 6, 5, A0, 10), mk(13, 10, 5, A1, 10), mk(8, 14, 5, A2, 12)]
args = ([36, 22, 16], [10, 10, 12], [20, 20, 21], [21, 20, 20])
report('C2full', C2, *args, 10**9, 19)
print('with maxList0 166:', whirOK(C2, *args, 166, 19), '; gb 18:', whirOK(C2, *args, 10**9, 18), '; L0 OOD 19:', whirOK(C2, args[0], args[1], [19, 20, 21], args[3], 10**9, 19))
# neighbours: L0 A0+1 (fails?), L1 A1+1, L2 A2+1
for nm, lv in [('A0+1', [mk(18, 6, 5, A0 + 1, 10), C2[1], C2[2]]), ('A1+1', [C2[0], mk(13, 10, 5, A1 + 1, 10), C2[2]]), ('A2+1', [C2[0], C2[1], mk(8, 14, 5, A2 + 1, 12)])]:
    print(nm, 'whirOK', whirOK(lv, *args, 10**9, 19), rows(lv, *args, 10**9, 19))
# controls: L2 gf 10 (witness at gf 10?), L2 gq 19, L1 gq 19, L0 gq 20, L2 OOD 20, L1 OOD 19
print('L2 wit at gf 10:', levelWit(8, 14, 5, A2, foldBudget(10)) is not None, 'gf 11:', levelWit(8, 14, 5, A2, foldBudget(11)) is not None)
for i, nm in [(0, 'gq'), (1, 'gq'), (2, 'gq')]:
    g = list(args[3]); g[i] -= 1; print(f'L{i} gq-1:', rows(C2, args[0], args[1], args[2], g, 10**9, 19)[i])
for i in range(3):
    g = list(args[2]); g[i] -= 1; print(f'L{i} gO-1:', rows(C2, args[0], args[1], g, args[3], 10**9, 19)[i])
