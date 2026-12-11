import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from policy import load, cascade, dp
S = sys.argv[1]
D29, D228 = load(S, False), load(S, True)
c0 = [2**22, 2**22, 2**18]
base, parts, pf = cascade(D29, 65280, (39097, 16581), (3, 3), c0)
print(f'base {base/2**20:.3f} Mi parts {[round(p/2**20,3) for p in parts]} pfail {pf:.1e}')
# (a): d1fe cascade with reserves shifted by the 228-bit mean savings of the later levels (L1 194.3, L2 144.8)
for res in [(38758, 16436), (38700, 16400), (38800, 16450), (38650, 16380)]:
    for C in range(64560, 64720, 8):
        e, p, f = cascade(D228, C, res, (3, 3), c0)
        if e <= base:
            print(f'(a) cascade res {res}: least C {C} E {e/2**20:.3f} parts {[round(x/2**20,3) for x in p]} pfail {f:.1e}'); break
# DP references at the least caps found by hypo/cands (budget base - OOD extra 1.0 Mi for b)
cb = [2**22, 2**20, 2**16]
for name, Dd, c, C, budget in [('dp29 d1fe grinds', D29, c0, 65264, base), ('(b) dp29', D29, cb, 64888, base - 2**20),
                               ('(a+b) dp228', D228, cb, 64232, base - 2**20), ('(a) dp228', D228, c0, 64608, base)]:
    e, T0, V1 = dp(Dd, C, c)
    print(f'{name} C {C}: E {e/2**20:.3f} (budget {budget/2**20:.3f}) T0 {T0}')
