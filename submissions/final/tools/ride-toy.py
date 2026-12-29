"""Algebra falsifier for RF7 (DESIGN-RF7.md): riders on host sumcheck rounds with shared challenges.
Toy sizes: instance vars n1=3 (real 16), zerocheck extra vars nz=2 (real 5), layer-1 (z,y) rounds 4 = 2 + 2 (real 9 = 5 + 4),
layer-2 (z,y) rounds 3 (real 9), slot rounds 2 (real 8); wiring vars 2 + 3 + 2 = 7 (real 21).
Field GF(2^m), eq(r, x) = 1 + r + x.  usage: ride.py BITS SEED [tamper-trials]"""
import sys, random
ARGS = [a for a in sys.argv[1:] if not a.startswith('--')]
BITS = int(ARGS[0]); SEED = int(ARGS[1]); TRIALS = int(ARGS[2]) if len(ARGS) > 2 else 0
POLY = {8: 0x11b, 16: 0x1002b, 64: (1 << 64) | 0x1b}[BITS]
rnd = random.Random(SEED)
def mul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a >> BITS: a ^= POLY
    return r
def inv(a):
    assert a
    r, e = 1, (1 << BITS) - 2
    while e:
        if e & 1: r = mul(r, a)
        a = mul(a, a); e >>= 1
    return r
def el(): return rnd.randrange(1 << BITS)
def eq1(r, x): return 1 ^ r ^ x
def eqv(rs, xs):
    p = 1
    for r, x in zip(rs, xs): p = mul(p, eq1(r, x))
    return p
def bits(u, n): return [(u >> i) & 1 for i in range(n)]
def mle(tab, pt):               # first coordinate = lowest bit
    cur = list(tab)
    for r in pt: cur = [mul(cur[2*i], 1 ^ r) ^ mul(cur[2*i+1], r) for i in range(len(cur)//2)]
    return cur[0]
def interp(ys, x):              # nodes 0..len-1 as field elements
    n = len(ys); tot = 0
    for i in range(n):
        num, den = 1, 1
        for j in range(n):
            if j != i: num = mul(num, x ^ j); den = mul(den, i ^ j)
        tot ^= mul(ys[i], mul(num, inv(den)))
    return tot
N1, NZ, NA, NB, NC2, NS = 3, 2, 2, 2, 3, 2      # layer-1 (z,y) = NA (zero rides) + NB (wiring rides)
NX = N1 + NZ; NY = NB + NC2 + NS
# ---- witness: typed side
z = [el() for _ in range(1 << NY)]
MA = [[el() for _ in range(1 << NY)] for _ in range(1 << NX)]
MB = [[el() for _ in range(1 << NY)] for _ in range(1 << NX)]
dot = lambda row: __import__('functools').reduce(lambda s, t: s ^ t, (mul(a, b) for a, b in zip(row, z)), 0)
Atab = [dot(MA[x]) for x in range(1 << NX)]; Btab = [dot(MB[x]) for x in range(1 << NX)]
y0 = next(i for i, v in enumerate(z) if v)
MC = [[0] * (1 << NY) for _ in range(1 << NX)]
for x in range(1 << NX): MC[x][y0] = mul(mul(Atab[x], Btab[x]), inv(z[y0]))
Ctab = [dot(MC[x]) for x in range(1 << NX)]
BAD_Z = '--bad-zero' in sys.argv
if BAD_Z: Ctab[5] ^= 1; MC[5][y0] ^= inv(z[y0])
G = lambda pt: mul(mle(Atab, pt), mle(Btab, pt)) ^ mle(Ctab, pt)
def Mat(M, xs, pt):  # MLE of matrix at (xs, pt): rows by x, cols by y
    col = [mle([M[x][y] for x in range(1 << NX)], xs) for y in range(1 << NY)]
    return mle(col, pt)
# ---- witness: hosts.  host k: sum_x eq(p, x) sum_y prod of 3 multilinears (degree 2 in x after dropping eq? keep 2: a*b in x)
def host_tabs(nx, ny): return [[el() for _ in range(1 << (nx + ny))] for _ in range(3)]
h1 = host_tabs(N1, NA + NB); h2 = host_tabs(N1, NC2); h3 = [[el() for _ in range(1 << NS)] for _ in range(2)]
def hval(tabs, pt):
    p = 1
    for t in tabs: p = mul(p, mle(t, pt))
    return p
def cube(n): return [bits(u, n) for u in range(1 << n)]
def host_eq_family(tabs, p, nx, ny):      # Fm(acc) = sum_u eq(p[|acc|:], u) sum_y h(acc ++ u ++ y)
    def Fm(acc):
        k = len(acc); tot = 0
        for u in cube(nx - k):
            s = 0
            for y in cube(ny): s ^= hval(tabs, acc + u + y)
            tot ^= mul(eqv(p[k:], u), s)
        return tot
    return Fm
def host_pl_family(tabs, x16, ny):
    def Fm(acc):
        tot = 0
        for y in cube(ny - len(acc)): tot ^= hval(tabs, x16 + acc + y)
        return tot
    return Fm
def zEq(tau):
    def Fm(acc):
        k = len(acc); tot = 0
        for u in cube(NX - k): tot ^= mul(eqv(tau[k:], u), G(acc + u))
        return tot
    return Fm
def zPl(taup, x16):
    def Fm(acc):
        tot = 0
        for u in cube(NZ - len(acc)): tot ^= mul(eqv(taup, acc + u), G(x16 + acc + u))
        return tot
    return Fm
def wPl(gam, xs):
    g2 = mul(gam, gam)
    def W(pt): return mul(Mat(MA, xs, pt) ^ mul(gam, Mat(MB, xs, pt)) ^ mul(g2, Mat(MC, xs, pt)), mle(z, pt))
    def Fm(acc):
        tot = 0
        for y in cube(NY - len(acc)): tot ^= W(acc + y)
        return tot
    return Fm, W
class Reject(Exception): pass
def run(tamper=None):
    """one honest prover run against the verifier's checks; tamper = index of a sent value to flip."""
    sent = [0]
    def send(v):
        sent[0] += 1
        return v ^ 1 if tamper == sent[0] - 1 else v
    def eq_rounds(fam, p, claim, deg):
        acc = []
        for i in range(len(p)):
            msg = [send(fam(acc + [t])) for t in range(deg + 1)]
            if mul(1 ^ p[i], msg[0]) ^ mul(p[i], msg[1]) != claim: raise Reject('eq round %d' % i)
            c = el(); claim = interp(msg, c); acc.append(c)
        return claim, acc
    def pl_rounds(fam, n, claim, deg):
        acc = []
        for i in range(n):
            msg = [send(fam(acc + [t])) for t in range(deg + 1)]
            if msg[0] ^ msg[1] != claim: raise Reject('plain round %d' % i)
            c = el(); claim = interp(msg, c); acc.append(c)
        return claim, acc
    add = lambda f, s, g: (lambda acc: f(acc) ^ mul(s, g(acc)))
    # layer 0 stand-in: its 16 round challenges p1 (the zerocheck's tau prefix)
    p1 = [el() for _ in range(N1)]
    V1 = send(host_eq_family(h1, p1, N1, NA + NB)([]))        # host claim value (stands for c1.value + iota)
    taup = [el() for _ in range(NZ)]; mu = el()
    V16, x16 = eq_rounds(add(host_eq_family(h1, p1, N1, NA + NB), mu, zEq(p1 + taup)), p1, V1, 3)
    hp = host_pl_family(h1, x16, NA + NB)
    V21, x5 = pl_rounds(add(hp, mu, zPl(taup, x16)), NA, V16, 3)
    xs = x16 + x5
    A, B, C = send(mle(Atab, xs)), send(mle(Btab, xs)), send(mle(Ctab, xs))
    gam = el(); rw = el()
    Hc = V21 ^ mul(mu, mul(eqv(taup, x5), mul(A, B) ^ C))
    wf, W = wPl(gam, xs)
    V25, y4 = pl_rounds(add(lambda a: hp(x5 + a), rw, wf), NB, Hc ^ mul(rw, A ^ mul(gam, B) ^ mul(mul(gam, gam), C)), 3)
    e1 = send(hval(h1, x16 + x5 + y4))                         # stands for chiSum5(wx, b) with all five b sent
    if e1 != hval(h1, x16 + x5 + y4): raise Reject('host 1 end (next layer would catch)')
    K1 = V25 ^ e1
    # layer 2
    p2 = x16; V2 = send(host_eq_family(h2, p2, N1, NC2)([])); r2 = el()
    V16b, x16b = eq_rounds(add(host_eq_family(h2, p2, N1, NC2), 1, lambda acc: mul(r2, K1)), p2, V2 ^ mul(r2, K1), 3)
    hp2 = host_pl_family(h2, x16b, NC2); m = mul(r2, rw)
    V25b, y9 = pl_rounds(add(hp2, m, lambda a: wf(y4 + a)), NC2, V16b, 3)
    e2 = send(hval(h2, x16b + y9))
    if e2 != hval(h2, x16b + y9): raise Reject('host 2 end')
    K2 = V25b ^ e2
    # slot rounds
    V3 = 0
    for s in cube(NS): V3 ^= hval(h3, s)
    V3 = send(V3); r3 = el()
    slot = lambda acc: __import__('functools').reduce(lambda a, b: a ^ b, (hval(h3, acc + s) for s in cube(NS - len(acc))), 0)
    Vend, y8 = pl_rounds(add(slot, mul(r3, m), lambda a: wf(y4 + y9 + a)), NS, V3 ^ mul(r3, K2), 2)
    wfin = send(W(y4 + y9 + y8))
    vsp = Vend ^ mul(mul(r3, m), wfin)
    if vsp != hval(h3, y8): raise Reject('slot end (bit claim)')
    # typed end: verifier's own matrix evaluation
    ry = y4 + y9 + y8
    d = Mat(MA, xs, ry) ^ mul(gam, Mat(MB, xs, ry)) ^ mul(mul(gam, gam), Mat(MC, xs, ry))
    if wfin != mul(d, mle(z, ry)): raise Reject('wiring end (stack claim)')
    return sent[0]
if TRIALS == 0:
    try:
        n = run(); print('ACCEPT honest' if not BAD_Z else 'ACCEPT with a false zero test (BAD)', 'bits', BITS, 'seed', SEED, 'values sent', n)
    except Reject as e:
        print('REJECT', e, '(expected: false zero test)' if BAD_Z else '(BAD: honest run rejected)')
else:
    n = run(); acc = 0; reasons = {}
    for t in range(TRIALS):
        i = rnd.randrange(n)
        try: run(tamper=i); acc += 1
        except Reject as e: reasons[str(e).split(' round')[0]] = reasons.get(str(e).split(' round')[0], 0) + 1
    print('tamper trials', TRIALS, 'accepted', acc, 'reject reasons', reasons)
