"""ledger.py: exact integer port of the query rows and the mean-charging node rows of `Lvm6Params17BS`.

    python3 tools/ledger/ledger.py

Prints, for the parent's ledger (queries 30/21/16) and this entry's (29/20/15): the largest query threshold `T` of
each tree (`queryMsgOKG` at multipliers 1, 1), whether every node row of the shipped label schedule passes
(`mchgOKMC`), and the values `Params17BS` pins. The parent's run must reproduce its shipped `queryT` and pins
(asserted). Lean's natural-number subtraction truncates; every subtraction below is on values where it does not.
"""

# (κ, R, k, A_end) of the three WHIR levels (`Params17BS.levels`; unchanged by this entry)
LEVELS = [(16, 7, 6, 745553), (12, 10, 4, 133114), (8, 14, 4, 35000)]
OOD_SAMPLES = 2
FULL_BAD_U = 24
TAIL_K = 4440
EPS_IBU = 2023
# `mchgBitsList` (unchanged by this entry)
BITS = [
    [248, 248, 248, 248, 248, 248, 244, 240, 240, 240, 236, 236, 236, 236, 232, 232, 232, 232, 228, 228, 228, 228, 224],
    [248, 248, 248, 248, 248, 248, 248, 244, 240, 240, 240, 236, 236, 236, 236, 232, 232, 232, 232, 228, 228, 228],
    [248, 248, 248, 248, 248, 248, 248, 248, 244, 244, 240, 240, 240, 236, 236, 236, 236, 232, 232, 232, 232, 228],
]


def cdiv(a, b):
    return (a + b - 1) // b


def jl(n, a, r):
    return n * (a - r) // (a * a - n * r)


def list_of(i):
    kappa, rate, k, a_end = LEVELS[i]
    return jl(2 ** (kappa + rate), a_end - k, 2 ** kappa - 1 + k)


def next_list(i):
    return list_of(i + 1) if i + 1 < len(LEVELS) else 0


def query_row(i, w, s, t, a):
    """`queryMsgOKG 1 1 1 1`: 2048·T·[(A−1)^w·2^128 + (w+s)·ℓ'·n^w] ≤ 2023·2^64·n^w."""
    kappa, rate, _, _ = LEVELS[i]
    n = 2 ** (kappa + rate)
    return 2048 * t * ((a - 1) ** w * 2 ** 128 + (w + s) * next_list(i) * n ** w) <= EPS_IBU * 2 ** 64 * n ** w


def query_t(i, w):
    """The largest T clearing tree i's query row with w queries."""
    kappa, rate, _, a = LEVELS[i]
    n = 2 ** (kappa + rate)
    t = EPS_IBU * 2 ** 64 * n ** w // (2048 * ((a - 1) ** w * 2 ** 128 + (w + OOD_SAMPLES) * next_list(i) * n ** w))
    assert query_row(i, w, OOD_SAMPLES, t, a) and not query_row(i, w, OOD_SAMPLES, t + 1, a)
    return t


def hit_cap(b):
    return cdiv(3 * 2 ** 240, 2 ** (b + 1)) + 185


class Ledger:
    def __init__(self, queries):
        self.w = queries
        self.t = [query_t(i, q) for i, q in enumerate(queries)]
        self.kq = [cdiv(q, 5) - 1 for q in queries]  # continuation draws: 5 positions a draw (`mchgDrawC`)

    def h(self, i):
        return LEVELS[i][0] + LEVELS[i][1]

    def bits(self, i, d):
        return 256 if d == 0 else BITS[i][d - 1]

    def span(self, i, d):
        return 2 ** (self.h(i) - d)

    def l_max(self, i, d):
        p_max = 33 * 2 ** 51 * self.t[i] + TAIL_K
        l0 = cdiv(33 * 5 * 2 ** 56 * self.t[i], 32 * 2 ** d) + TAIL_K
        l1 = cdiv(33 * self.kq[i] * 5 * p_max, 32 * 2 ** d) + TAIL_K
        return l0 + l1

    def cap_at(self, i, k):
        b = self.bits(i, k)
        return hit_cap(b) if b < 248 else 0

    def r_max(self, i, d):
        return 1 + sum(self.cap_at(i, k + 1) for k in range(d - 1))

    def y_max(self, i):
        return sum(self.cap_at(i, k + 1) * self.span(i, k + 1) for k in range(self.h(i)))

    def _wan(self, i, d):
        return self.w[i], LEVELS[i][3] - 1, 2 ** self.h(i), self.span(i, d)

    def beta(self, i, d, b):
        w, a, n, s = self._wan(i, d)
        return ((a + s) ** w - a ** w) * 2 ** 240 <= a ** w * 2 ** (b + 2) and \
            ((n + s) ** w - n ** w) * 2 ** 240 <= n ** w * 2 ** (b + 2)

    def bank(self, i, d, b):
        w, a, n, s = self._wan(i, d)
        t = self.t[i]
        c1 = cdiv(t * ((a + s) ** w - a ** w) * 2 ** 240 * 2 ** 139, 2 ** 64 * n ** w * 2 ** (b + 2))
        c2 = cdiv(t * (w + OOD_SAMPLES) * next_list(i) * ((n + s) ** w - n ** w) * 2 ** 240 * 2 ** 139,
                  2 ** 192 * n ** w * 2 ** (b + 2))
        return c1 + c2

    def rise(self, i, d, b, reach):
        w, a, n, s = self._wan(i, d)
        return 2 ** 139 * reach * ((a + s) ** w * (n + self.y_max(i)) ** w - a ** w * n ** w) <= a ** w * n ** w * 2 ** b

    def node_row(self, i, d, b, reach):
        if b >= 248:
            return True
        if not (self.beta(i, d, b) and self.rise(i, d, b, reach)):
            return False
        bank = self.bank(i, d, b)
        return FULL_BAD_U + bank + 1 <= 2046 and \
            2 ** 139 * reach * self.l_max(i, d) <= (2046 - FULL_BAD_U - bank - 1) * 2 ** b

    def mchg_ok(self):
        return all(len(BITS[i]) == self.h(i) and BITS[i][0] == 248 and
                   all(self.node_row(i, d, self.bits(i, d), self.r_max(i, d)) for d in range(1, self.h(i) + 1))
                   for i in range(len(LEVELS)))

    def retro_boundary(self, i, d):
        """The largest reach at which node row (i, d) passes at its schedule width."""
        b, lo, hi = self.bits(i, d), 1, 10 ** 12
        while lo < hi:
            mid = (lo + hi + 1) // 2
            lo, hi = (mid, hi) if self.node_row(i, d, b, mid) else (lo, mid - 1)
        return lo

    def pins(self):
        return {
            "queryT": self.t,
            "tBits": [64 - (t.bit_length() - 1) for t in self.t],
            "kq": self.kq,
            "bank(2,17,236)": self.bank(2, 17, 236), "bank(0,8,240)": self.bank(0, 8, 240),
            "bank(0,7,240)": self.bank(0, 7, 240),
            "rMax(0,23)": self.r_max(0, 23), "rMax(2,17)": self.r_max(2, 17),
            "yMax": [self.y_max(i) for i in range(3)],
            "lMax(1,16)": self.l_max(1, 16), "lMax(2,17)": self.l_max(2, 17),
            "retro(1,16)": self.retro_boundary(1, 16), "retro(2,18)": self.retro_boundary(2, 18),
            "rise row passes at widths (of 216/212/208) at (0,23)": [b for b in (216, 212, 208) if self.rise(0, 23, b, self.r_max(0, 23))],
        }


PARENT = {"queryT": [1835111359556, 1567002504826, 96920246394096], "bank(2,17,236)": 120, "bank(0,8,240)": 1329,
          "bank(0,7,240)": 5810, "rMax(0,23)": 29176, "rMax(2,17)": 1561, "yMax": [25079623, 6242119, 3079495],
          "lMax(1,16)": 45529968816764493433414322, "lMax(2,17)": 1124707584089934413671965361,
          "retro(1,16)": 154219, "retro(2,18)": 18843}

if __name__ == "__main__":
    for name, queries in (("parent", [30, 21, 16]), ("this entry", [29, 20, 15])):
        lg = Ledger(queries)
        pins = lg.pins()
        print(f"{name}: queries {queries}, mchgOKMC {lg.mchg_ok()}")
        for key, value in pins.items():
            print(f"  {key}: {value}")
        if name == "parent":
            assert lg.mchg_ok() and all(pins[k] == v for k, v in PARENT.items()), "port disagrees with the parent"
        print(f"  candidates per passing draw (M): {[round(2 ** 64 / t / 1e6, 2) for t in lg.t]}")
