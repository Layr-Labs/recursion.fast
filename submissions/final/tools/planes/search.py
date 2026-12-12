"""Exact integer opening counts and a sequential stopping solver. No sample-derived parameters."""

import ast, math, re
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import numpy as np


HERE = Path(__file__).resolve().parent
LIMITS = [256, 4096, 1000000]
ONE = 2**64


@lru_cache(None)
def hist(h, t, w):
    # A k-subset of leaves has j occupied parents, k-j doubletons and 2j-k singletons.
    # Choose the occupied parents recursively, then choose which are doubletons.
    # Each singleton has two child choices and adds a sibling to the proof.
    bits = 8 * ((h * t) // 8 + 1)
    f = [0, 1] + [0] * (t - 1)
    for i in range(h):
        f = [
            sum(
                (math.comb(j, k - j) * f[j]) << ((bits + 1) * (2 * j - k))
                for j in range((k + 1) // 2, min(k, 1 << i) + 1)
            )
            for k in range(t + 1)
        ]
    dist = Counter()
    for k in range(1, min(1 << h, t) + 1):
        ways = sum((-1) ** (k - r) * math.comb(k, r) * r**t for r in range(k + 1))
        m = bits // 8
        data = f[k].to_bytes(m * (h * k + 1), "little")
        coeff = [
            int.from_bytes(data[s : s + m], "little") for s in range(0, len(data), m)
        ]
        assert sum(coeff) == math.comb(1 << h, k)
        for siblings, n in enumerate(coeff):
            if n:
                dist[w * k + (228 * siblings + 7) // 8] += n * ways
    assert sum(dist.values()) == 1 << (h * t)
    return dist


@lru_cache(None)
def pmf(h, t, w):
    d = hist(h, t, w)
    x = np.array(sorted(d))
    p = np.array([d[int(v)] / (1 << (h * t)) for v in x])
    c = np.zeros(x[-1] + 1)
    c[x] = p
    c = np.minimum(c.cumsum(), 1.0)
    c[-1] = 1.0
    return x, p, c


def cdf(c, threshold):
    return c[np.clip(threshold, 0, len(c) - 1)]


@dataclass
class Spec:
    name: str
    front: int
    cap: int
    cuts: list
    levels: list
    lane: list
    widths: list
    old: tuple | None

    def __post_init__(self):
        self.x, self.p, self.c = zip(*(pmf(*level) for level in self.levels))
        self.cost = ONE / np.array(self.lane, dtype=float) / 1e6
        self.sizes = self.front + self.cap - np.array(self.cuts)


def robust(s, price, risk, penalty=0, goal=76428, hard=None):
    """Minimize E[exp(risk * (M trials + (proof bytes + penalty if over goal)/price))]."""
    m = s.cap
    x, p, c = s.x, s.p, s.c
    # In the raw geometric Bellman recurrence, a wait for a passing lane
    # with probability p gives a denominator F - (1-e^(-risk/1M))/p.
    fee = -np.expm1(-risk / 1e6) * 1e6 * s.cost
    r = np.arange(m + 1)
    value2 = np.full(m + 1, np.inf)
    t2 = np.zeros(m + 1, int)
    accum = np.zeros(m + 1)
    prev = 0
    with np.errstate(over="ignore", divide="ignore", invalid="ignore"):
        for cut, size in reversed(list(zip(s.cuts, s.sizes))):
            if hard and size > hard:
                break
            accept = cdf(c[2], r - cut)
            accum += (accept - prev) * np.exp(
                risk * (size - s.sizes[-1] + penalty * (size > goal)) / price
            )
            nxt = np.where(accept > fee[2], accum / (accept - fee[2]), np.inf)
            upd = nxt <= value2
            value2[upd] = nxt[upd]
            t2[upd] = np.maximum(r[upd] - cut, 0)
            prev = accept
        rs = np.arange(m - x[0][-1], x[1][-1] + x[2][-1] + s.cuts[-1] + 1)
        value1 = np.full(m + 1, 1 / ((1 - fee[1]) * (1 - fee[2])))
        t1 = np.full(m + 1, x[1][-1], int)
        den = c[1][x[1]] - fee[1]
        for i in range(0, len(rs), 96):
            rr = rs[i : i + 96]
            nextcost = value2[rr[:, None] - x[1]]
            score = np.where(den > 0, (nextcost * p[1]).cumsum(1) / den, np.inf)
            idx = np.argmin(score, axis=1)
            value1[rr] = score[np.arange(len(rr)), idx]
            t1[rr] = x[1][idx]
        den0 = c[0][x[0]] - fee[0]
        score0 = np.where(den0 > 0, (p[0] * value1[m - x[0]]).cumsum() / den0, np.inf)
        t0 = x[0][score0.argmin()]
        assert np.isfinite(np.min(score0))
        v = np.min(score0)
    return (t0, t1, t2), v


def parse(src, name):
    return np.array(
        ast.literal_eval(
            re.search(
                r"const " + name + r": &\[\(usize, usize\)\] = &(\[.*?\]);", src, re.S
            )[1]
        )
    )


def thresholds(cap, tab, rounded=False):
    rem = np.arange(cap + 1)
    j = tab[:, 0].searchsorted(rem - rem % 8 if rounded else rem, side="right") - 1
    return np.where((j < 0) | (tab[j, 1] == 0), rem, np.minimum(rem, tab[j, 1]))


def evaluate(s, schedule, method, n, seed):
    # Draw time to the first eligible AND small-enough position batch.
    # Conditional on success, its size is an independent truncated draw.
    rng = np.random.default_rng(seed)
    used = np.zeros(n, dtype="int64")
    cap = np.full(n, s.cap, "int32")
    fractions = []
    for i in range(3):
        q, slow = schedule
        small = used < 35_000_000
        target = slow[0] if not i else np.where(small, q[i][cap], slow[i][cap])
        accept = cdf(s.c[i], target)
        assert np.min(accept) > 0
        count = rng.geometric(accept / (s.cost[i] * 1e6), size=n)
        idx = (s.p[i].cumsum()).searchsorted(rng.random(n) * accept)
        size = s.x[i][idx]
        assert np.all(size <= target)
        fractions.append(
            {
                "early_fraction": float(small.mean()),
                "mean_trials": float(count.mean()),
                "min_probability_seen": float(np.min(accept)),
            }
        )
        used += count
        cap -= size
    assert min(cap) >= 0
    size = s.sizes[np.searchsorted(s.cuts, cap, side="right") - 1]
    result = dict(
        method=method,
        n=n,
        seed=seed,
        early=fractions,
        mean_bytes=float(size.mean()),
        mean_trials=float(used.mean()),
        trial_quantiles=np.quantile(used, [0.5, 0.95, 0.99, 0.999]).tolist(),
        over_150M=float((used > 150e6).mean()),
        under_77k=float((size < 77000).mean()),
        length_counts={
            int(k): int(v) for k, v in zip(*np.unique(size, return_counts=True))
        },
    )
    return result


def main():
    root = HERE.parents[1]
    src = (root / "prover/crates/r3core/src/open6.rs").read_text()
    params = (root / "prover/crates/fs6/src/params.rs").read_text()
    lean = (root / "lean/CompactBVerify.lean").read_text()
    cap = int(re.search(r"def payloadBytes : Nat := (\d+)", lean)[1])
    cuts = ast.literal_eval(re.search(r"def cutsBC : List Nat := (\[.*?\])", lean)[1])
    lane = ast.literal_eval(
        re.search(r"const PB_POW_FOLDG:.*?query: (\[.*?\])", params, re.S)[1]
    )
    v = src.split("fn compact_level_budget(")[1]
    assert "28_775" in v and cap == 61848
    old = 28775, thresholds(cap, parse(v, "L1")), thresholds(cap, parse(v, "L2"))
    s = Spec(
        "w42",
        14751,
        cap,
        cuts,
        [(23, 35, 336), (22, 24, 256), (21, 17, 496)],
        lane,
        [34, 36, 44],
        old,
    )
    h = src.split("fn position_budget(")[1].split("fn open_impl(")[0]
    t0 = int(re.search(r"return \((\d+), 256\);", h)[1])
    assert "prior_trials < 35_000_000" in h
    policy = {}
    for label, price, risk, pen in [("EARLY", 12, 0.026, 250), ("LATE", 62, 0.015, 0)]:
        fit, _ = robust(s, price, risk, penalty=pen, goal=76428)
        if label == "LATE":
            assert fit[0] == t0
        levels = [t0]
        for i in [1, 2]:
            table = parse(h, label + "_L" + str(i))
            deployed = thresholds(cap, table)
            start = table[0, 0]
            assert np.array_equal(
                s.x[i].searchsorted(deployed[start:], side="right"),
                s.x[i].searchsorted(fit[i][start:], side="right"),
            )
            levels.append(deployed)
        policy[label] = levels
    print(
        "Policy, mean bytes, mean million trials, median, P95, P99, P99.9 (million trials)"
    )
    for method, schedule in [
        ("parent", (old, old)),
        ("early only", (policy["EARLY"], policy["EARLY"])),
        ("late only", (policy["LATE"], policy["LATE"])),
        ("adaptive", (policy["EARLY"], policy["LATE"])),
    ]:
        r = evaluate(s, schedule, method, 2_000_000, 271828182)
        print(
            method,
            round(r["mean_bytes"], 2),
            round(r["mean_trials"] / 1e6, 3),
            [round(x / 1e6, 3) for x in r["trial_quantiles"]],
        )


if __name__ == "__main__":
    main()
