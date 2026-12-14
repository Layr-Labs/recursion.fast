"""A discrete reserve of raw nonce windows for the three coupled openings.

At each level choose a threshold and how many windows to offer. Charge
whole windows up through the accepted hit. If none meets the threshold,
use the best of the passes in the offered prefix. With no pass, accept
the first later pass and relinquish the entire reserve.

Run python3 -B tools/reserve.py with NumPy to audit the checked-in
policy and simulate it on a reproducible sample. Pass --print to
emit just the Rust constants. Both evaluations model independent
draws. Neither charges parallel overfetch or finite nonce exhaustion.
The runtime also has a defensive limit of 4096 passes per level.

"""

from math import comb
import argparse, re, ast, struct
from pathlib import Path
from math import exp, expm1, fsum, log1p
from bisect import bisect_right
from functools import lru_cache
from collections import defaultdict, Counter
import numpy as np


ROOT = Path(__file__).resolve().parents[1]
CAP = 51779
FRONT = 14045
CUTS = (0, 968, 1481, 1737, 1937, 2165)
RESERVE = 21
NONCE_BITS = (32, 29, 26)
WINDOW = 1 << 22
PRICE = 3.0
RATE = 0.00065
PENALTY = 190


# Occupancy recurrence adapted from carni-ships' C44 tools/expect61.py.
@lru_cache(None)
def siblings(height, rows):
    """Distribution of sibling counts for a uniform subset of distinct leaves."""
    if height == 0:
        return {0: 1.0}
    pairs = 1 << (height - 1)
    result = defaultdict(float)
    for full in range(max(0, rows - pairs), rows // 2 + 1):
        single = rows - 2 * full
        # Choose full pairs, then singletons and their left or right orientation.
        ways = comb(pairs, full) * comb(pairs - full, single) * 2**single
        probability = ways / comb(2 * pairs, rows)
        for count, mass in siblings(height - 1, rows - full).items():
            result[count + single] += probability * mass
    return result


@lru_cache(None)
def geometry(height, queries, row_bytes):
    distinct = {0: 1.0}
    for _ in range(queries):
        updated = defaultdict(float)
        for rows, mass in distinct.items():
            repeat = rows / 2**height
            if rows:
                updated[rows] += mass * repeat
            updated[rows + 1] += mass * (1 - repeat)
        distinct = updated
    sizes = Counter()
    for rows, probability in distinct.items():
        for count, mass in siblings(height, rows).items():
            sizes[row_bytes * rows + (228 * count + 7) // 8] += probability * mass
    assert abs(fsum(sizes.values()) - 1) < 1e-13
    assert fsum(p for p in sizes.values() if p <= 1e-22) < 1e-18
    return sorted((x, p) for x, p in sizes.items() if p > 1e-22)


LEVELS = [geometry(*g) for g in [(24, 26, 424), (24, 18, 256), (23, 15, 240)]]
D = [2**64 / n for n in (704_374_866_837, 7_912_737_477_090, 80_218_265_300_372)]
extras = [
    2**64 / n
    for n, k in [(4_505_007_442_196_182, 6), (4_503_599_627_370_496, 8), (1_810_492_312_510_752, 1)]
    for _ in range(k)
]


def make(cuts):
    return sorted(CAP - c for c in cuts)


assert sum(t[-1][0] for t in LEVELS) == CAP


def series(z, n):
    """1 + ... + z^(n-1), evaluated at log(z)."""
    return n if z == 0 else expm1(z * n) / expm1(z)


def distribution(eps):
    levels = []
    states = [np.array([0])]
    for t in LEVELS:
        ns, ps = zip(*[(n, p) for n, p in t if p > eps])
        ns, ps = np.array(ns), np.array(ps) / fsum(ps)
        next_states, ind = np.unique(np.add.outer(states[-1], ns), return_inverse=True)
        levels.append((ns, ps, ind.reshape((len(states[-1]), len(ns)))))
        states.append(next_states)
    return levels, states


def prices(d, ps, b, B, rho):
    """Exponential weights for the first success, minimum and exhaustion.

    For cumulative probability F at a threshold and per-candidate PoW
    success d, z = exp(r) (1-d F) is the weighted mass of a failed trial.
    z^k accounts for k misses. Adjacent differences of these powers give
    the order statistic of a nonempty scan. After a completely empty scan
    the geometric wait is independent of the selected size.
    """
    r = rho * 1e-6
    cum = np.cumsum(ps)
    logz = r + np.log1p(-cum * d)
    a = d * exp(r) * np.array([series(v, b) for v in logz])
    zz = np.exp(np.outer(np.arange(B + 1) * b, logz))
    h = np.exp(np.arange(B + 1) * b * r)
    best = np.column_stack((h, zz[:, :-1])) - zz
    one = 1 / (1 + expm1(-r) / d)
    return one, zz[:-1] * a, best, np.exp(np.arange(B + 1) * b * (r + log1p(-d))) * one


def solve(sizes, B=RESERVE, b=WINDOW, price=PRICE, rho=RATE, eps=2e-11, penalty=PENALTY):
    """Bellman equation for remaining bytes and reserve. Rows are states.

    Each item in levels stores the sizes for one passing nonce, their
    probabilities, and the next state for each previous total and size.
    The terminal cost prices the shortest enclosing wire length. The
    additional penalty near 64 kB is a search preference only.

    A block of b candidates can first meet threshold t anywhere within it.
    ok[j-1,t] is the work-weighted mass per unit probability of a winning
    size in block j. The prefix sums multiply it by all acceptable future
    values. Missing the threshold in j blocks has two cases. A nonempty
    scan selects the minimum, weighted by best[j]. An empty one continues
    to the first passing nonce, then spends no further optional work.
    """
    assert sizes[-1] == CAP and sizes == sorted(sizes)
    levels, states = distribution(eps)
    wire = np.exp(
        (np.asarray(sizes) - CAP + penalty * (np.asarray(sizes) + FRONT >= 64112)) * rho / price
    )
    nxt = wire[np.searchsorted(sizes, states[-1])]
    value = np.broadcast_to(nxt, (B + 1, len(nxt)))
    tables = [None] * 3
    for i in (2, 1, 0):
        ns, ps, ind = levels[i]
        one, ok, best, empty = prices(1 / D[i], ps, b, B, rho)
        costs = value[:, ind]
        sums = np.cumsum(costs * ps, axis=2)
        base = one * sums[0, :, -1]
        value = np.tile(base, (B + 1, 1))
        output = [[] for _ in range(B + 1)]

        def consider(r, x, j):
            k = np.argmin(x, axis=1)
            v = x[np.arange(len(k)), k]
            good = v < value[r] - 1e-13 * np.maximum(value[r], 1e-15)
            value[r, good] = v[good]
            tg[good] = ns[k[good]]
            cnt[good] = j

        for r in range(1, B + 1) if i else [B]:
            tg = np.full_like(base, ns[-1], dtype=int)
            cnt = np.zeros_like(tg)
            hits = np.zeros_like(sums[0])
            # Keep one full window of headroom in the field for each
            # compulsory first-hit search after a completely empty scan.
            usable = min(r, (1 << NONCE_BITS[i]) // b - 1)
            for j in range(1, usable + 1):
                hits += sums[r - j] * ok[j - 1]
                # Strictly larger than the acceptance threshold, in reverse order.
                x = costs[r - j] * best[j]
                tail = np.cumsum(x[:, ::-1], axis=1)[:, ::-1]
                score = hits + empty[j] * sums[0, :, -1, None]
                score[:, :-1] += tail[:, 1:]
                consider(r, score, j)
            out = output[r]
            for used, n, j in zip(states[i][::-1], tg[::-1], cnt[::-1]):
                if not out or (n, j) != out[-1][1:]:
                    out.append((int(CAP - used), int(n), int(j)))
        tables[i] = output
    return value[B, 0], tables


def policy(t, r, left):
    seq = t[r]
    k = bisect_right(seq, (left, 10**9, 10**9))
    if not k:
        return left, 0
    return min(left, seq[k - 1][1]), seq[k - 1][2]


def sample(sizes, tables, B=RESERVE, b=WINDOW, count=100000, seed=174):
    """Independent trial times and order statistics. No wall-time calibration."""
    rng = np.random.default_rng(seed)
    r = np.full(count, B, dtype=np.int32)
    cost = np.zeros(count, dtype=float)
    used = np.zeros(count, dtype=np.int32)
    hist = []
    for i, t in enumerate(tables):
        choices = np.array([policy(t, u, CAP - s) for u, s in zip(r.tolist(), used.tolist())])
        limit = choices[:, 0]
        cap = choices[:, 1] * b
        n, p = zip(*LEVELS[i])
        p = np.array(p) / fsum(p)
        n = np.array(n)
        best = np.full(count, CAP)
        wait = np.zeros(count, dtype=np.int64)
        act = np.arange(count)
        while len(act):
            wait[act] += rng.geometric(1 / D[i], len(act))
            new = rng.choice(n, size=len(act), p=p)
            first = best[act] == CAP
            inside = wait[act] <= cap[act]
            keep = (first | inside) & (new < best[act])
            best[act[keep]] = new[keep]
            missed = ~inside
            empty = act[missed & first]
            r[empty] = 0
            fallback = act[missed & ~first]
            r[fallback] -= choices[fallback, 1]
            wait[fallback] = cap[fallback]
            passed = inside & (new <= limit[act])
            hit = act[passed]
            r[hit] -= ((wait[hit] + b - 1) // b).astype(np.int32)
            act = act[inside & ~passed]
        assert r.min() >= 0
        hist.append((wait.mean() / 1e6, (r == 0).mean()))
        cost += wait
        used += best.astype(np.int32)
    lens = FRONT + np.array(sizes)[np.searchsorted(sizes, used)]
    for x in extras:
        cost += rng.geometric(1 / x, count)
    return lens, cost * 1e-6, hist


def constants(tables):
    lines = [
        f"pub(super) const RESERVE: usize = {RESERVE};",
        f"const WINDOW: u64 = {WINDOW:_};",
        "type Rows = &'static [(u16, u16, u16)];",
    ]
    for i, t in enumerate(tables):
        assert all(w * WINDOW < (1 << NONCE_BITS[i]) for rows in t for _, _, w in rows)
        lines.extend(["", "#[rustfmt::skip]", f"const L{i}: [Rows; RESERVE + 1] = ["])
        for r, rows in enumerate(t):
            if not rows:
                lines.append("    &[],")
                continue
            assert rows == sorted(rows) and all(
                0 <= j <= r and 0 <= n <= rem <= CAP for rem, n, j in rows
            )
            lines.append("    &[")
            for k in range(0, len(rows), 5):
                lines.append("        " + ", ".join(map(str, rows[k : k + 5])) + ",")
            lines.append("    ],")
        lines.append("];")
    return "\n".join(lines) + "\n"


def audit(tables):
    src = ROOT / "prover/crates"
    lean = (ROOT / "lean/CompactBVerify.lean").read_text()
    params = (src / "fs6/src/params.rs").read_text()
    for body, prefix in [
        (lean, "def cutsBC : List Nat :="),
        (params, "pub const PB_COMPACT_CUTS: &[usize] = &"),
    ]:
        cuts = ast.literal_eval(body.split(prefix)[1].splitlines()[0].strip().rstrip(";"))
        assert tuple(cuts) == CUTS
    rust = (src / "r3core/src/open6/reserve.rs").read_text()
    assert rust.endswith(constants(tables))
    # Check the largest nontrivial threshold tables in each machine-code tier.
    # The row elements are little-endian triples of u16.
    data = {
        b"".join(struct.pack("<HHH", *row) for row in t)
        for level in tables
        for t in level
        if len(t) >= 10
    }
    assert data
    for version in ("v2", "v4p", "v4"):
        asm = (ROOT / "prover" / ("prover-" + version + ".s")).read_text()
        literals = set()
        for m in re.finditer(r'^\s*\.(ascii|asciz)\s+(".*")$', asm, re.M):
            if 58 <= len(m[2]) <= 5000:
                literals.add(ast.literal_eval("b" + m[2]) + (b"\0" if m[1] == "asciz" else b""))
        assert not (data - literals), (version, len(data - literals))
    print(
        "Cuts, generated Rust and", len(data), "large byte tables in all three assembly tiers agree."
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print", action="store_true")
    parser.add_argument("--count", type=int, default=200000)
    args = parser.parse_args()
    sizes = make(CUTS)
    value, tables = solve(sizes)
    if args.print:
        print(constants(tables), end="")
        return
    audit(tables)
    lens, w, hist = sample(sizes, tables, count=args.count)
    trial = np.exp(RATE * (w + (lens - CAP - FRONT + PENALTY * (lens >= 64112)) / PRICE))
    # Include the small independent waits for other grinds, which cancel
    # in the optimizer. The comparison is a sampling diagnostic.
    for cost in extras:
        value /= 1 + cost * expm1(-RATE * 1e-6)
    print(
        "Bellman value",
        round(value, 7),
        "sample",
        round(trial.mean(), 7),
        "standard error",
        round(trial.std() / np.sqrt(len(w)), 7),
    )
    print(
        "Mean wire bytes",
        round(lens.mean(), 2),
        "million trials",
        round(w.mean(), 3),
        "sd",
        round(w.std(), 3),
    )
    for n in sizes:
        print("bytes", n + FRONT, "mass", round((lens == n + FRONT).mean(), 6))
    for i, (avg, rate) in enumerate(hist):
        print("level", i, "million trials", round(avg, 3), "no reserve left", round(rate, 6))


if __name__ == "__main__":
    main()
