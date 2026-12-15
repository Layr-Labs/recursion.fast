#!/usr/bin/env python3
"""Audit the projected H19 search and model the strict 400,000 / 73,224 targets.

Run python3 -IB tools/projected_risk.py . from submissions/final. This writes
JSON to stdout. Conditional on independent uniform positions and PoW outcomes,
finite risk for the three adaptive queries uses exact integer occupancy counts.
It excludes other grinds, including the three short G1 runs. Timing uses the
entry's rounded occupancy distribution and ignores overshoot and scheduling
variation.
"""
import argparse
import json
import re
import sys
from bisect import bisect_left
from collections import Counter, defaultdict
from decimal import Decimal, localcontext, MIN_EMIN, ROUND_CEILING
from functools import cache
from math import comb, exp, fsum, isclose, log1p, prod
from pathlib import Path

TARGET = 400_000
SIZE = 73_224
GEOMETRY = ((23, 35, 236), (22, 24, 256), (21, 17, 496))
RATES_NS_M = (4_250_000, 4_917_630, 5_750_000)
FIXED_MS = (5150, 5200, 5250, 5300, 5325, 5350, 5375, 5400, 5425, 5450, 5475)


def capture(pattern, text):
    found = re.findall(pattern, text)
    assert len(found) == 1, pattern
    return found[0]


def constraints(root):
    read = lambda path: (root / "prover/crates" / path).read_text()
    p = read("fs6/src/params.rs")
    d = read("fs6/src/diet.rs")
    opening = read("r3core/src/open6.rs").split("fn compact_level_budget(", 1)[1].split("if fs6::params::B_DRAWS", 1)[0]
    q = capture(r"(?s)const PB_POW_FOLDG: PbPow = PbPow \{.*?query: \[([^]]+)\]", p)
    thresholds = [int(n) for n in q.split(",")]
    assert "l[i].grind_query = crate::codec::t_ceil_bits(PB_POW.query[i]);" in p
    assert "t.leading_zeros() + 1" in read("fs6/src/codec.rs")
    g = [65 - t.bit_length() for t in thresholds]
    # `narrow` (params B_NARROW, on): one width per level, 29/28/28 bits instead of 30
    query = capture(r'(?s)pub fn wire_nonce_bits\(.*?if n\.query \{.*?"6\.6L0" => (\d+),\s*"6\.6L1" => (\d+),\s*_ => (\d+),', d)
    widths = [int(w) for w in query]
    assert g == [24, 21, 20]
    attempts = [int(capture(r"return \([\d_]+, ([\d_]+)\);", opening))]
    attempts.extend(int(capture(rf"\(L{k}, ([\d_]+)\)", opening)) for k in (1, 2))
    assert attempts == [256, 4096, 1_000_000] and widths == [29, 28, 28]
    return thresholds, widths, attempts


@cache
def trie(height, d):
    """Count d-element subsets of the leaves by their number of siblings.

    If f parents have two occupied children the parent set has d-f elements.
    Choose f of those parents to split, and the orientation of each singleton.
    """
    if height == 0:
        assert d == 1
        return {0: 1}
    bins = Counter()
    for f in range(max(0, d-(1 << (height-1))), d//2+1):
        singles = d-2*f
        ways = comb(d-f, f) << singles
        for s, count in trie(height-1, d-f).items():
            bins[s+singles] += ways * count
    assert sum(bins.values()) == comb(1 << height, d)
    return bins


def counts(height, queries, length):
    # Onto maps from ordered draws to each concrete d-element subset.
    onto = [1] + [0]*queries
    for j in range(1, queries+1):
        for d in range(j, 0, -1):
            onto[d] = d * (onto[d] + onto[d-1])
        onto[0] = 0
    bins = Counter()
    for d in range(1, queries+1):
        for siblings, n in trie(height, d).items():
            bins[d*length + (228*siblings+7)//8] += n*onto[d]
    total = 1 << (height*queries)
    assert sum(bins.values()) == total
    return bins, total


def no_success(successes, total, trials):
    """Upward-round the exact failure probability by repeated squaring."""
    assert 0 < successes < total
    factor = Decimal(total - successes) / Decimal(total)
    z = Decimal(1)
    while trials:
        if trials & 1:
            z *= factor
        trials >>= 1
        if trials:
            factor *= factor
    return z


def exhaustion(occ, model, tables, actual, cap, constraints):
    thresholds, widths, attempts = constraints
    # Before the first miss, every level spends at most its cutoff. Bound
    # the following level on a superset of attainable remaining budgets.
    low = cap
    risks = []
    with localcontext() as ctx:
        ctx.prec, ctx.rounding, ctx.Emin = 40, ROUND_CEILING, MIN_EMIN
        upper = Decimal(0)
        for i, shape in enumerate(GEOMETRY):
            budgets = range(low, cap+1)
            cuts = [actual[i](r) for r in budgets]
            assert all(0 < c <= r and c == model.limit(tables[i], r) for r, c in zip(budgets, cuts))
            floor = min(cuts)
            low = min(r-c for r, c in zip(budgets, cuts))
            exact, total = counts(*shape)
            good = sum(n for size, n in exact.items() if size <= floor)
            assert all(isclose(exact[k]/total, p, rel_tol=1e-12) for k, p in occ.LEVELS[i])
            seen = dict(occ.LEVELS[i])
            assert sum(n for k, n in exact.items() if k not in seen)*10**18 < total
            # One bound for no fit among the first K PoW hits and another
            # for no fitting hit before the encodable nonce space ends.
            tries = no_success(good, total, attempts[i])
            width = no_success(good*thresholds[i], total << 64, 1 << widths[i])
            upper += tries + width
            risks.append(dict(level=i, min_cut=floor, min_fit=good/total,
                              tries=attempts[i], bits=widths[i],
                              tries_miss_upper=f"{tries:.6E}", nonce_miss_upper=f"{width:.6E}"))
        return dict(levels=risks, union_upper=f"{upper:.6E}")


def mixture(occ, lengths, actual):
    """Use the actual embedded stopping rules, with three independent geometric
    waiting times conditional on the final length and previous accepted costs.
    Collect coefficients of the three survival exponentials for fast evaluation.
    """
    cap = lengths[-1]

    @cache
    def accepted(i, rem):
        choices = [(n, p) for n, p in occ.LEVELS[i] if n <= actual[i](rem)]
        mass = fsum(p for _, p in choices)
        by_cost = defaultdict(float)
        for cost, p in choices:
            key = rem-cost if i < 2 else occ.FRONT + lengths[bisect_left(lengths, cap-rem+cost)]
            by_cost[key] += p/mass
        return mass/occ.PAIRED[i], by_cost

    pmf = Counter()
    coeffs = defaultdict(list)
    a, first = accepted(0, cap)
    for rem1, p1 in first.items():
        b, second = accepted(1, rem1)
        for rem2, p2 in second.items():
            c, last = accepted(2, rem2)
            rates = (a, b, c)
            assert len(set(rates)) == 3
            for size, p3 in last.items():
                p = p1*p2*p3
                pmf[size] += p
                for r in rates:
                    coeffs[size, r].append(p * prod(s/(s-r) for s in rates if s != r))
    assert set(pmf) == {72902, 73017, 73102, 73215, 73302, 73358, 73443, 73557, 73643, 73757}
    assert max(pmf) < SIZE
    assert isclose(fsum(pmf.values()), 1., abs_tol=1e-12)
    terms = [(size, log1p(-r), fsum(weights)) for (size, r), weights in coeffs.items()]

    def success(fixed_ns, rate_ns_m):
        # (fixed_ns + trials * rate_ns_m / 10^6) * bytes < TARGET * 10^9.
        # Integer arithmetic also excludes an exact tie.
        stops = {size: (TARGET * 10**15 - fixed_ns * size * 10**6 - 1) // (size * rate_ns_m) for size in pmf}
        value = fsum(coef * (1-exp(stops[size]*lr)) for size, lr, coef in terms if stops[size] >= 3)
        assert -1e-10 <= value <= 1+1e-10
        return max(0., min(value, 1.))

    return success


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("entry", type=Path)
    args = parser.parse_args()
    root = args.entry.resolve()
    sys.path.insert(0, str(root / "tools"))
    import median_policy as model
    import occupancy as occ
    assert (model.SCORE, model.SIZE_LIMIT) == (TARGET, SIZE)
    lengths, actual = occ.policy(root)
    assert lengths == [58035, 58149, 58234, 58291, 58348, 58405, 58434, 58462, 58491]
    assert (occ.FRONT, occ.RESERVE, occ.TARGET) == (14696, 0, 73757)
    limits = constraints(root)
    assert occ.PAIRED == [2**64/t for t in limits[0]]
    tables = model.fit(lengths, occ.LEVELS, occ.PAIRED)
    risk = exhaustion(occ, model, tables, actual, lengths[-1], limits)
    success = mixture(occ, lengths, actual)
    results = {}
    for rate in RATES_NS_M:
        ref = model.analyze(lengths, occ.LEVELS, occ.PAIRED, tables, rate/1e9)
        for seconds, expected in ref["joint_success_by_nonquery_s"].items():
            assert abs(success(round(seconds*1e9), rate)-expected) < 1e-9
        probs = {ms: round(success(ms*10**6, rate), 6) for ms in FIXED_MS}
        assert list(probs.values()) == sorted(probs.values(), reverse=True)
        fixed = {}
        for percent in [50, 75, 90, 95]:
            lo, hi = 0, 6_000_000_000
            while hi-lo > 1:
                mid = (lo+hi)//2
                if success(mid, rate) >= percent/100:
                    lo = mid
                else:
                    hi = mid
            fixed[percent] = round(lo / 1e6, 3)
        results[rate/1e6] = dict(success_by_nonquery_ms=probs, nonquery_ms_by_success_pct=fixed)
    print(json.dumps(dict(
        max_seconds_exclusive={n: TARGET/n for n in ref["wire_pmf"]},
        probability_by_size=ref["wire_pmf"], mean_query_M=ref["mean_query_M"], sd_query_M=ref["sd_query_M"],
        by_ms_per_million=results, adaptive_query_exhaustion=risk,
    ), indent=2))


if __name__ == "__main__":
    main()
