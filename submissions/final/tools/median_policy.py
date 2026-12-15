"""Model the short front with all ten decoder sizes and the nine search sizes.

Run python3 -B tools/median_policy.py from the entry directory, or pass
--entry /path/to/submissions/final. No prover or evaluator files are changed.
The main distribution assumes independent uniform draws and unlimited
search. Worker overshoot, non-query grinds and finite exhaustion are omitted.
The tail describes the three query searches. The score scenarios hold all
non-query time fixed. They are illustrative, not measured timings.
"""
import argparse
import json
import sys
from bisect import bisect_left, bisect_right
from collections import defaultdict
from functools import lru_cache
from math import exp, expm1, fsum, inf, log1p, prod, sqrt
from pathlib import Path

FRONT = 14732
SIZE_LIMIT = 73224  # strict, for the entire final proof
GOAL = 73223       # largest admissible wire size below SIZE_LIMIT
SCORE = 400000
PRICE = 66.0
RATE = .005
# The 570-byte reserve enforces the hard cap. Price every legal byte equally.
# Keep the parameter so the historical PR 359 objective can be recomputed.
TOP_PRICE = 0
M = 10**6


def fit(lengths, levels, costs, rate=RATE):
    """Independent Bellman search over sorted acceptance prefixes.

    The maximum permitted length is the starting budget. The exponential
    utility prices total query work and the shortest permitted encoding.
    """
    cap = lengths[-1]
    support = [[(n, p) for n, p in level if p > 1e-8] for level in levels]
    # A nonzero historical premium applies only to the bounded fit.
    # Keep the unrestricted ten-length reference unpenalized.
    values = [exp(rate * (k-cap+(TOP_PRICE if k == cap == GOAL-FRONT else 0))/PRICE)
              for k in lengths]

    @lru_cache(None)
    def best(i, remaining):
        if i == 3:
            return values[bisect_left(lengths, cap-remaining)], 0
        weight = expm1(-rate/M) * costs[i]
        total = 0.
        value, cutoff = inf, 0
        for size, p in support[i]:
            if size > remaining:
                break
            nxt = best(i+1, remaining-size)[0]
            if nxt >= value:
                break
            weight += p
            total += p*nxt
            if weight > 0:
                value, cutoff = total/weight, size
        return value, cutoff

    states = {cap}
    tables = []
    for i, level in enumerate(support):
        after = set()
        table = []
        for remaining in sorted(states):
            _, cutoff = best(i, remaining)
            if not cutoff:
                raise ValueError("unreachable fit")
            if not table or table[-1][1] != cutoff:
                table.append((remaining, cutoff))
            if i < 2:
                after.update(remaining-n for n, _ in level if n <= cutoff)
        tables.append(table)
        states = after
    return tables


def limit(table, remaining):
    k = bisect_right(table, (remaining, inf))
    return min(remaining, table[k-1][1]) if k else remaining


def survival(rates, n):
    """Exact P(sum of independent geometric waits > n) for distinct rates.

    Partial fractions of the probability-generating function. The three
    H19 rates are distinct on all reachable states. Test with a small law.
    """
    return fsum(exp(n * log1p(-r)) * prod(s/(s-r) for j, s in enumerate(rates)
                                          if j != i) for i, r in enumerate(rates))


def analyze(lengths, levels, costs, tables, per_million=.00491763):
    """Forward integration, including occupancy outcomes omitted during fitting."""
    cap = lengths[-1]
    sizes = defaultdict(float)
    paths = defaultdict(float)
    wires = defaultdict(float)
    minima = [1.0]*3
    means = [0.]*3
    joint = 0.

    @lru_cache(None)
    def accepted(i, rem):
        cutoff = limit(tables[i], rem)
        choices = [(n, p) for n, p in levels[i] if n <= cutoff]
        mass = fsum(p for _, p in choices)
        if not mass:
            raise ValueError((i, rem, cutoff))
        minima[i] = min(minima[i], mass)
        bins = defaultdict(float)
        for n, p in choices:
            key = FRONT + lengths[bisect_left(lengths, cap-rem+n)] if i == 2 else rem-n
            bins[key] += p/mass
        return mass/costs[i], tuple(bins.items())

    r0, opts0 = accepted(0, cap)
    means[0] = 1/(r0*M)
    for rem1, p0 in opts0:
        r1, opts1 = accepted(1, rem1)
        means[1] += p0/(r1*M)
        for rem2, p1 in opts1:
            r2, opts2 = accepted(2, rem2)
            mass = p0*p1
            means[2] += mass/(r2*M)
            rates = (r0, r1, r2)
            paths[rates] += mass
            mean = sum(1/r for r in rates)/M
            for wire, p2 in opts2:
                sizes[wire] += mass*p2
                wires[wire,rates] += mass*p2
                joint += mass*p2*wire*mean
    assert abs(fsum(sizes.values()) - 1) < 1e-10
    size = fsum(n*p for n, p in sizes.items())
    median = next(k for k in sorted(sizes) if fsum(p for n,p in sizes.items() if n<=k) >= .5)
    t2 = fsum(p * ((sum(1/r for r in rates))**2 + sum((1-r)/r**2 for r in rates))
              for rates,p in paths.items()) / M**2
    tail = {n: fsum(p*survival(rates, n*M) for rates,p in paths.items()) for n in [50,100,150,200]}

    def meets(wire, rates, fixed):
        if wire >= SIZE_LIMIT:
            return 0.
        # Strict score bound, including when the upper limit is an integer.
        from math import ceil
        n = ceil((SCORE/wire-fixed)*M/per_million)-1
        return 1-survival(rates,n) if n >= 3 else 0.

    scenarios = {t: fsum(p*meets(w,r,t) for (w,r),p in wires.items())
                 for t in [5.20, 5.25, 5.30, 5.325, 5.35, 5.375, 5.40, 5.45, 5.50]}
    return dict(mean_bytes=size, median_bytes=median, probability_at_goal=fsum(
        p for n,p in sizes.items() if n<=GOAL), wire_pmf=dict(sorted(sizes.items())),
        mean_query_M=sum(means), sd_query_M=sqrt(t2-sum(means)**2),
        mean_by_level_M=means, query_tail_over_M=tail, min_fit=minima,
        seconds_per_million_trials=per_million, joint_success_by_nonquery_s=scenarios,
        log10_attempt_exhaustion=[t*log1p(-p)/2.302585092994046
                                  for t,p in zip([256,4096,M], minima)],
        query_size_covariance=joint-sum(means)*size)


def compare(base, candidate, seconds=5.5, per_million=.00491763):
    """Illustrative cost calibration, adjustable without changing either policy."""
    fixed = seconds - base["mean_query_M"]*per_million
    def score(d):
        return ((fixed + per_million*d["mean_query_M"])*d["mean_bytes"]
                + per_million*d["query_size_covariance"])
    return dict(seconds_assumed=seconds, seconds_per_M=per_million,
                delta_ms=1000*per_million*(candidate["mean_query_M"]-base["mean_query_M"]),
                delta_expected_score=score(candidate)-score(base),
                delta_percent=100*(score(candidate)/score(base)-1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--entry", type=Path, default=Path.cwd())
    parser.add_argument("--tables", action="store_true")
    args = parser.parse_args()
    sys.path.insert(0, str(args.entry.resolve()/"tools"))
    import occupancy as occ
    lengths, _ = occ.policy(args.entry)
    assert occ.TARGET == GOAL and occ.FRONT == FRONT
    assert max(n + FRONT for n in occ.wire_lengths(args.entry)
               if n + FRONT < SIZE_LIMIT) == GOAL
    inputs = lengths, occ.LEVELS, occ.PAIRED
    tables = fit(*inputs)
    if args.tables:
        print(json.dumps(tables))
        return
    unrestricted = occ.wire_lengths(args.entry), occ.LEVELS, occ.PAIRED
    old = analyze(*unrestricted, fit(*unrestricted))
    new = analyze(*inputs, tables)
    print(json.dumps(dict(score_below=SCORE, bytes_below=SIZE_LIMIT,
                          seconds_below_by_wire={n: SCORE/n for n in new["wire_pmf"]},
                          unrestricted_refit=old, constrained=new, comparison=compare(old,new)), indent=2))


if __name__ == "__main__":
    main()
