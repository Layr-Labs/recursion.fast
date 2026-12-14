"""Recompute our ten length buckets for the single-draw H19 terminal of PR #306."""
from pathlib import Path
from math import inf, fsum
from ast import literal_eval
import re
from occupancy import SHAPE, worst, distribution

def fit(mass, cap, count):
    # Dynamic programming over sorted payload lengths. The cost of grouping
    # i..j is the probability-weighted amount of zero padding up to value j.
    # Retain the proven worst case explicitly even when its mass rounds to 0.
    values = sorted({v for v,p in mass.items() if p>1e-12} | {cap})
    n = len(values)
    p, s = [0.0], [0.0]
    for v in values:
        p.append(p[-1]+mass[v])
        s.append(s[-1]+mass[v]*v)
    assert abs(p[-1]-1) < 1e-7
    assert values[-1] == cap
    prev = [0.0]+[inf]*n
    trace = []
    for _ in range(count):
        curr, cuts = [inf], [0]
        for j, v in enumerate(values, 1):
            best, k = min((prev[i]+v*(p[j]-p[i])-(s[j]-s[i]), i) for i in range(j))
            curr.append(best)
            cuts.append(k)
        prev = curr
        trace.append(cuts)
    limits = []
    for row in reversed(trace):
        limits.append(cap-values[n-1])
        n = row[n]
    assert n == 0
    return limits, prev[-1]/p[-1]

def main():
    root = Path(__file__).resolve().parents[1]
    costs = [worst(*g) for g in SHAPE]
    assert costs == [38247,24548,21959]
    cap = sum(costs)
    mass = distribution()
    mean = fsum(x*p for x,p in mass.items())/fsum(mass.values())
    print('Opening maxima', costs, 'capacity', cap)
    for count in (1,3,5,10):
        cuts, pad = fit(mass, cap, count)
        print(count, 'lengths, mean padding', round(pad,2), 'mean proof', round(14764+mean+pad,2))
    print('Cuts',cuts)
    for file in ('lean/R15Terminal.lean','lean/CompactBVerify.lean'):
        src = (root/file).read_text()
        assert literal_eval(re.search(r'def cutsBC : List Nat := (\[.*?\])',src)[1]) == cuts
    params=(root/'prover/crates/fs6/src/params.rs').read_text()
    assert literal_eval(re.search(r'PB_COMPACT_CUTS: .*?B_VARLEN \{ &(\[.*?\])',params)[1])==cuts
    assert '84_754' in params and 'PB_L0_OMIT: usize = if B_SWAP { 128 }' in params
    print('Rust and Lean tables agree.')

if __name__ == '__main__':
    main()
