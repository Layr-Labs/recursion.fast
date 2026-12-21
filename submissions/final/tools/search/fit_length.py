"""Fit one stop cut per reachable prefix length. Run beside dist*-188.tsv.

Usage: python3 fit_length.py TARGET PRICE MISS K0 K1 K2 OUTPUT.rs
PRICE is the byte price per million candidates. MISS is a byte surcharge
on exceeding TARGET. The inputs are length histograms from dist.rs.
"""
import bisect
import itertools
import math
from pathlib import Path
import sys

FRONT = 9635
ROW = 188
COST = (10.05211154, 11.77199399, 0.19032911)  # M candidates per valid draw, from dp.py


class Level:
    def __init__(self, i, cap, price):
        data = Path(f'dist{i}-{ROW}.tsv').read_text().splitlines()
        pairs = [tuple(map(int, line.split())) for line in data]
        self.x, counts = zip(*pairs)
        assert all(b > a for a, b in zip(self.x, self.x[1:]))
        assert cap > 0 and min(counts) > 0
        n = sum(counts)
        self.p = [c / n for c in counts]
        self.cost = price * COST[i]
        # For a cut after the first j support values, F[j] is the probability
        # of accepting a draw immediately. D[j] is the expected draw count.
        f = [c / n for c in itertools.accumulate(counts, initial=0)]
        self.draws = [cap] + [-math.expm1(cap * math.log1p(-v)) / v for v in f[1:-1]] + [1.]
        # If none passes the size cut, the minimum of all cap draws is used.
        # Its mass above the cut is the unconditional minimum law there.
        survival = [(1. - v)**cap for v in f]
        self.mass = [a - b for a, b in zip(survival, survival[1:])]

    def fit(self, future):
        """Exhaust all constant cuts for this prefix, including no early exit."""
        # At any size below the cut, the selected probability is the one-draw
        # mass times D[j]. Above it, use the minimum law. Prefix/suffix sums
        # make scoring *all* cuts linear in the number of distinct lengths.
        prefix = self.cost
        suffix = sum(m * g for m, g in zip(self.mass, future))
        best, cut = self.draws[0] * prefix + suffix, self.x[0] - 1
        for x, p, m, d, g in zip(self.x, self.p, self.mass, self.draws[1:], future):
            prefix += p * g
            suffix -= m * g
            cost = d * prefix + suffix
            if cost < best:
                best, cut = cost, x
        return best, cut


def fit(target, price, miss, caps):
    a, b, c = [Level(i, cap, price) for i, cap in enumerate(caps)]
    budget = target - FRONT
    # One subproblem per distinct count of lengths that fit the remaining bytes.
    last = [c.fit([x + (miss if i >= j else 0) for i, x in enumerate(c.x)])
            for j in range(len(c.x) + 1)]
    lo, hi = c.x[0] - 1, c.x[-1]
    by_left = [last[bisect.bisect_right(c.x, r)] for r in range(lo, hi + 1)]
    v = [x[0] for x in by_left]
    middle = [b.fit([y + v[min(hi, max(lo, budget - x - y)) - lo] for y in b.x])
              for x in a.x]
    _, t0 = a.fit([x + pair[0] for x, pair in zip(a.x, middle)])
    # Use the nearest lower observed first-level length in histogram gaps.
    t1 = [middle[bisect.bisect_right(a.x, x) - 1][1]
          for x in range(a.x[0], a.x[-1] + 1)]
    t2 = [pair[1] for pair in by_left]
    return t0, a.x[0], t1, lo, t2


def generate(target, price, miss, caps, output):
    t0, base1, t1, base2, t2 = fit(target, price, miss, caps)
    args = ' '.join(map(str, (target, price, miss, *caps)))
    def table(name, vals):
        rows = ['    ' + ', '.join(map(str, vals[i:i+16])) + ',' for i in range(0, len(vals), 16)]
        return f'static {name}: [u16; {len(vals)}] = [\n' + '\n'.join(rows) + '\n];'
    Path(output).write_text(f"""//! Size policy for the three opening batches of the final proof.
//! Generated with `tools/search/fit_length.py {args} search.rs`.
//! Each cut optimizes the actual fixed-cut rule with recall at the level cap.
//! TARGET is a soft objective. A longer valid opening is always allowed.
//! Only lengths enter the tables. All verification settings are unchanged.

pub const ROW0: usize = {ROW};
pub const TARGET: usize = {target};
pub const PAYLOAD_TARGET: usize = TARGET - {FRONT};
pub const TRIES: [usize; 3] = {list(caps)};
const L0_STOP: usize = {t0};
const L1_BASE: usize = {base1};
{table('L1_STOP', t1)}
const L2_BASE: usize = {base2};
{table('L2_STOP', t2)}

/// How many bytes to accept immediately, given the payload already encoded.
pub fn stop(tree: usize, used: usize) -> usize {{
    match tree {{
        0 => L0_STOP,
        1 => usize::from(L1_STOP[used.saturating_sub(L1_BASE).min(L1_STOP.len() - 1)]),
        _ => {{
            let left = PAYLOAD_TARGET.saturating_sub(used);
            usize::from(L2_STOP[left.saturating_sub(L2_BASE).min(L2_STOP.len() - 1)])
        }}
    }}
}}
""")
    print(args, t0, min(t1), max(t1), min(t2), max(t2), flush=True)


if __name__ == '__main__':
    if len(sys.argv) != 8:
        sys.exit(__doc__)
    generate(int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]),
             tuple(map(int, sys.argv[4:7])), sys.argv[7])
