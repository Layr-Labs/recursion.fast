"""Reproduce the three per-level limits in prover-src/crates/fs6/src/search.rs."""
from pathlib import Path
import sys


# A passing draw has probability t / 2^64. This only prices the next draw.
THRESHOLDS = [1482313335263, 17786047535697, 15811251098380]
PRICE_PER_MILLION = 45


def fit(path, t):
    rows = [tuple(map(int, r.split())) for r in path.read_text().splitlines()]
    assert rows == sorted(rows)
    n = sum(freq for _, freq in rows)
    assert n == 1_000_000
    best = None
    count = total = 0
    for b, freq in rows:
        # E[max(b-X,0)] is monotone in b. Stop when it costs at least this
        # much to draw again. Compare rational numbers by cross multiplication.
        gain_numerator = b * count - total
        if gain_numerator * t * 1_000_000 > n * PRICE_PER_MILLION * (1 << 64):
            break
        best = b
        count += freq
        total += b * freq
    assert best is not None
    return best


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    print([fit(directory / f"dist{i}-300.tsv", t) for i, t in enumerate(THRESHOLDS)])
