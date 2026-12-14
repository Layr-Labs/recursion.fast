"""H19 cost sensitivity. Use python3 -B tools/expect80.py /path/to/llvm-mca-21."""
from pathlib import Path
import sys

import mca80
import occupancy


def main():
    root = Path(__file__).resolve().parents[1]
    gross = mca80.compare(root / 'prover' / 'prover-v4.s', sys.argv[1])
    size, _, _, cov = occupancy.evaluate('H19', occupancy.policy(root))
    # The baseline is a single official observation. The expected proof
    # size replaces its particular draw. The correction is in byte-seconds.
    base = 5.555653800955042
    def score(t):
        return t * size + cov / 196.7
    print('bd934d43 E[P] %.6f E[bytes] %.3f E[score] %.1f' % (base, size, score(base)))
    # A prior for related C44 machine changes gave 48 ms against 2e779cd9.
    # Discount it by half for H19. Double the older 10 ms charge for
    # plan + decode overhead since H19 has twice as many data-tree layers.
    for other in (0, 24, 48):
        for frac in (.25, .5, .75):
            delta = (other + gross * frac - 20) / 1000
            p = base - delta
            print('rf-l80 other %d ms, transfer %.0f%% E[P] %.6f E[bytes] %.3f E[score] %.1f gain %.1f'
                  % (other, frac * 100, p, size, score(p), delta * size))


if __name__ == '__main__':
    main()
