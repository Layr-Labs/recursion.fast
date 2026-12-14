"""Paired estimate for the four-level P17S ladder against rf-l63.

Run python3 -B tools/expect65.py from the entry. The child proof length
affects feasibility. Only the compact B length enters the expectation.
The rates are calibration assumptions. The counts are for full trees.
"""
import argparse
from expect63 import CHILD, RATE, costs, model

# Height, log cap, hashed leaf bytes, transform width, log message rows
NEW = [(20, 7, 368, 48, 18), (17, 6, 512, 64, 13),
       (15, 6, 256, 32, 9), (13, 5, 256, 32, 5)]
BASE_MS = 6632.2248
CHILDREN = 16


def trials(query, ood, folds, tail):
    return (sum(1 << g for g in (*query, *ood)) + (1 << 12)
            + folds * (1 << 10) + tail * (1 << 2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hash-rate', type=float, default=244.,
                        help='marginal million commitment permutations/s')
    parser.add_argument('--extra-ms', type=float, default=1.,
                        help='stream overhead divided by 16, milliseconds')
    args = parser.parse_args()
    if args.hash_rate <= 0:
        parser.error('hash rate must be positive')
    hashes, butterflies = costs(CHILD)
    new_h, new_b = costs(NEW)
    old_g = trials([17, 13, 14, 16, 13], [15, 14, 15, 16, 13], 22, 2)
    new_g = trials([16, 15, 14, 13], [15, 15, 14, 14], 19, 5)
    assert (hashes - new_h, butterflies - new_b, old_g - new_g) == (769952, 23068672, 166900)
    mean, _, _, covariance = model.evaluate('same B policy', model.policy(model.F))
    baseline = BASE_MS * mean / 1000 + covariance * 1000 / RATE
    print('P17S hashes, butterflies, expected searches')
    print('rf-l63', hashes, butterflies, old_g)
    print('rf-l65', new_h, new_b, new_g)
    print('E[final bytes] %.5f    rf-l63 E[score] %.3f' % (mean, baseline))
    print('Mhash/s  overhead/child ms  saved ms  E[P] s      E[score]  gain')
    for rate in sorted({196.7, 244., 300., args.hash_rate}):
        gross = (hashes - new_h) / (rate * 1000) + (old_g - new_g) / RATE
        for overhead in sorted({0., 1., 2., args.extra_ms}):
            saved = CHILDREN * (gross - overhead)
            gain = saved * mean / 1000
            label = ' *' if (rate, overhead) == (args.hash_rate, args.extra_ms) else ''
            print('%7.1f  %17.3f  %8.3f  %.7f  %9.2f  %.2f%s' %
                  (rate, overhead, saved, (BASE_MS - saved) / 1000, baseline - gain, gain, label))
        print('At 2500 points, overhead per child is %.4f ms' %
              (gross - 2500000 / (mean * CHILDREN)))


if __name__ == '__main__':
    main()
