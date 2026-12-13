"""rf-l67 paired model. Refit with --fit, vary placement cost with --overhead-ms.

The common rf-l66 fit includes 9a33f0c0 and 7d9ecb06. Its page counter was calibrated on
128-word runs. Compare small-piece costs by the batch actually produced.
For the changed B phases the 16-pair local means give (ms)
    witness 0 + typed 0.4375 + batch (-0.3750) + rounds 0.3529 + 0.0683.
Use a 1 ms charge after dropping the batch credit and rounding up. Count
neither luck in search nor timing shifts of unchanged P17S work. The last
scenario extrapolates the old page-run coefficient for sensitivity only.
All costs are forecasts. No official CPU timing is available for this tree.
"""
import argparse
from pathlib import Path
import expect61 as occ

BASE_MS = 6473.273395
SEARCH_MS = 4.902117  # per million trials
BASE_BYTES = 74370.9561
BASE_WORK = 16.168424
BASE_COV = 97.80681
ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fit', action='store_true')
    parser.add_argument('--overhead-ms', type=float, default=1.0)
    a = parser.parse_args()
    occ.LEVELS = [occ.geometry(23, 35, 256), *occ.LEVELS[1:]]
    # Reproduce the actual stopping table fit. The later rf-l66 judgment
    # updates the forecast below. Its effect on reoptimizing is 0.023 points.
    if a.fit:
        occ.refit(ROOT, caps=range(59560, 59980, 28),
                  trial_price=74091 * 4.91763 / (6455.373 * 1e6))
    size, trials, variance, cov = occ.evaluate('rf-l67', occ.policy(ROOT))
    def score(ms, length, covariance):
        return (ms * length + covariance * SEARCH_MS) / 1000
    base = score(BASE_MS, BASE_BYTES, BASE_COV)
    delta = (trials - BASE_WORK) * SEARCH_MS
    print('rf-l66 P %.6f bytes %.4f E[score] %.2f' % (BASE_MS / 1000, BASE_BYTES, base))
    for overhead in [0, a.overhead_ms, 3, 5, (3126 - 391) * 1.28294 / 200]:
        ms = BASE_MS + delta + overhead
        result = score(ms, size, cov)
        print('rf-l67 extra %.4f ms P %.6f bytes %.4f E[score] %.2f gain %.2f' %
              (overhead, ms / 1000, size, result, base - result))
    limit = (base - 1500 - score(BASE_MS + delta, size, cov)) * 1000 / size
    print('1500-point overhead limit %.4f ms, final search SD %.2f ms' %
          (limit, variance**.5 * SEARCH_MS))


if __name__ == '__main__':
    main()
