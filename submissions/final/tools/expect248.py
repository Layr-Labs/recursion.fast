"""Stopping policy for 248-byte first-level rows on l48 (tightA) with a hard length limit.

Uses the l58 occupancy and stopping model of expect61.py with the l48 (91867a02) WHIR grind thresholds
(`fs6::params::PB_POW_FOLDG`) and 31 sent words per distinct first-level position. The payload ceiling is chosen
so that every admissible final length is at most LIMIT bytes (front 14,767 + ceiling <= LIMIT); among those
ceilings the refit keeps the one with the smallest expected time-weighted product, as expect61.refit does.

  python3 -B tools/expect248.py            # evaluate the deployed tables
  python3 -B tools/expect248.py --fit      # regenerate the tables (prints them) for --limit
  python3 -B tools/expect248.py --check    # assert the deployed tables equal the refit
All draws are independent. Work counts through the winning nonce, neglecting parallel overshoot and rare
search exhaustion.
"""
import argparse
import re
from pathlib import Path

import expect61 as occ

ROOT = Path(__file__).resolve().parents[1]
FRONT = 14767
# l48 tightA thresholds (`PB_POW_FOLDG`): query, fold (6, 4, 5 rounds) and batch.
QUERY = (1_674_810_268_376, 11_782_800_016_605, 31_908_386_740_755)
FOLD = (4_503_599_627_370_496, 4_504_856_562_795_383, 4_961_850_926_681_788)
BATCH = 1_356_948_387_095_070
SEARCH_MS = 4.902117   # per million trials (rf-l66 calibration)
T_MS = 6318.170923     # 91867a02 official P_total
B_MEAN = 74047.18      # 91867a02's published policy mean


def setup():
    occ.LEVELS = [occ.geometry(23, 35, 248), occ.geometry(22, 24, 256), occ.geometry(21, 17, 496)]
    occ.PAIRED = [2**64 / t for t in QUERY]
    occ.EXTRA = [2**64 / t for t, n in zip((*FOLD, BATCH), (6, 4, 5, 1)) for _ in range(n)] + [1] * 3


def tables_text(lengths, runs):
    cap = lengths[-1]
    cuts = [cap - x for x in reversed(lengths)]
    def fmt(rs):
        items = ['(%d, %d)' % r for r in rs]
        return '\n'.join('            ' + ', '.join(items[k:k + 6]) + ',' for k in range(0, len(items), 6))
    return cap, cuts, runs[0][0][1], fmt(runs[1]), fmt(runs[2])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--fit', action='store_true')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--limit', type=int, default=73871)
    ap.add_argument('--span', type=int, default=420)
    a = ap.parse_args()
    setup()
    price = B_MEAN * SEARCH_MS / (T_MS * 1e6)
    top = a.limit - FRONT
    if a.fit or a.check:
        lengths, runs = occ.refit(None, caps=range(top - a.span, top + 1, 28), trial_price=price)
        if lengths[-1] > top:
            raise SystemExit('ceiling above the limit')
        cap, cuts, first, l1, l2 = tables_text(lengths, runs)
        if a.check:
            assert lengths == occ.policy(ROOT)[0], (lengths, occ.policy(ROOT)[0])
            rust = (ROOT / 'prover/crates/r3core/src/open6.rs').read_text()
            assert f'return ({first:_}, 256)' in rust
            for i in (1, 2):
                body = rust.split(f'const L{i}:')[1].split('= &[')[1].split('];')[0]
                assert runs[i] == [(int(x), int(y)) for x, y in re.findall(r'\((\d+), (\d+)\)', body)]
            print('Verified payload endpoints', lengths, 'runs', *map(len, runs))
        else:
            print('payloadBytes', cap, 'max length', FRONT + cap)
            print('cutsBC', cuts)
            print('first', first)
            print('L1:\n' + l1)
            print('L2:\n' + l2)
            return
    size, trials, variance, cov = occ.evaluate('248-B rows', occ.policy(ROOT))
    lengths = occ.policy(ROOT)[0]
    print('lengths', FRONT + lengths[0], '..', FRONT + lengths[-1], 'E trials M %.4f' % trials,
          'extra vs l48 (16.945 M) %.3f M = %.1f ms EPYC' % (trials - 16.945, (trials - 16.945) * SEARCH_MS))


if __name__ == '__main__':
    main()
