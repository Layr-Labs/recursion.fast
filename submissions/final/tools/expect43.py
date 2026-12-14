"""C43 stopping policy: rf-l68's occupancy model (expect61) at 232-byte first-level rows.

C43 sends four first-level coordinates as 32-bit subfield symbols and five zero lanes, so a distinct
first-level row costs 232 bytes instead of 256. The model reproduces rf-l68's own tables at 256 bytes
(cap 59,732, T0 26,402, 74,090.96 B, 16.17 M trials). The Lean decoder budget (Subfield32Budget,
sizeIR <= 784,000) admits ten proof sizes, as in 04a39151, so the fit uses ten cut points. Payload caps are
searched up to 58,597 so that every proof is at most 73,361 bytes (0.995 x the live leader's 73,730 at freeze time);
the unconstrained optimum (caps up to 59,200) is cap 58,892, mean 73,257.0 B at 16.24 M trials.

  python3 tools/expect43.py          evaluate the deployed policy
  python3 tools/expect43.py --fit    refit and check the deployed Rust and Lean tables
"""
import argparse
from pathlib import Path
import expect61 as occ

ROOT = Path(__file__).resolve().parents[1]
PRICE = 74091 * 4.91763 / (6455.373 * 1e6)  # rf-l67/68's bytes per nonce trial


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--fit', action='store_true')
    a = parser.parse_args()
    occ.LEVELS = [occ.geometry(23, 35, 232), *occ.LEVELS[1:]]
    occ.NCUTS = 10
    occ.INIT_CUTS = (648, 534, 449, 363, 306, 249, 192, 107, 50, 0)
    if a.fit:
        occ.refit(ROOT, caps=range(58450, 58598, 4), trial_price=PRICE)
    occ.evaluate('C43', occ.policy(ROOT))


if __name__ == '__main__':
    main()
