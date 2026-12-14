"""C44 stopping policy: rf-l68's occupancy model (expect61) at 228-byte first-level rows.

C44 sends five first-level coordinates as 32-bit subfield symbols and five zero lanes, so a distinct
first-level row costs 228 bytes instead of 256 (C43: 232). The terminal geometry is rf-l68's, unchanged in rf-l72. The model reproduces rf-l68's own tables at 256 bytes
(cap 59,732, T0 26,402, 74,090.96 B, 16.17 M trials). The Lean decoder budget (Subfield32Budget,
sizeIR <= 784,000) admits ten proof sizes, as in 04a39151, so the fit uses ten cut points. Payload caps are
searched from 58,560 to 58,594 so that every proof is at most 73,361 bytes (0.995 x rf-l72's 73,730); the
deployed fit is cap 58,581 (largest proof 73,348 B), mean 73,081.05 B at 17.09 M trials. The unconstrained
optimum (caps up to 59,000) is near cap 58,780, mean 73,121 B at 16.18 M trials.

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
    occ.LEVELS = [occ.geometry(23, 35, 228), *occ.LEVELS[1:]]
    occ.NCUTS = 10
    occ.INIT_CUTS = (648, 534, 449, 363, 306, 249, 192, 107, 50, 0)
    if a.fit:
        occ.refit(ROOT, caps=range(58560, 58595), trial_price=PRICE)
    occ.evaluate('C44', occ.policy(ROOT))


if __name__ == '__main__':
    main()
