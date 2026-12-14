"""Scenario accounting for identical-transcript sponge block sharing
and the P17S gathered transform.

Run python3 -B tools/expect63.py from the submission root. The commitment
and search prices are inherited from expect62. The split of the old time
across the remaining phases is illustrative, not an EPYC profile.
"""
import argparse
from pathlib import Path
import expect61 as model

RATE = model.rate / 1000  # trials/ms
N = 1 << 23
# (height, cap depth, authenticated bytes, transform width, message log)
CHILD = [(20, 7, 368, 48, 18), (18, 6, 256, 32, 14), (17, 6, 256, 32, 10),
         (15, 6, 256, 32, 6), (12, 6, 256, 32, 2)]
FINAL = [(23, 0, 368, 36, 17), (22, 0, 256, 32, 13), (21, 0, 512, 64, 8)]


def costs(levels):
    hashes = butterflies = 0
    for h, cap, width, cols, log in levels:
        # The keyed message includes 32 bytes, plus the delimiter.
        hashes += (2 + (width + 32) // 136) * (1 << h) - (1 << cap)
        butterflies += log * cols << (h - 1)
    return hashes, butterflies


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--tree-ms', type=float, default=178)
    ap.add_argument('--unpacked-ms', type=float, default=46)
    ap.add_argument('--transfer', type=float, default=.75)
    ap.add_argument('--witness-ms', type=float, default=0,
                    help='net witness saving per child, negative for a regression')
    ap.add_argument('--ntt-transfer', type=float, default=.5,
                    help='fraction of the average butterfly price saved in local scratch')
    ap.add_argument('--drain-ms', type=float, default=3.2,
                    help='added transpose and scatter cost over the whole stream')
    ap.add_argument('--tree-penalty', type=float, default=0,
                    help='possible unrelated slowdown per tree in ms')
    ap.add_argument('--wave33', type=Path, help="GumbiiDigital 23b777e2 submissions/final")
    a = ap.parse_args()
    z, w, _, c = model.evaluate('unchanged policy', model.policy(model.F))
    enc50 = 413.9 - 5 * N / RATE
    sweep = 36 * 8 * N / 750e6
    short = (N + (1 << 21)) / 64 * 3 / RATE
    delta = enc50 * 10 / 50 - 8 + sweep + short
    old = 6867 + ((w - 34.860144) * 1e6 - 16 * (238592 + 524288)) / RATE - delta
    base = old * z / 1000 + c * 1000 / RATE
    h, b = costs(CHILD)
    f, d = costs(FINAL)
    print('P17S and B permutations, butterflies', (h, b), (f, d))
    # Inventory only. The total is fixed by expect62, so uncertain
    # reallocations between unchanged phases cancel in paired forecasts.
    prices = {
        'data tree GKR and openings': 16 * a.tree_ms,
        'commitment hashing': (16*h + f) / RATE,
        'commitment encoding/movement': (16*b+d)*enc50/(50*17*N/2) + 8 - sweep,
        'witness generation': 16*35 + 10,
        'typed verifier and minibuses': 16*20 + 30,
        'sponge GKR and openings': 16*13 + a.unpacked_ms,
        'search (ideal trials)': (16*482016 + w*1e6)/RATE,
        'WHIR and remaining projections': 16*32 + 60,
    }
    prices['unassigned, launch, output and teardown'] = old - sum(prices.values())
    for name, cost in sorted(prices.items(), key=lambda p: -p[1]):
        print('%7.2f ms  %5.2f%%  %s' % (cost, 100*cost/old, name))
    # Six of sixteen blocks per half are identical. Products coalesce
    # six to one, mixed points are zero on all six, and three out of
    # eight initial quads coalesce to one. Price the first table pass
    # at the smaller quad saving even though all six rows bypass maps.
    packed_share = .38 * 5/16 + .38 * 6/16 + .14 * 2/8
    # Terminal stage counts per segment: 16 SVO pairs become 11,
    # 256 quads become 161, 64 become 41. No credit for tail folds.
    final_share = .35 * 5/16 + .32 * 95/256 + .13 * 23/64
    packed = a.tree_ms * packed_share / 32
    final = a.unpacked_ms * final_share
    print('packed share %.6f; terminal share %.6f' % (packed_share, final_share))
    print('equivalent saturated work %.4f ms/child before transfer; B %.4f ms' % (packed, final))
    print('rf-l62 E[P] %.7f s E[bytes] %.4f E[score] %.3f' % (old/1000,z,base))
    # On the Linux plan the first 9 of 18 layers process three of
    # eight lanes in the first octet. The transposes move to the
    # drain, executed four times as often. No DRAM writes disappear.
    removed = 16 * 5 * (1 << 19) * 9
    raw = removed * enc50 / (50*17*N/2)
    extra_tiles = 16 * ((1 << 20) - (1 << 18)) / 8
    ntt = raw * a.ntt_transfer - a.drain_ms
    print('gathered butterflies removed %d; proportional %.4f ms; extra transposes %d; net %.4f ms' %
          (removed, raw, extra_tiles, ntt))
    other = ntt + 16 * (a.witness_ms - a.tree_penalty)
    for t in sorted(set([.5, .625, .75, .875, 1., a.transfer])):
        dt = 16*t*packed + final + other
        print('%s packed transfer %.3f: saved %.3f ms, E[P] %.7f s E[bytes] %.4f E[score] %.3f gain %.2f' %
              ('rf-l63' if t == a.transfer else 'scenario', t, dt, (old-dt)/1000, z,
               base-dt*z/1000, dt*z/1000))
    print('minimum packed transfer for 2500 points %.4f' %
          ((2500000/z-final-other)/(16*packed)))
    print('allowed tree penalty per step at 2500 points %.3f ms' %
          ((16*a.transfer*packed+final+other-2500000/z)/16))
    print('P17S alternative, unchanged 248168-byte cap, +107 queries, +7448 trace bytes')
    for r in (196700, 244000, 300000):
        ms = 148476 / RATE + 319424 / r
        print('  %.1f M/s: %.2f points, can spend %.4f ms/child to reach 2500' %
              (r/1000, 16*ms*z/1000, ms-2500000/z/16))
    if a.wave33:
        # The new endpoints affect batch, fold and query thresholds.
        # Hold the other work fixed to isolate just the policy change.
        query = [2**64/t for t in [1674716230777, 11796985613844, 31996789972387]]
        extras = [2**64/t for t, n in [(4504856562795383, 6), (4507372539652571, 4),
                  (4726471761199372, 5), (1356948387095070, 1)] for _ in range(n)] + [1]*3
        y, u, _, cov = model.evaluate('Wave 33', model.policy(a.wave33), query, extras=extras)
        old_33 = old + (u-w)*1e6/RATE
        s33 = old_33*y/1000 + cov*1000/RATE
        print('Wave 33 isolated policy on rf-l62 P %.7f bytes %.4f E[score] %.3f gain %.2f' %
              (old_33/1000, y, s33, base-s33))


if __name__ == '__main__':
    main()
