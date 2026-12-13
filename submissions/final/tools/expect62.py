"""Compare C35 and the two rate-1/64 entries using the rf-l61 work model.

Pass --c35 /path/to/its/submissions/final. All timing inputs are scenarios.
The old 50-column commitment time is from 1ab0d279. Its 432-byte keyed
images span four Keccak blocks. The 400-byte ones here span three.
"""
import argparse
import math
from pathlib import Path
import expect61 as model


def frontier():
    # Independent unpadded stopping. For undeployed rates use an optimistic
    # agreement end just above the Johnson radius, with no witness charge.
    # No interpolation witness is claimed for a relaxation.
    for h, end, q0 in [(22, None, 42), (23, 1052893, 35), (24, 1490581, 30), (25, None, 26)]:
        n = 1 << h
        a = end or math.isqrt(n * ((1 << 17) + 5)) + 7
        for q in range(q0-2, q0+4):
            d = n**q
            threshold = (7 * (1 << 64) * d //
                         (8*((a-1)**q * (1 << 128) + (q+2)*991*d)))
            if h in [23, 24] and q == q0:
                assert threshold == {23: 1660198132846, 24: 1642942618660}[h]
            trials = (1 << 64)/threshold
            price = 74375/(6.71*model.rate)
            mass = payload = 0.
            for size, p in model.geometry(h, q, 264):
                if mass and size > (payload+trials*price)/mass:
                    break
                payload += size*p
                mass += p
            print('height', h, 'q', q, 'end', a, 'relaxed' if end is None else 'fixed',
                  'expected trials M %.3f bytes %.2f equivalent %.2f' %
                  (trials / mass / 1e6, payload / mass, (payload+trials*price)/mass))


def prefix(p62, size, commit_ms):
    """Illustrative unfiltered prefix domains. Unary branches are free.

    Count expected occupied nodes using linearity. An occupied binary
    parent with k occupied children needs 2-k siblings. This optimistic
    sampler is outside the certified binary-power domain family.
    """
    def cost(m, q):
        n = m << 17
        def hit(count):
            return -math.expm1(q*math.log1p(-count/n)) if count < n else 1.
        rows = n * hit(1)
        siblings = 0.
        width = 1
        while width < n:
            whole, rem = divmod(n, 2*width)
            siblings += whole*2*(hit(2*width)-hit(width))
            if rem > width:
                siblings += 2*hit(rem)-hit(width)-hit(rem-width)
            width *= 2
        # Ignore any slack above the Johnson bound and all rejection
        # sampling or transcript costs of nonbinary query indices.
        a = math.isqrt(n*((1 << 17)+5))+7
        trials = 8/7*((a-1)**q * (1<<128) / n**q + (q+2)*991)
        return 264*rows + siblings*28.5 + trials*74375/(6.71*model.rate)
    base = min(cost(64,q) for q in range(30,40))
    best = (0., 64, 35)
    for m in range(32, 129):
        value, q = min((cost(m, q), q) for q in range(26, 46))
        # Both terms are relative to the same relaxed 64-coset policy.
        # Scale the extra encode/hash work by the number of cosets.
        dt = (m-64)/64 * commit_ms/1000
        delta = (p62+dt)*(size+value-base) - p62*size
        best = min(best, (delta, m, q))
        print('prefix', m, 'q', q, 'optimistic one-draw equivalent %.2f difference %.2f score delta %.2f'
              % (value, value-base, delta))
    print('Best relaxed prefix score delta %.2f at %d cosets, %d queries' % best)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--c35', type=Path)
    parser.add_argument('--frontier', action='store_true')
    parser.add_argument('--refit', action='store_true', help='also fit 13 lengths for --c35')
    parser.add_argument('--hash-rate', type=float, default=196.7, help='million permutations/s')
    parser.add_argument('--ntt-ms', type=float, help='46-column encode and memory time for 64 cosets')
    parser.add_argument('--expand-ms', type=float, default=8, help='charge per 64 cosets')
    parser.add_argument('--leaf-ms', type=float, default=0, help='saving per intermediate proof')
    parser.add_argument('--sweep-ms', type=float, default=None, help='credit per 64 cosets for changed tiling')
    parser.add_argument('--scalar-ratio', type=float, default=4, help='scalar vs vector pair cost per hash')
    options = parser.parse_args()
    n = 1 << 23
    h = n / (options.hash_rate * 1000)
    # Hold the NTT calibration fixed when varying only the commitment hash rate.
    enc = options.ntt_ms if options.ntt_ms is not None else (413.9-5*n/196700)*46/50
    normal = 4*h + enc
    # At 750 GB/s across the private caches a 36-column read/write
    # pass takes 6.44 ms. Credit half to allow for overlap with arithmetic.
    sweep = options.sweep_ms if options.sweep_ms is not None else .5 * 2 * 36 * 8 * n / 750e6
    # Old Linux 7+10 produces 256-row sink tiles and four hashes at
    # skip six. Both the new 8+9 plan and C35 use 512 rows. The final
    # 256-row extension commitment separately changes from skip six to five.
    scalar = (options.scalar_ratio-1) / (options.hash_rate*1000)
    tail0, tail2 = (n//64)*scalar, ((1<<21)//64)*scalar
    smaller = 4*h + enc*36/46 + options.expand_ms - sweep
    print('ms, sweep %.3f, short pair batches L0 %.3f L2 %.3f' % (sweep, tail0, tail2))
    print('L0 ms, hash %.4f nonhash %.4f total %.4f compressed %.4f' % (4*h, enc, normal, smaller))
    print('L0 single-domain permutations', 4*n-1, 'word butterflies old/new', 46*17*n//2, 36*17*n//2)
    print('L0 saved encoded bytes', 10*8*n, 'bytes of window saved', 10*8*n//4)
    s, w, _, c = model.evaluate('rate 1/64', model.policy(model.F))
    # Reuse the common l61 intercept and its intermediate cost assumptions.
    p = 6.867 + (w-34.860144)*1e6/model.rate - 16*(238592+524288)/model.rate
    def show(name, t, size=s, cov=c):
        score = t*size + cov*1e6/model.rate
        print('%s P %.7f bytes %.4f E[score] %.3f' % (name, t, size, score))
        return score
    base = show('rf-l61', p)
    p62 = p + (smaller-normal-tail0-tail2-16*options.leaf_ms)/1000
    new = show('rf-l62', p62)
    print('Expected gain %.3f' % (base-new))
    if options.c35:
        model.LEVELS[0] = model.geometry(24, 30, 264)
        model.PAIRED[0] = 2**64/1642942618660
        model.EXTRA[:6] = [4096]*6
        model.EXTRA[15] = 2**64/1236661129673295
        rules = model.policy(options.c35)
        z, v, _, b = model.evaluate('rate 1/128', rules)
        grind = (v-w)*1e6/model.rate
        print('Additional grind ms %.4f, break-even total ms %.4f' %
              (1000*grind, 1000*((base-b*1e6/model.rate)/z-p)))
        # Both halves of C35 use the generic 8+9 split. Account for
        # one fewer sweep on each half relative to the 7+10 baseline.
        c35 = p + (normal - tail0 - 2*sweep*46/36)/1000 + grind
        show('C35', c35, z, b)
        show('compressed r7', p62 + smaller/1000 + grind, z, b)
        model.spread(c35, v, rules, True)
        if options.refit:
            from bisect import bisect_right
            lengths, runs = model.refit(None, caps=range(56920, 57900, 28),
                                        trial_price=71750/(7*model.rate))
            def lookup(table):
                def bound(remaining):
                    i = bisect_right(table, (remaining, 10**9))
                    return min(remaining, table[i-1][1]) if i else remaining
                return bound
            print('Hypothetical r7 lengths', lengths, 'runs', list(map(len, runs)))
            u, a, _, d = model.evaluate('r7 refit', (lengths, list(map(lookup, runs))))
            show('compressed r7 refit', p62 + smaller/1000 + (a-w)*1e6/model.rate, u, d)
    if options.frontier:
        frontier()
        prefix(p62, s, smaller)


if __name__ == '__main__':
    main()
