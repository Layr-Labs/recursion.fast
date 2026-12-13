"""Expected work and score of rf-l61. Optionally pass C34's submissions/final
directory with --baseline. --fit regenerates the deployed stopping tables,
--screen checks the independent unpadded frontier at nearby query counts.
Reuses the l58 occupancy and stopping model and l59 intermediate ledger.
All draws are independent. Work counts through the winning nonce, neglecting
parallel overshoot and conditioning effects from rare search exhaustion.
"""
import argparse
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, fsum, sqrt
from pathlib import Path
import re
import sys


@lru_cache(None)
def siblings(height, rows):
    """Distribution of sibling counts for a uniform subset of distinct leaves."""
    if height == 0:
        return {0: 1.0}
    pairs = 1 << (height - 1)
    result = defaultdict(float)
    for full in range(max(0, rows - pairs), rows // 2 + 1):
        single = rows - 2 * full
        # Choose full pairs, then singletons and their left or right orientation.
        ways = comb(pairs, full) * comb(pairs - full, single) * 2**single
        probability = ways / comb(2 * pairs, rows)
        for count, mass in siblings(height - 1, rows - full).items():
            result[count + single] += probability * mass
    return result


@lru_cache(None)
def geometry(height, queries, row_bytes):
    distinct = {0: 1.0}
    for _ in range(queries):
        updated = defaultdict(float)
        for rows, mass in distinct.items():
            repeat = rows / 2**height
            if rows:
                updated[rows] += mass * repeat
            updated[rows + 1] += mass * (1 - repeat)
        distinct = updated
    sizes = Counter()
    for rows, probability in distinct.items():
        for count, mass in siblings(height, rows).items():
            sizes[row_bytes * rows + (228 * count + 7) // 8] += probability * mass
    assert abs(fsum(sizes.values()) - 1) < 1e-13
    assert fsum(p for p in sizes.values() if p <= 1e-22) < 1e-18
    return sorted((x, p) for x, p in sizes.items() if p > 1e-22)


LEVELS = [geometry(*g) for g in [(23, 35, 264), (22, 24, 256), (21, 17, 496)]]
PAIRED = [2**64 / t for t in (1660198132846, 11607141741667, 30634053343870)]
EXTRA = [2**64 / t for t, n in [(4700320636137407, 6), (5042455815212701, 4),
             (4555715795793355, 5), (1448783867201854, 1)] for _ in range(n)] + [1]*3


def policy(root):
    rust = (root / 'prover/crates/r3core/src/open6.rs').read_text()
    lean = (root / 'lean/CompactBVerify.lean').read_text()
    cap = int(re.search(r'def payloadBytes : Nat := (\d+)', lean)[1])
    cuts = re.search(r'def cutsBC : List Nat := \[([^\]]+)\]', lean)[1]
    lengths = sorted(cap - int(cut) for cut in cuts.split(','))

    def table(name):
        body = rust.split('const ' + name + ':')[1].split('= &[')[1].split('];')[0]
        runs = [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', body)]
        assert runs and runs == sorted(runs)

        def bound(remaining):
            key = remaining
            k = bisect_right(runs, (key, 10**9))
            return min(remaining, runs[k-1][1] or remaining) if k else remaining
        return bound

    first = int(re.search(r'return \((\d+_\d+), 256\)', rust)[1])
    return lengths, [lambda _: first, table('L1'), table('L2')]


def evaluate(name, rules, prices=PAIRED, front=14767, extras=EXTRA):
    lengths, limits = rules
    # For each occupied size, keep probability and the two probability-weighted
    # raw moments of cumulative search work, in millions of nonce trials.
    states = {0: (1.0, 0.0, 0.0)}
    work, minimum = [], []
    for i, distribution in enumerate(LEVELS):
        updated = defaultdict(lambda: [0.0, 0.0, 0.0])
        expected, smallest = 0.0, 1.0
        for used, (mass, first, second) in states.items():
            target = limits[i](lengths[-1] - used)
            accepted = [(n, p) for n, p in distribution if n <= target]
            rate = fsum(p for _, p in accepted)
            assert rate > 0
            smallest = min(smallest, rate)
            # The geometric wait and the winning batch are conditionally independent.
            cost = prices[i] / rate / 1e6
            expected += mass * cost
            for n, p in accepted:
                row = updated[used + n]
                row[0] += mass * p / rate
                row[1] += (first + mass * cost) * p / rate
                row[2] += (second + 2 * cost * first + mass * cost * (2 * cost - 1e-6)) * p / rate
        states = updated
        work.append(expected)
        minimum.append(smallest)

    assert abs(fsum(s[0] for s in states.values()) - 1) < 1e-10
    size = content = size2 = joint = 0.0
    for used, (mass, first, _) in states.items():
        total = front + lengths[bisect_left(lengths, used)]
        size += mass * total
        size2 += mass * total**2
        content += mass * used
        joint += total * first
    variance = fsum(s[2] for s in states.values()) - sum(work)**2
    variance += sum(x * (x - 1) for x in extras) / 1e12
    print(name, 'bytes %.4f sd %.2f content %.4f padding %.4f' %
          (size, sqrt(size2 - size**2), content, size - front - content))
    print('  query trials M', *[round(x, 5) for x in work],
          'with batch, OOD and folds %.6f sd %.5f' % (sum(work) + sum(extras)/1e6, sqrt(variance)))
    print('  min acceptance', *[round(p, 7) for p in minimum],
          'covariance in bytes times M trials %.5f' % (joint - size * sum(work)))

    # A budget counts PoW hits, whereas fields count individual nonce values.
    # On the no-previous-exhaustion path the smallest fit probability is worst.
    # These are log10 bounds per level. At exhaustion retain the smallest batch.
    from math import log1p, log
    # Include remaining capacities from arbitrarily small positive masses, too.
    rem = lengths[-1]
    for i, (tries, bits) in enumerate(zip([256, 4096, 10**6], [34, 36, 44])):
        possible = range(rem, lengths[-1]+1)
        bound = min(map(limits[i], possible))
        rem = min(r-limits[i](r) for r in possible)
        p = fsum(x for n,x in LEVELS[i] if n <= bound)
        assert 0 < p <= minimum[i]+1e-12
        print('  L%d log10 upper bounds, attempts %.2f field %.2f' %
              (i, tries*log1p(-p)/log(10), (1 << bits)*log1p(-p/prices[i])/log(10)))
    return size, (sum(work) + sum(extras)/1e6), variance, joint - size * sum(work)


def screen():
    """Unpadded lower-cost benchmark for each nearby count at the same ends.

    Use exact integer threshold arithmetic. With unrestricted lengths, the
    additive work-plus-bytes objective separates into three stopping problems.
    """
    price = 74375 / (6.71 * 196.7 * 1e6)
    for i,(height,q,row,end,later) in enumerate([
            (23,35,264,1052893,991), (22,24,256,187436,829), (21,17,496,24640,0)]):
        # Optimistic fold relaxation. At the first round A-1=end-fold.
        # B <= A-1. Drop all but one escape of the positive D^2 term.
        # This excludes impossible ends but does not construct witnesses.
        from math import isqrt
        k,fold,length = [(17,6,857), (13,4,991), (8,5,829)][i]
        n = 1 << height
        d = (1 << k)-1+fold
        a = isqrt(n*(d+1))+1

        def jl(r):
            return n*(a-r)//(a*a-n*r)

        while jl(d+1)+2*jl(d)+1 > 3584:
            a += 1
        floor = a+fold
        single = 8/7 * comb(length,2)*(k+fold)
        print(f'L{i} optimistic end floor for 12 bits {floor}, '
              f'one-point OOD at current list needs >= {single:.2f} trials on average')
        for w in range(q-1,q+3):
            den = (1 << height)**w
            threshold = (7 * (1 << 64) * den //
                         (8*((end-1)**w * (1 << 128) + (w+2)*later*den)))
            if w == q:
                assert (1 << 64)/threshold == PAIRED[i]
            cost = price * (1 << 64)/threshold
            relaxed = price * 8/7*(floor-1)**w*(1 << 128)/den
            mass = 0.
            for n,p in geometry(height,w,row):
                if mass and n > relaxed/mass:
                    break
                relaxed += p*n
                mass += p
            relaxed /= mass
            mass = 0.
            for n,p in geometry(height,w,row):
                if mass and n > cost/mass:
                    break
                cost += p*n
                mass += p
            print(f'L{i} q{w} T {threshold} unpadded equivalent bytes {cost/mass:.3f} '
                  f'acceptance {mass:.6g}, relaxed with free lists {relaxed:.3f}')


def refit(root, *, caps=range(59670, 60580, 28), trial_price=None, fixed_lengths=None):
    """Refit l58's local product objective at C34 row costs. Only the fitting pass prunes small cells."""
    price = 74375 / (6.71 * 196.7 * 1e6)
    if trial_price is not None:
        price = trial_price
    data = [[(s, p) for s, p in d if p > 1e-7] for d in LEVELS]

    def stopping(lengths):
        cap = lengths[-1]

        @lru_cache(None)
        def solve(i, used):
            cost = price * PAIRED[i]
            mass = 0.
            bound = 0
            for n, p in data[i]:
                if used + n > cap:
                    break
                if i == 2:
                    value = lengths[bisect_left(lengths, used + n)]
                else:
                    value = solve(i + 1, used + n)[0]
                if value == float('inf') or (mass and value > cost / mass):
                    break
                cost += p * value
                mass += p
                bound = n
            return (cost / mass, bound) if mass else (float('inf'), 0)

        states = {0: 1.}
        runs = []
        for i in range(3):
            updated = Counter()
            targets = {}
            for used, weight in states.items():
                target = solve(i, used)[1]
                targets[cap - used] = target
                accepted = [(n, p) for n, p in data[i] if n <= target]
                mass = sum(p for n, p in accepted)
                assert mass > 0
                for n, p in accepted:
                    updated[used + n] += weight * p / mass
            states = updated
            runs.append([])
            for r, t in sorted(targets.items()):
                if not runs[i] or runs[i][-1][1] != t:
                    runs[i].append((r, t))
        return solve(0, 0)[0], states, runs

    def endpoints(states):
        last = max(states)
        sizes = sorted(x for x in states if states[x] > 1e-8 or x == last)
        tail = {}
        mass = 0
        for x in reversed(sizes):
            mass += states[x]
            tail[x] = mass
        cdf = [1 - tail[x] for x in sizes[1:]] + [1]
        best = {x: (x * cdf[i], [x]) for i, x in enumerate(sizes)}
        for j in range(12):
            best = {
                y: min((best[x][0] + y * (cdf[k] - cdf[i]), best[x][1] + [y])
                       for i, x in enumerate(sizes[:k]) if x in best)
                for k, y in enumerate(sizes) if k > j
            }
        return best[last][1]

    winner = None
    for cap in caps:
        if fixed_lengths is not None:
            lengths = [size for size in fixed_lengths if size <= cap]
            cost, _, runs = stopping(lengths)
            if winner is None or winner[0] > cost:
                winner = cost, lengths, runs
            continue
        lengths = [cap - x for x in (770, 656, 570, 513, 456, 342, 228, 171, 114, 85, 57, 28, 0)]
        for _ in range(5):
            other = endpoints(stopping(lengths)[1])
            if other == lengths:
                break
            lengths = other
        cost, _, runs = stopping(lengths)
        if winner is None or winner[0] > cost:
            winner = cost, lengths, runs
    _, lengths, runs = winner
    if root is None:
        return lengths, runs
    rust = (root / 'prover/crates/r3core/src/open6.rs').read_text()
    assert lengths == policy(root)[0]
    assert f'return ({runs[0][0][1]:_}, 256)' in rust
    for i in (1, 2):
        body = rust.split(f'const L{i}:')[1].split('= &[')[1].split('];')[0]
        assert runs[i] == [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', body)]
    print('Verified payload endpoints', lengths, 'runs', *map(len, runs))


F = Path(__file__).resolve().parents[1]
rate = 196.7e6
H0, Q0 = (20,18,18,15,12), (117,56,29,28,29)
H1, Q1 = (20,18,17,15,12), (113,60,34,26,28)
G0 = (14,18,16,12,10), (16,16,16,16,13), 13
G1 = (17,13,14,16,13), (15,14,15,16,13), 12

def counts(H,Q,G):
    # Relative counts. Header, claims, nonces, cap roots and folds are fixed.
    # Each path node has a 64-byte query and a 32-byte answer plus framing.
    proof = stream = queries = 0
    for h,q,c,w in zip(H,Q,[7,6,6,6,6],[368,256,256,256,256]):
        path = h-c
        draws = (q-1)//(128//h)+1
        proof += q*(w+32*path)
        stream += q*(w+40+104*path)+72*draws
        queries += q*(1+path)+draws
    gq, go, gb = G
    trials = 70368 + 22*(1<<10) + (1<<gb) + sum(1<<g for g in gq+go)
    return proof, stream, queries, trials

def check_parameters():
    """Cross-check the cost inputs and interpolation witnesses against the ledger."""
    from ast import literal_eval
    from math import comb
    sys.path.insert(0,str(F/'prover/tools/l8-sim'))
    from whir import admits, levelRoundsOK, listOf, queryOK
    src = (F/'lean/Lvm6Params17.lean').read_text()
    def param(name):
        return literal_eval(src.split('def '+name+' :',1)[1].split(':=',1)[1].split('/--',1)[0].strip())
    levels = param('levels')
    assert tuple(k+r for k,r,*_ in levels)==H1
    assert tuple(param('queries'))==Q1 and param('logCaps')==[7,6,6,6,6]
    assert (tuple(param('queryGrind')),tuple(param('oodGrind')),param('batchGrind'))==G1
    assert param('foldGrind')==[10]*5 and [l[2] for l in levels]==[6,4,4,4,4]
    lists = list(map(listOf,levels))+[0]
    assert admits(56*lists[0],G1[2])
    for i,lv in enumerate(levels):
        assert levelRoundsOK(lv,10)
        assert admits(comb(lists[i],2)*(lv[0]+lv[2]),G1[1][i])
        assert queryOK(lv,Q1[i],lists[i+1],G1[0][i])
    print('Deployed lists',lists[:-1])

def spread(time, work, rules, new):
    """First two raw moments of runtime and score, with grind randomness only.

    The distribution of the last three searches depends on the remaining cap.
    Hold timing residuals, commitment rate and machine load fixed.
    """
    from bisect import bisect_left
    from collections import Counter, defaultdict
    from math import fsum, sqrt
    # Start with the old histogram and replace the eleven variable groups.
    leaf = Counter({1:54,2:707,3:33,5:1,6:25,10:23,12:1,13:2,14:1,16:6,18:1})
    for sign,(gq,go,gb) in [(-1,G0),(1,G1)]:
        if not new: continue
        for g in gq+go+(gb,):
            leaf[g] += sign
    assert min(leaf.values())>=0 and sum(leaf.values())==854
    assert sum(n*(1<<g) for g,n in leaf.items())==(482016 if new else 720608)
    other = {1:57,2:147,3:12,4:2}
    def variance(hist):
        return sum(n*(1<<g)*((1<<g)-1) for g,n in hist.items())
    var = (16*variance(leaf)+variance(other)+sum(x*(x-1) for x in EXTRA))/rate**2
    fixed = time - (work*1e6-sum(EXTRA))/rate
    states = {0:(1.,fixed,fixed**2+var)}
    lengths,limits = rules
    for i,dist in enumerate(LEVELS):
        nxt = defaultdict(lambda:[0.,0.,0.])
        for used,(p,a,b) in states.items():
            bound = limits[i](lengths[-1]-used)
            ok = [(n,r) for n,r in dist if n<=bound]
            mass = fsum(r for n,r in ok)
            dt = PAIRED[i]/mass/rate
            for n,r in ok:
                v = nxt[used+n]
                v[0] += p*r/mass
                v[1] += (a+p*dt)*r/mass
                v[2] += (b+2*a*dt+p*dt*(2*dt-1/rate))*r/mass
        states = nxt
    for label,scale in [('P',lambda n:1),('score',lambda n:14767+lengths[bisect_left(lengths,n)])]:
        mu = fsum(scale(n)*a for n,(_,a,b) in states.items())
        sq = fsum(scale(n)**2*b for n,(_,a,b) in states.items())
        print('Grind only',label,'mean %.6f SD %.6f'%(mu,sqrt(sq-mu**2)))


def cuts(size, mean):
    # Post-hoc cuts for the deployed stopping strategy. No fitting/search dependence on sample seeds.
    lengths,limits=policy(F)
    states={0:1.}
    for i,d in enumerate(LEVELS):
        nxt=Counter()
        for used,p in states.items():
            ok=[(b,m) for b,m in d if b<=limits[i](lengths[-1]-used)]
            z=fsum(m for b,m in ok)
            for b,m in ok:nxt[used+b]+=p*m/z
        states=nxt
    assert abs(sum(states.values())-1)<1e-9
    content=fsum(b*m for b,m in states.items())
    # Merge cells of mass <=1e-13 into preceding interval for speed, round up to next supported size.
    last=max(states)
    p=0;sizes=[];masses=[];err=0
    for b,m in sorted(states.items()):
        p+=m
        if m>1e-13 or b==last:sizes.append(b);masses.append(p);p=0
    cdf=[0]
    for m in masses:cdf.append(cdf[-1]+m)
    err=fsum(b*m for b,m in zip(sizes,masses))-content
    print('DP support',len(sizes),'round-up mean correction',err,'deployed padding',size-content-14767)
    best=[0]+[float('inf')]*len(sizes)
    for j in range(1,65):
        best=[float('inf')]+[min(best[k]+b*(cdf[i+1]-cdf[k]) for k in range(j-1,i+1)) if i+1>=j else float('inf') for i,b in enumerate(sizes)]
        if j in (1,4,8,12,13,14,16,20,32,64):
            print('cuts',j,'padding',best[-1]-content,'gain',(size-best[-1]-14767)*mean)
    print('infinite cuts gain, unchanged fits',(size-content-14767)*mean)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--baseline', type=Path)
    ap.add_argument('--cuts', action='store_true')
    ap.add_argument('--fit', action='store_true')
    ap.add_argument('--screen', action='store_true')
    ap.add_argument('--transpose-ms', type=float, default=7,
                    help='common C34 incremental prover cost vs C31')
    ap.add_argument('--reuse-ms', type=float, default=0,
                    help='net time saved by WHIR reuse per P17S proof')
    ap.add_argument('--commit-rate', type=float, default=196.7,
                    help='millions of Merkle permutations per second')
    args = ap.parse_args()
    check_parameters()
    a,b = counts(H0,Q0,G0),counts(H1,Q1,G1)
    assert [y-x for x,y in zip(a,b)] == [0,-64,0,-238592]
    hashes = 4*((1<<H0[2])-(1<<H1[2]))
    print('Per P17S proof, saved trials',a[3]-b[3],'saved commitment permutations',hashes)
    base = 6.86 + args.transpose_ms/1000 - 34.860144e6/rate
    scores = []
    for label,root,new in [('C34',args.baseline,False),('rf-l61',F,True)]:
        if root is None:
            continue
        rules = policy(root)
        size,work,_,cov = evaluate(label,rules)
        time = base + work*1e6/rate
        if new:
            time -= 16*((a[3]-b[3])/rate + hashes/(args.commit_rate*1e6) + args.reuse_ms/1000)
        score = time*size+cov*1e6/rate
        scores.append(score)
        print('%s P %.7f bytes %.4f product %.3f E[score] %.3f'%(label,time,size,time*size,score))
        spread(time,work,rules,new)
    if len(scores)==2:
        print('Expected gain %.3f'%(scores[0]-scores[1]))
    print('Sensitivity to additional reuse in ms per proof')
    for ms in (-1,0,1,2.3):
        print(ms,round(score-.016*ms*size,2))
    print('Sensitivity to commitment pricing, M/s')
    for mhz in (177.1,196.7,244,300,400):
        print(mhz,round(score+16*hashes/1e6*(1/args.commit_rate-1/mhz)*size,2))
    print('One more fixed word at 35 distinct positions would save 280 bytes, worth %.1f points at zero cost.'%(280*time))
    if args.fit:
        refit(F)
    if args.cuts:
        cuts(size,time)
    if args.screen:
        screen()

if __name__ == '__main__':
    main()
