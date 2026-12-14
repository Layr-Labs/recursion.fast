"""rf-l75 timing assumptions, in milliseconds. No native measurements on this host.
Run from the final tools directory using python3 -B expect75.py.
"""
from math import sqrt
from pathlib import Path
from statistics import NormalDist
import expect61 as occ

ROOT = Path(__file__).resolve().parents[1]
# Official P_total_s (seconds), one observation per revision.
obs = {'215c02bb': 6.44773967, 'a0fbf4c4': 6.23727531, 'f8016b5f': 6.29140643,
       'e6df16d9': 6.30719283, '2e779cd9': 6.25208447, 'adcd43b9': 6.27261198}
noise_ms = 85.
trials_per_ms = 0.1967  # millions
# Effects relative to a0fbf4c4. These are assumptions shared across related variants.
# Standard deviations describe uncertainty in the mean effects.
def model():
    common, wave2, extra = estimate()
    terms = {
        'level': (6300., 1000.),  # nearly flat prior on the common time
        'old': (-80., 45.),       # reverting AT47 / lazy WHIR / reuse
        'crt': (6., 8.),          # reconstruction alone
        'pair': (14., 10.),       # dual plane
        'kara': (15., 10.),       # sparse Karatsuba
        'align': (4., 8.),        # aligned copy shortcut
        'arthur': (22., 18.),     # remaining e6 vs f801 changes
        'wave1': (common, 20.),   # full octets, copies, stored-loop bounds and prefetch
        'wave2': (wave2, 9.),     # additional edges, dots, zeroing and projection
        'source': (extra, 16.),   # specialized drain, packed sums, reuse and codegen
    }
    def row(*keys):
        return [1. if t=='level' else -float(t in keys) for t in terms]
    a=('crt','pair','kara','align')
    e=a+('arthur',)
    c=('crt','align','wave1')
    rows={'215c02bb':row('old'), 'a0fbf4c4':row(), 'f8016b5f':row(*a),
          'e6df16d9':row(*e), '2e779cd9':row(*c), 'adcd43b9':row(*c,'kara','wave2'),
          'rf-l75':row(*e,'wave1','wave2','source')}
    mu=[m for m,_ in terms.values()]
    cov=[[float(i==j)*sd**2 for j in range(len(mu))] for i,(_,sd) in enumerate(terms.values())]
    def dot(a,b): return sum(x*y for x,y in zip(a,b))
    def mv(r): return [dot(v,r) for v in cov]
    def diff(a,b): return [x-y for x,y in zip(rows[a],rows[b])]
    def observe(r,y,sd):
        v=mv(r)
        d=sd**2+dot(r,v)
        residual=y-dot(mu,r)
        for i,u in enumerate(v):
            mu[i]+=u*residual/d
            for j,w in enumerate(v): cov[i][j]-=u*w/d
    for k,y in obs.items(): observe(rows[k],y*1000,noise_ms)
    # Same-key paired measurement reported by e6df16d9. Allow differences
    # in host, key, clock and implementation. Its absolute times are not added.
    observe(diff('215c02bb','e6df16d9'),138.7,30.)
    print('posterior ms',dict(zip(terms,map(lambda x:round(x,2),mu))))
    occ.LEVELS=[occ.geometry(23,35,228),*occ.LEVELS[1:]]
    occ.NCUTS=10
    size,_,_,cross=occ.evaluate('C44',occ.policy(ROOT))
    for name in ['e6df16d9','2e779cd9','rf-l75']:
        r=rows[name]
        p=dot(r,mu)/1000
        print(name,'E[P] %.6f mean SD %.1f ms E[bytes] %.3f E[score] %.1f'%
              (p,sqrt(dot(r,mv(r))),size,p*size+cross/trials_per_ms/1000))
        if name!='rf-l75':
            delta=diff(name,'rf-l75')
            m=dot(delta,mu)
            sd=sqrt(dot(delta,mv(delta)))
            print('gain %.2f ms (SD %.2f) %.0f points, Pr(>0) %.3f, Pr(>2k) %.3f'%
                  (m,sd,m*size/1000,NormalDist().cdf(m/sd),NormalDist().cdf((m-2e6/size)/sd)))


def estimate():
    # Dynamic counts from a separately instrumented Mac build. The dispatch,
    # allocator and work sharing differ, especially for witness generation.
    # The raw schedule deltas below are 100-iteration LLVM MCA znver4 estimates.
    cycles_ms = 8 * 3_200_000
    stage = 15 * 163840 * (24.90 - 16.24) / cycles_ms
    stored = (15 * 393216 + 196608) * (55.23 - 46.21) / cycles_ms
    drain8 = 15 * 5242880 / 8 * (16.78 - 8.11) / cycles_ms
    drain16 = 33554432 / 16 * (31.44 - 17.28) / cycles_ms
    # Allow 40 cycles of overhead for each replaced cached gather. Assume
    # 10% ragged streaming sites on x86 with an 80-cycle benefit per site,
    # much more than the Mac's ~1%, but much less than treating every
    # aligned transfer as a libc call. Price both waves' edges together.
    gathered = 131072 * 40 / cycles_ms
    edges = (241352 * 15 + 35661) * .10 * 80 / cycles_ms
    # Give the second wave credit for one removed copy on each fold
    # miss and repeated clear overhead. No dot or prefetch gain assumed.
    folds = (5101 * 15 + 15705) * 80 / cycles_ms
    clears = 1600 * 15 * 120 / cycles_ms
    # Model partial overlap with bandwidth stalls, and a small cost for
    # additional branches/code footprint. No credit for Mac wall times.
    common = .5 * stage + gathered + .8 * edges
    wave2 = .2 * edges + folds + clears
    extra = .5 * (stored + drain8 + drain16) - 1.
    print('full transfer stage/stored/drain8/drain16 ms',stage,stored,drain8,drain16)
    print('assumed cached/edge/fold/clear savings ms',gathered,edges,folds,clears)
    print('pre-fit incremental ms',common,wave2,extra,'total',common+wave2+extra)
    return common, wave2, extra


if __name__ == '__main__':
    model()
