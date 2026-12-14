"""rf-l70 forecast. Run with Python 3 and the sibling expect69.py.
The new kernel affects prover time only. All cycle prices are scenarios.
"""
import argparse
from math import sqrt
from pathlib import Path
from statistics import NormalDist
import runpy

base = runpy.run_path(str(Path(__file__).with_name("expect69.py")))
dot = base["dot"]
length = 74090.9561
observed69 = 6446.527222753502
# Estimated in the steady region of the emitted four-block v4 worker.
old, cycle, pivot = 488.58, 447.38, 455.60


def child(noise, stress=False):
    mu, cov = base["fit"](noise)
    # The rf-l68-specific random effect was marginalized as 30 ms
    # extra observation noise by expect69. Condition on it for descendants.
    x = base["x68"]()
    w = 30**2 / (30**2 + noise**2)
    root = (1-w)*(dot(x, mu)+base["offset68"]) + w*base["obs"]["093abd86"]
    d = [16*a for a in (.213152, .168952, 5.636096, 6/32, 1, -.12, 5.26, 13758/28780.12)] + [0]*6
    if stress:
        # Count only the first three measured work reductions and
        # double the charge for wider rows, the tail and terminal effects.
        d[3:] = [0]*(len(d)-3)
    delta = dot(d, mu) - (16 if stress else 8)
    delta_var = dot(d, [dot(d,r) for r in cov]) + 22**2
    ms = root - delta
    v = [(1-w)*a-b for a,b in zip(x,d)]
    cross = [dot(v,r) for r in cov]
    var = dot(v,cross) + (1-w)*30**2 + 22**2
    price = mu[1]
    if observed69 is not None:
        error = observed69 - ms
        gain = var / (var + noise**2)
        price += cross[1]*error/(var+noise**2)
        # The schedule residual contributes with opposite signs to
        # P69 and P68-P69. Keep the shared kernel effect in both times.
        joint = dot(d, cross) - 22**2
        delta += joint*error/(var+noise**2)
        delta_var -= joint**2/(var+noise**2)
        ms += gain*error
        var *= 1-gain
    print("rf-l68 minus rf-l69 (%s) %.3f ms, SD %.3f ms, Pr(positive) %.3f" %
          ("stress" if stress else "central",delta,sqrt(delta_var),NormalDist().cdf(delta/sqrt(delta_var))))
    print("Common predicted time SD %.1f ms, observation noise %.1f ms" % (sqrt(var),noise))
    return ms, 97.80681*price/1000, delta


def run(transfer, charge, ghz, noise):
    p, covariance, delta = child(noise)
    child(noise, stress=True)
    groups = 16 * 12 * 2 * (262144 // 512) // 4 * 5 * 64 * 3
    scaled = (255/256)**40
    # Reserve 1% for fallbacks. Count no saving in those or in the sponge.
    cycles = scaled*(old-cycle) + (.99-scaled)*(old-pivot)
    gross = groups*cycles/(8*ghz*1e6)
    print("groups",groups,"expected cycle share %.5f, cycles saved %.3f, full-transfer %.3f ms" % (scaled,cycles,gross))
    score = lambda ms: ms*length/1000 + covariance
    for f in [0,.25,transfer,.75,1]:
        change = f*gross-charge
        print("fraction %.3f => %.3f ms or %.1f points" % (f,change,change*length/1000))
    gain = transfer*gross-charge
    sigma = sqrt((.27*gross)**2+12**2)
    for k,ms in [(68,p+delta),(69,p),(70,p-gain)]:
        print("rf-l%d E[P] %.6f s, E[bytes] %.4f, E[score] %.2f" % (k,ms/1000,length,score(ms)))
    print("paired SD %.1f ms, transfer needed for 2k %.3f" % (sigma,(charge+2000000/length)/gross))
    for k in (0,2000):
        print("scenario probability above",k,round(NormalDist().cdf((gain-k*1000/length)/sigma),3))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name,value in dict(transfer=.50,charge=4,ghz=3.2,noise=85).items():
        parser.add_argument("--"+name,type=float,default=value)
    run(**vars(parser.parse_args()))
