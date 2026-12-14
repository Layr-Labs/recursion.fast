"""Price the rf-l72 staging change relative to rf-l71. Run from tools.
Durations in ms. Use --observed for the official rf-l71 P in ms. Transfer and overhead are assumptions.
"""
import argparse
import math
from pathlib import Path
from statistics import NormalDist
import sys

root = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(root / 'tools'))
from expect71 import update, occ


def forecast(noise, transfer, overhead, ghz, observed):
    parent, sd, (_, grind, _) = update(noise)
    parent -= 0.75 * 47.59935078529458 - 10
    var = sd**2 + (.27 * 47.59935078529458)**2 + 12**2
    if observed is not None:
        parent += var / (var + noise**2) * (observed - parent)
        var *= noise**2 / (var + noise**2)
    occ.LEVELS[0] = occ.geometry(23,35,256)
    length, _, _, cov = occ.evaluate('rf-l72',occ.policy(root))
    print('parent mean SD ms', math.sqrt(var))
    blocks = 16 * 12 * 2 * 512
    before, after = 634.48, 458.54
    delta = (before - after) * 40 * blocks / (ghz * 8 * 1e6)
    gain = transfer * delta - overhead
    sigma = math.hypot(.27 * delta,12)
    print('raw ms',delta,'paired gain ms',gain,'paired SD ms',sigma)
    for f in sorted({0,.25,.50,transfer,.75,1}):
        change = f * delta - overhead
        print('transfer %.3f ms %.3f points %.2f' % (f,change,change*length/1000))
    for version, ms in [(71,parent),(72,parent-gain)]:
        print('rf-l%d E[P] %.6f E[bytes] %.4f E[score] %.2f' %
              (version,ms/1000,length,(ms*length+cov*grind)/1000))
    print('transfer needed for 2k', (overhead+2000000/length)/delta)
    for points in [0,2000,5000]:
        print('scenario probability above',points, round(NormalDist().cdf((gain-points*1000/length)/sigma),3))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name,value in dict(noise=85,transfer=.5,overhead=4,ghz=3.2,observed=None).items():
        parser.add_argument('--'+name,type=float,default=value)
    forecast(**vars(parser.parse_args()))
