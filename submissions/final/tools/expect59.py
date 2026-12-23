"""Expected score of the deployed intermediate schedule.

Run python3 tools/expect59.py, optionally with --frontier or --cuts. The
frontier is a relaxation of the final-step search. Its points are not
certificates. The deployed parameter checks are in Lvm6Params17.lean.
"""
from pathlib import Path
import sys
import expect58 as e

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
    sys.path.insert(0,str(F/'prover-src/tools/l8-sim'))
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

def spread(time, work, rules):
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
        for g in gq+go+(gb,):
            leaf[g] += sign
    assert min(leaf.values())>=0 and sum(leaf.values())==854
    assert sum(n*(1<<g) for g,n in leaf.items())==482016
    other = {1:57,2:147,3:12,4:2}
    def variance(hist):
        return sum(n*(1<<g)*((1<<g)-1) for g,n in hist.items())
    var = (16*variance(leaf)+variance(other)+sum(x*(x-1) for x in e.EXTRA))/rate**2
    fixed = time - (work*1e6-sum(e.EXTRA))/rate
    states = {0:(1.,fixed,fixed**2+var)}
    lengths,limits = rules
    for i,dist in enumerate(e.LEVELS):
        nxt = defaultdict(lambda:[0.,0.,0.])
        for used,(p,a,b) in states.items():
            bound = limits[i](lengths[-1]-used)
            ok = [(n,r) for n,r in dist if n<=bound]
            mass = fsum(r for n,r in ok)
            dt = e.PAIRED[i]/mass/rate
            for n,r in ok:
                v = nxt[used+n]
                v[0] += p*r/mass
                v[1] += (a+p*dt)*r/mass
                v[2] += (b+2*a*dt+p*dt*(2*dt-1/rate))*r/mass
        states = nxt
    for label,scale in [('P',lambda n:1),('score',lambda n:14751+lengths[bisect_left(lengths,n)])]:
        mu = fsum(scale(n)*a for n,(_,a,b) in states.items())
        sq = fsum(scale(n)**2*b for n,(_,a,b) in states.items())
        print('Grind only',label,'mean %.6f SD %.6f'%(mu,sqrt(sq-mu**2)))

def model():
    check_parameters()
    size, work, var, cov = e.evaluate('B', e.policy(F))
    # Same reference as expect58. The stream has fifteen intermediate
    # steps and one more intermediate leaf in the final step. The constant
    # of the fitted model already includes the latter at the old schedule.
    time = 6.86 + (work-34.860144)*1e6/rate
    a,b = counts(H0,Q0,G0),counts(H1,Q1,G1)
    saved = a[3]-b[3]
    delta = [y-x for x,y in zip(a,b)]
    assert a[3]==720608 and delta==[0,-64,0,-238592], (a,b)
    pi,trace,qs = [x+y for x,y in zip((248168,548304,4284),delta)]
    print('P17S bytes, trace, queries, sponge rows, ideal trials',pi,trace,qs,trace//136+1,b[3])
    # 256 row bytes + 32 key bytes, three rate blocks, plus one interior
    # hash per omitted leaf since the cap cardinality stays unchanged.
    hashes = ((1<<H0[2])-(1<<H1[2]))*4
    before = time*size + cov*1e6/rate
    print('l58 time %.7f  bytes %.4f  product %.3f  E[score] %.3f'%(time,size,time*size,before))
    print('l59 each of 16 saves',saved,'expected trials and',hashes,'commitment permutations')
    # No NTT credit or charge for changed locality, Q work or scheduling.
    # Pass a net overhead in seconds per proof to include those effects.
    spread(time-16*(saved+hashes)/rate,work,e.policy(F))
    def report(commit_rate, overhead=0.):
        dt = 16*(saved/rate + hashes/commit_rate - overhead)
        t = time-dt
        u = before-dt*size
        print('%.1f M/s  P %.7f  product %.3f  E[score] %.3f  gain %.3f  vs run %.3f' %
              (commit_rate/1e6,t,t*size,u,before-u,519674-u))
    for v in [177.1,196.7,244,300,400]:
        report(v*1e6)

if __name__=='__main__':
    model()
    if '--frontier' in sys.argv:
        import runpy
        runpy.run_module('frontier59', run_name='__main__')
    if '--cuts' in sys.argv:
        import cuts59
