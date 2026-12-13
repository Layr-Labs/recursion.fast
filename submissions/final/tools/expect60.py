"""Conditional rf-l60 estimate. Run from submissions/final with
python3 tools/expect60.py [--frontier] [--net-ms NET_MS].
NET_MS is the net wall time saved on the target per P17S proof.
The native distribution, adaptive policy and calibration are from rf-l59.
"""
import argparse
import expect59 as b

def model(net_ms, frontier):
    b.check_parameters()
    e = b.e
    rules = e.policy(b.F)
    size, work, _, cov = e.evaluate('B', rules)
    old = 6.86 + ((work-34.860144)*1e6 - 16*(238592+524288))/b.rate
    before = old*size + cov*1e6/b.rate
    print('rf-l59  P %.7f  bytes %.4f  E[score] %.3f'%(old,size,before))
    print('2,500 points require %.4f ms per P17S proof'%(2500e3/16/size))
    print('Net ms  E[P]        product     E[score]    gain/model  gain/run')
    for ms in sorted({0,1,1.5,2,net_ms,2.5,3,4}):
        t = old - .016*ms
        score = t*size + cov*1e6/b.rate
        print('%6.3f  %.7f  %10.3f  %10.3f  %10.3f  %10.3f %s'%
              (ms,t,t*size,score,before-score,513979.468577-score,'*' if ms==net_ms else ''))
    t = old - .016*net_ms
    b.spread(t,work,rules)
    if frontier:
        import frontier59 as f
        fixed = t - (work*1e6 - sum(e.EXTRA))/b.rate
        s,n,p,stops = f.points(f.geom(mode='native'),14751,fixed)
        print('Relaxed unpadded product %.2f P %.6f bytes %.2f gain %.2f'%
              (s,p,n,t*size-s),'q',[x.q for x in stops],'limits',[x.limit for x in stops])
        for words in (41,33):
            # Assess just the value of suppressing words. No placement,
            # compressor or extra kernel overhead is assumed here.
            saved = 8*(42-words)*(2**23)*(1-(1-2**-23)**35)
            print(words,'words, uniform draws before stopping, %.3f bytes, %.1f points, break-even cost %.3f ms'%
                  (saved,saved*t,1e3*saved*t/(size-saved)))

if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--net-ms', type=float, default=2.3)
    ap.add_argument('--frontier', action='store_true')
    args = ap.parse_args()
    model(args.net_ms, args.frontier)
