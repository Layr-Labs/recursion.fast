"""Exact ledger checks and empirical replay of the actual w43 adaptive query policy."""
from pathlib import Path
import argparse, bisect, re, sys
BASE = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(BASE / 'prover/tools/l8-sim'))
import whir, l22
from tables import policy_eval

def validate():
    whir.J0 = 9
    levels = l22.LEVELS
    params = (levels, [35,24,17], [10,10,11], [20,19,21], [24,22,20], 227)
    assert whir.whirOK(*params, 12)
    assert not whir.whirOK(*params, 11)
    lists = [whir.listOf(x) for x in levels]
    assert lists[0] == 227
    print('Johnson bounds', lists)
    print('Nine-claim batch with switch degree 4, charge', (9+4-1)*lists[0])
    print('WHIR ledger admitted at 12 bits and rejected at 11')
    for i, lv in enumerate(levels):
        n = whir.roundN(*lv[:2])
        k = params[1][i]
        next_list = lists[i+1] if i < 2 else 0
        assert not whir.queryMsgOK(*lv[:2], lv[3], k-1, next_list, params[4][i])
        print('level', i, 'N', n, 'queries', k, 'one fewer fails at fixed grind')
    print('Encoded length', 14710 + 62556, 'bytes')

def empirical(path, n):
    text = (BASE/'prover/crates/r3core/src/open6.rs').read_text()
    table = text.split('const L1_T_Q35:', 1)[1].split('= &[',1)[1].split('];',1)[0]
    pairs = [(int(x),int(y)) for x,y in re.findall(r'\((\d+), (\d+)\)', table)]
    assert pairs and pairs == sorted(pairs)
    def t1(rem):
        k = bisect.bisect_right(pairs, (rem - rem % 8, 1<<32))
        return (pairs[k-1][1] if k else 0) or rem
    dist = l22.sizes(l22.load(path),344)
    l22.COST = (16*l22.MI, 4*l22.MI, l22.MI)
    for cap, batch, t0 in [(62600,19,29871),(62600,19,29311),(62584,12,29311),(62556,12,29283),(62527,12,29254)]:
        hashes, pfail = policy_eval(dist,cap,t0,t1,l22.TRIES,l22.COST)
        print(f'cap {cap}, T0 {t0}, query {hashes/l22.MI:.6f} Mi, query plus batch {(hashes+2**batch)/l22.MI:.6f} Mi, empirical tail {pfail:.3g}')
        l22.CAP = cap
        l22.simulate(dist,t0,t1,n)
if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('samples', nargs='*')
    parser.add_argument('--trials', type=int, default=100000)
    args = parser.parse_args()
    validate()
    for path in args.samples:
        print('Samples', path)
        empirical(path, args.trials)
