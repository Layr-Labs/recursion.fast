"""Exact ledger checks and empirical replay of the quadratic two-coordinate terminal policy."""
from pathlib import Path
import argparse, ast, bisect, json, re, sys
BASE = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(BASE / 'prover/tools/l8-sim'))
import whir, l22
from tables import policy_eval

def literal(source, name):
    """Read an integer or list literal from a deployed Lean parameter definition."""
    match = re.search(rf'^(?:def|abbrev) {name} : [^\n]*? :=\s*(.*?)(?=\n[ \t]*\n|\Z)',
                      source, re.MULTILINE | re.DOTALL)
    if match is None:
        raise ValueError(f'Missing literal definition {name}')
    return ast.literal_eval(match.group(1).strip())


def validate():
    ledger = (BASE / 'lean/Lvm6Params17B.lean').read_text()
    levels = literal(ledger, 'levels')
    queries = literal(ledger, 'queries')
    fold = literal(ledger, 'foldGrind')
    ood = literal(ledger, 'oodGrind')
    query = literal(ledger, 'queryGrind')
    batch = literal(ledger, 'batchGrind')
    max_list = literal(ledger, 'maxList0')
    assert [level[:3] for level in levels] == [level[:3] for level in l22.LEVELS]
    assert (queries, fold, ood, query) == ([35, 24, 17], [10, 10, 11], [20, 19, 21], [24, 22, 20])
    assert len(levels) == len(queries) == len(fold) == len(ood) == len(query)
    assert levels[0][0] + levels[0][2] == literal(ledger, 'stackLog')
    assert levels[0][1] == literal(ledger, 'rate0') and levels[0][2] == 6
    for left, right in zip(levels, levels[1:]):
        assert 4 <= right[2] <= 6 and left[0] == right[0] + right[2] and left[1] <= right[1]
    assert levels[-1][0] == literal(ledger, 'residualLog') <= 8 and levels[-2][0] > 5

    lists = [whir.listOf(lv) for lv in levels]
    assert lists == [282, 232, 531] and lists[0] <= max_list == 282
    assert literal(ledger, 'stackedClaims') == 9 and batch == 9
    print('Johnson bounds', lists)
    thresholds = literal(ledger, 'queryThresholds')
    for i, lv in enumerate(levels):
        next_list = lists[i + 1] if i + 1 < len(levels) else 0
        assert whir.levelRoundsOK(lv, fold[i])
        # The inherited helper's first-level branch prices the old power combiner.
        # Its common list/Johnson/OOD checks apply at every level. The deployed
        # first-level OOD-pinned batch uses the separate two-stage charge below.
        assert whir.listOK(False, lv, ood[i])
        assert whir.queryOK(lv, queries[i], next_list, query[i])
        assert not whir.queryMsgOK(*lv[:2], lv[3], queries[i] - 1, next_list, query[i])
        k,rate,_,end,_ = lv
        n = whir.roundN(k,rate)
        w = queries[i]
        numerator = 2**128 * (end-1)**w + (w+1)*next_list*n**w
        t = thresholds[i]
        assert 8*t*numerator <= 7*(2**64)*n**w < 8*(t+1)*numerator
        print('Level', i, 'domain', n, 'queries', w, 'strict lane threshold', t,
              'expected hash trials', 2**64/t)


    charge = (lists[0] - 1) + 6
    assert charge == 287 and whir.admits(charge, batch) and not whir.admits(charge, batch - 1)
    print('OOD-pinned batch charge', charge, 'out of 2^128. A 9-bit grind passes and an 8-bit grind fails.')
    groups = literal(ledger, 'groups')
    assert len(groups) == 20 and all(whir.admits(c, g) for c, g in groups)
    claim = json.loads((BASE / 'claim.json').read_text())
    assert literal(ledger, 'qS') == 2148 <= literal(ledger, 'qV') == claim['qV'] == 16384
    front = literal((BASE / 'lean/ShortFrontBDef.lean').read_text(), 'shortFrontBytes')
    payload = literal((BASE / 'lean/CompactBVerify.lean').read_text(), 'payloadBytes')
    assert (front, payload) == (14708, 62272)
    print('All 20 other groups admitted. Scheduled queries qS = 2148, declared verifier bound qV = 16384.')
    cuts = literal((BASE / 'lean/CompactBVerify.lean').read_text(), 'cutsBC')
    assert len(cuts) == len(set(cuts)) == 13 and cuts == sorted(cuts) and cuts[0] == 0
    print('Admitted wire lengths in bytes', sorted(front + payload - k for k in cuts))

def empirical(path, n):
    text = (BASE/'prover/crates/r3core/src/open6.rs').read_text()
    table = text.split('const L1_T_Q35:', 1)[1].split('= &[',1)[1].split('];',1)[0]
    pairs = [(int(x),int(y)) for x,y in re.findall(r'\((\d+), (\d+)\)', table)]
    assert pairs and pairs == sorted(pairs)
    def t1(rem):
        k = bisect.bisect_right(pairs, (rem - rem % 8, 1<<32))
        return (pairs[k-1][1] if k else 0) or rem
    dist = l22.sizes(l22.load(path),344)
    l22.COST = tuple(2**64 / t for t in [1245311088612, 5000049434744, 18424820745223])
    # Reprice the inherited comparison points and this deployment under the staged L1 table.
    for cap, batch, t0 in [(62272,9,29083)]:
        hashes, pfail = policy_eval(dist,cap,t0,t1,l22.TRIES,l22.COST)
        print(f'cap {cap}, T0 {t0}, batch {batch} bits, query {hashes/l22.MI:.6f} Mi, query plus batch {(hashes+2**batch)/l22.MI:.6f} Mi, empirical tail {pfail:.3g}')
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
