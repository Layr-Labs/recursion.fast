"""Run python3 -B tools/test_median_policy.py from an H19 entry."""
import contextlib
import io
import re
import unittest
from pathlib import Path
from math import fsum

import median_policy as mp

ROOT = Path(__file__).resolve().parents[1]
import occupancy as occ
import opening_policy as generate


class PolicyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lengths, cls.installed = occ.policy(ROOT)
        args = cls.lengths, occ.LEVELS, occ.PAIRED
        cls.new = mp.fit(*args)
        control = occ.schema(ROOT), occ.LEVELS, occ.PAIRED
        cls.old_stats = mp.analyze(*control,mp.fit(*control))
        cls.new_stats = mp.analyze(*args, cls.new)

    def test_three_searches(self):
        self.assertEqual(self.new[0], [(58460,25386)])
        self.assertEqual([len(t) for t in self.new],[1,29,39])
        self.assertEqual(generate.fit(occ.SEARCH),self.new)
        self.assertEqual(self.installed[0](58460),25386)
        # The Rust driver has one code path for the last level and one for
        # the two preceding levels. Each passes the full unreserved remainder.
        rust=generate.RUST.read_text()
        self.assertIn("Some((&mut payload, payload_cap))",rust)
        call = r'let rem = cap.saturating_sub\(payload.len\(\)\);\s+let \(target, max_tries\) = compact_level_budget\(i, n_levels, rem\);'
        self.assertEqual(len(re.findall(call,rust)),2)
        self.assertNotIn("bounded_budget",rust)
        self.assertEqual(rust.count("tr.draw_positions_adaptive_t("),2)
        self.assertIn("assert!(len <= 58_460,",rust)

    def test_length_quantization(self):
        # With these thresholds fixed, no other nine admissible padding
        # boundaries reduce the fitting loss on the retained support.
        self.assertEqual(generate.wire_lengths(self.new),self.lengths)

    def test_reserve_applied_once(self):
        for used in range(58860):
            room = max(58859-used-399,0)
            for level in (1,2):
                actual = self.installed[level](room)
                self.assertEqual(actual,mp.limit(self.new[level],room))
                self.assertLessEqual(actual,room)
                if used <= 58460:
                    self.assertLessEqual(used+actual,58460)

    def test_encoder_and_cap(self):
        params=(ROOT/"prover/crates/fs6/src/params.rs").read_text()
        self.assertIn("PB_L0_OMIT: usize = if B_SWAP { 128 }",params)
        self.assertIn("(true, true) => 58_859",params)
        cuts=re.search(r'PB_COMPACT_CUTS: .*?B_VARLEN \{ &\[(.*?)\]',params)[1]
        full=[58859-int(x) for x in reversed(cuts.split(','))]
        self.assertEqual(full,occ.schema(ROOT))
        verifier=(ROOT/"lean/CompactBVerify.lean").read_text()
        lean_cuts=re.search(r'def cutsBC : List Nat := \[([^\]]+)\]',verifier)[1]
        self.assertEqual(list(map(int,lean_cuts.split(','))),occ.CUTS)
        self.assertEqual(len(full),10)
        self.assertEqual(self.lengths,full[:-1])
        self.assertEqual([x+14764 for x in self.lengths],
                         [72853,72967,73024,73081,73110,73138,73167,73195,73224])
        for content in range(58860):
            chosen=next(n for n in full if n>=content)
            self.assertEqual(chosen in self.lengths,content<=58460)
            self.assertEqual(chosen+occ.FRONT<=73224,content<=58460)

    def test_nonce_widths(self):
        lean=(ROOT/"lean/ShortFrontBDef.lean").read_text()
        spec=lean.split('def frontSpec :')[1].split(']')[0]
        widths=list(map(int,re.findall(r'\(3, (\d+)\)',spec)))
        self.assertEqual([w for w in widths if w>18],occ.NONCE_BITS)
        self.assertEqual((sum(widths),sum(widths[:-8]),sum(widths[-8:])),(1615,1567,48))
        self.assertEqual(8+8*1820+(sum(widths[:-8])+7)//8,occ.FRONT)
        self.assertEqual(occ.FRONT,mp.FRONT)
        params=(ROOT/"prover/crates/fs6/src/params.rs").read_text()
        codec=(ROOT/"prover/crates/fs6/src/diet.rs").read_text()
        self.assertRegex(params,r'let query_bits = if B_SWAP \{\s*30\s*\}')
        self.assertRegex(codec,r'if n.query && crate::params::B_SWAP \{\s*30\s*\}')

    def test_finite_attempt_bound(self):
        min_rem=58460
        for i, bound in enumerate(self.installed):
            # Overapproximate even residuals outside the probability table.
            all_remaining=range(min_rem,58461)
            threshold=min(map(bound,all_remaining))
            min_rem=min(n-bound(n) for n in all_remaining)
            p=fsum(prob for size,prob in occ.LEVELS[i] if size<=threshold)
            self.assertGreaterEqual(min_rem,0)
            self.assertAlmostEqual(p,self.new_stats["min_fit"][i])
        hits=self.new_stats["log10_attempt_exhaustion"]
        fields=self.new_stats["log10_field_exhaustion"]
        self.assertLess(max(hits),-88)
        self.assertLess(fsum(10**x for x in hits+fields),1.035e-19)

    def test_two_moment_computations_agree(self):
        with contextlib.redirect_stdout(io.StringIO()):
            s,w,v,c=occ.evaluate("test",occ.policy(ROOT),extras=[])
        d=self.new_stats
        self.assertAlmostEqual(s,d["mean_bytes"],places=6)
        self.assertAlmostEqual(w,d["mean_query_M"],places=7)
        self.assertAlmostEqual(v,d["sd_query_M"]**2,places=6)
        self.assertAlmostEqual(c,d["query_size_covariance"],places=5)

    def test_tail_formula_against_enumeration(self):
        a,b,c = .3,.5,.75
        for n in range(12):
            cdf = fsum(a*b*c*(1-a)**(i-1)*(1-b)**(j-1)*(1-c)**(k-1)
                       for i in range(1,n+1) for j in range(1,n-i+1)
                       for k in range(1,n-i-j+1))
            self.assertAlmostEqual(mp.survival((a,b,c),n),1-cdf,places=12)

    def test_tradeoff(self):
        a,b = self.old_stats,self.new_stats
        self.assertAlmostEqual(a["mean_bytes"],73516.77364,places=4)
        self.assertAlmostEqual(b["mean_bytes"],73126.44519,places=4)
        self.assertAlmostEqual(b["mean_query_M"],37.19827,places=4)
        self.assertEqual((a["median_bytes"],b["median_bytes"]),(73623,73138))
        self.assertAlmostEqual(b["probability_at_goal"],1.)
        self.assertEqual(sorted(b["wire_pmf"]),[occ.FRONT+x for x in self.lengths])
        self.assertAlmostEqual(b["query_tail_over_M"][100],.031252,places=5)
        delta=mp.compare(a,b)
        self.assertTrue(89 < delta["delta_ms"] < 90)


if __name__ == "__main__":
    unittest.main()
