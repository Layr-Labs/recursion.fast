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
        self.assertEqual(self.new[0], [(58403,25358)])
        self.assertEqual([len(t) for t in self.new],[1,30,36])
        self.assertEqual(generate.fit(occ.SEARCH),self.new)
        self.assertEqual(self.installed[0](58403),25358)
        # The Rust driver has one code path for the last level and one for
        # the two preceding levels. Each passes the full unreserved remainder.
        rust=generate.RUST.read_text()
        self.assertIn("Some((&mut payload, payload_cap))",rust)
        call = r'let rem = cap.saturating_sub\(payload.len\(\)\);\s+let \(target, max_tries\) = compact_level_budget\(i, n_levels, rem\);'
        self.assertEqual(len(re.findall(call,rust)),2)
        self.assertNotIn("bounded_budget",rust)
        self.assertEqual(rust.count("tr.draw_positions_adaptive_t("),2)
        self.assertIn("matches!(len, 58_203 | 58_317 | 58_403)",rust)

    def test_reserve_applied_once(self):
        for used in range(58860):
            room = max(58859-used-456,0)
            for level in (1,2):
                actual = self.installed[level](room)
                self.assertEqual(actual,mp.limit(self.new[level],room))
                self.assertLessEqual(actual,room)
                if used <= 58403:
                    self.assertLessEqual(used+actual,58403)

    def test_encoder_and_cap(self):
        params=(ROOT/"prover/crates/fs6/src/params.rs").read_text()
        self.assertIn("PB_L0_OMIT: usize = if B_SWAP { 128 }",params)
        self.assertIn("(true, true) => 58_859",params)
        cuts=re.search(r'PB_COMPACT_CUTS: .*?B_VARLEN \{ &\[(.*?)\]',params)[1]
        full=[58859-int(x) for x in reversed(cuts.split(','))]
        self.assertEqual(full,occ.schema(ROOT))
        self.assertEqual(len(full),10)
        self.assertEqual(self.lengths,full[:3])
        self.assertEqual([x+14767 for x in self.lengths],[72970,73084,73170])
        for content in range(58860):
            chosen=next(n for n in full if n>=content)
            self.assertEqual(chosen in self.lengths,content<=58403)
            self.assertEqual(chosen+occ.FRONT<=73224,content<=58403)

    def test_finite_attempt_bound(self):
        min_rem=58403
        for i, bound in enumerate(self.installed):
            # Overapproximate even residuals outside the probability table.
            all_remaining=range(min_rem,58404)
            threshold=min(map(bound,all_remaining))
            min_rem=min(n-bound(n) for n in all_remaining)
            p=fsum(prob for size,prob in occ.LEVELS[i] if size<=threshold)
            self.assertGreaterEqual(min_rem,0)
            self.assertAlmostEqual(p,self.new_stats["min_fit"][i])
        self.assertLess(max(self.new_stats["log10_attempt_exhaustion"]),-75)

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
        self.assertAlmostEqual(a["mean_bytes"],73448.18107,places=4)
        self.assertAlmostEqual(b["mean_bytes"],73110.35183,places=4)
        self.assertAlmostEqual(b["mean_query_M"],42.24230,places=4)
        self.assertEqual((a["median_bytes"],b["median_bytes"]),(73512,73170))
        self.assertAlmostEqual(b["probability_at_goal"],1.)
        self.assertEqual(sorted(b["wire_pmf"]),[72970,73084,73170])
        self.assertAlmostEqual(b["query_tail_over_M"][100],.051863,places=5)
        delta=mp.compare(a,b)
        self.assertTrue(114 < delta["delta_ms"] < 116)


if __name__ == "__main__":
    unittest.main()
