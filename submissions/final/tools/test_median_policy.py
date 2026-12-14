"""Run python3 -B tools/test_median_policy.py from the PR 328 derivative."""
import contextlib
import io
import re
import unittest
from bisect import bisect_left
from pathlib import Path
from math import fsum

import median_policy as mp

ROOT = Path(__file__).resolve().parents[1]
import occupancy as occ
import opening_policy as fitter


class PolicyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lengths, cls.installed = occ.policy(ROOT)
        cls.all_lengths = occ.wire_lengths(ROOT)
        args = cls.lengths, occ.LEVELS, occ.PAIRED
        full = cls.all_lengths, occ.LEVELS, occ.PAIRED
        cls.new = mp.fit(*args)
        cls.old_stats = mp.analyze(*full, mp.fit(*full))
        cls.new_stats = mp.analyze(*args, cls.new)

    def test_table_regeneration_and_lookup(self):
        self.assertEqual([len(t) for t in self.new], [1,28,36])
        self.assertEqual(self.new[0], [(58434,25332)])
        self.assertEqual(fitter.fit(self.lengths), self.new)
        self.assertEqual(self.installed[0](58434),25332)
        for i in (1,2):
            for rem in range(58435):
                bound = self.installed[i](rem)
                self.assertEqual(bound,mp.limit(self.new[i],rem))
                self.assertTrue(0 <= bound <= rem)

    def test_full_decoder_and_search_are_distinct(self):
        params = (ROOT/"prover/crates/fs6/src/params.rs").read_text()
        rust = fitter.RUST.read_text()
        cuts = re.search(r'PB_COMPACT_CUTS: .*?if B_VARLEN \{ &\[([\d, ]+)\]',params)[1]
        self.assertEqual(self.all_lengths, sorted(59061-int(d) for d in cuts.split(",")))
        self.assertEqual(len(self.all_lengths),10)
        self.assertEqual(self.lengths,[58177,58320,58434])
        self.assertIn("payload_cap == fs6::params::PB_COMPACT_PAYLOAD && payload_cap == 59_061",rust)
        self.assertIn("Some((&mut payload, search_cap))",rust)
        self.assertIn("fs6::params::compact_payload_len(payload.len())",rust)
        self.assertLess(rust.index("assert!(len <= search_cap"),rust.index("payload.resize(len, 0)"))
        # Check every payload, including an exhausted search returning too much.
        for used in range(59062):
            padded = self.all_lengths[bisect_left(self.all_lengths,used)]
            self.assertEqual(padded <= 58434, used <= 58434)
            if used <= 58434:
                self.assertEqual(padded,self.lengths[bisect_left(self.lengths,used)])
                self.assertIn(padded+mp.FRONT,(72944,73087,73201))

    def test_all_budget_paths_and_exhaustion(self):
        # Induct over all possible residual capacities after each successful
        # level, including values discarded by the fit's probability cutoff.
        lower = 58434
        for i in range(3):
            states = range(lower,58435)
            least = min(self.installed[i](r) for r in states)
            lower = min(r-self.installed[i](r) for r in states)
            self.assertGreaterEqual(lower,0)
            p = fsum(q for n,q in occ.LEVELS[i] if n <= least)
            self.assertAlmostEqual(p,self.new_stats["min_fit"][i])
        self.assertLess(max(self.new_stats["log10_attempt_exhaustion"]),-136)

    def test_forward_moments(self):
        with contextlib.redirect_stdout(io.StringIO()):
            mean,work,var,cov = occ.evaluate("ref",occ.policy(ROOT),extras=[])
        self.assertAlmostEqual(mean,self.new_stats["mean_bytes"],places=6)
        self.assertAlmostEqual(work,self.new_stats["mean_query_M"],places=6)
        self.assertAlmostEqual(var,self.new_stats["sd_query_M"]**2,places=6)
        self.assertAlmostEqual(cov,self.new_stats["query_size_covariance"],places=5)

    def test_tail_formula_against_enumeration(self):
        a,b,c = .3,.5,.75
        for n in range(12):
            cdf = fsum(a*b*c*(1-a)**(i-1)*(1-b)**(j-1)*(1-c)**(k-1)
                       for i in range(1,n+1) for j in range(1,n-i+1)
                       for k in range(1,n-i-j+1))
            self.assertAlmostEqual(mp.survival((a,b,c),n),1-cdf,places=12)

    def test_tradeoff(self):
        a,b = self.old_stats,self.new_stats
        self.assertAlmostEqual(a["mean_bytes"],73432.12427,places=4)
        self.assertAlmostEqual(b["mean_bytes"],73131.57197,places=4)
        self.assertAlmostEqual(b["mean_query_M"],29.24369,places=4)
        self.assertEqual((a["median_bytes"],b["median_bytes"]),(73486,73201))
        self.assertAlmostEqual(b["probability_at_goal"],1.)
        self.assertLess(b["query_tail_over_M"][100],.0104)
        self.assertEqual(set(b["wire_pmf"]),{72944,73087,73201})
        delta=mp.compare(a,b)
        self.assertTrue(67 < delta["delta_ms"] < 68)

    def test_strict_score_and_wire_targets(self):
        self.assertEqual((mp.SCORE,mp.SIZE_LIMIT),(400000,73224))
        legal = [mp.FRONT+n for n in occ.wire_lengths(ROOT)]
        self.assertEqual({n for n in legal if n<mp.SIZE_LIMIT},{72944,73087,73201})
        self.assertEqual(max(self.new_stats["wire_pmf"]),mp.GOAL)
        p = self.new_stats["joint_success_by_nonquery_s"]
        self.assertAlmostEqual(p[5.4],.25663673,places=6)
        self.assertAlmostEqual(p[5.325],.60444588,places=6)
        self.assertEqual(p[5.5],0.)
        self.assertEqual([p[t] for t in sorted(p)],sorted(p.values(), reverse=True))


if __name__ == "__main__":
    unittest.main()
