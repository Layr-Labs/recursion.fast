"""Run python3 -B tools/test_median_policy.py from submissions/final."""
import contextlib
import io
import re
import unittest
from bisect import bisect_left
from decimal import Decimal
from pathlib import Path
from math import fsum

import median_policy as mp

ROOT = Path(__file__).resolve().parents[1]
import occupancy as occ
import opening_policy as fitter
import projected_risk as risk

CAP = 59061
PAYLOADS = [58206, 58348, 58462, 58548, 58633, 58719, 58804, 58890, 58975, CAP]
WIRES = {72938, 73080, 73194, 73280, 73365, 73451, 73536, 73622, 73707, 73793}


class PolicyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lengths, cls.installed = occ.policy(ROOT)
        cls.all_lengths = occ.wire_lengths(ROOT)
        args = cls.lengths, occ.LEVELS, occ.PAIRED
        full = mp.PARENT, occ.LEVELS, occ.PAIRED
        cls.new = mp.fit(*args)
        cls.old_stats = mp.analyze(*full, mp.fit(*full))
        cls.new_stats = mp.analyze(*args, cls.new)

    def test_diagnostics_track_all_emitted_sizes(self):
        from check_runs import ALLOWED
        from stream_diag import H19
        self.assertEqual(H19, WIRES)
        self.assertEqual(ALLOWED, WIRES)
        self.assertEqual({n + occ.FRONT for n in self.lengths}, WIRES)

    def test_table_regeneration_and_lookup(self):
        self.assertEqual([len(t) for t in self.new], [1,24,54])
        self.assertEqual(self.new[0], [(CAP,25731)])
        self.assertEqual(fitter.fit(self.lengths), self.new)
        self.assertEqual(self.installed[0](CAP),25731)
        for i in (1,2):
            for rem in range(CAP+1):
                bound = self.installed[i](rem)
                self.assertEqual(bound,mp.limit(self.new[i],rem))
                self.assertTrue(0 <= bound <= rem)

    def test_search_uses_every_decoder_size(self):
        params = (ROOT/"prover/crates/fs6/src/params.rs").read_text()
        rust = fitter.RUST.read_text()
        cuts = re.search(r'PB_COMPACT_CUTS: .*?if B_VARLEN \{ &\[([\d, ]+)\]',params)[1]
        self.assertEqual(self.all_lengths, sorted(59061-int(d) for d in cuts.split(",")))
        self.assertEqual(len(self.all_lengths),10)
        self.assertEqual(self.lengths,PAYLOADS)
        self.assertEqual((occ.FRONT, occ.RESERVE, occ.TARGET), (14732,0,73793))
        self.assertEqual(self.all_lengths, PAYLOADS)
        self.assertEqual(rust.count("payload_cap - 0\n"),1)
        self.assertEqual(rust.count("let rem = cap.saturating_sub(payload.len());"),2)
        self.assertIn("payload_cap == fs6::params::PB_COMPACT_PAYLOAD && payload_cap == 59_061",rust)
        self.assertIn("Some((&mut payload, search_cap))",rust)
        self.assertIn("fs6::params::compact_payload_len(payload.len())",rust)
        self.assertLess(rust.index("assert!(len <= search_cap"),rust.index("payload.resize(len, 0)"))
        # Check every payload, including an exhausted search returning too much.
        for used in range(CAP+2):
            i = bisect_left(self.all_lengths, used)
            self.assertEqual(i < len(self.all_lengths), used <= CAP)
            if used <= CAP:
                padded = self.all_lengths[i]
                self.assertLessEqual(used, padded)
                if i:
                    self.assertLess(self.all_lengths[i-1], used)
                self.assertIn(padded+mp.FRONT,WIRES)

    def test_all_budget_paths_and_exhaustion(self):
        # Induct over all possible residual capacities after each successful
        # level, including values discarded by the fit's probability cutoff.
        lower = CAP
        for i in range(3):
            states = range(lower,CAP+1)
            least = min(self.installed[i](r) for r in states)
            lower = min(r-self.installed[i](r) for r in states)
            self.assertGreaterEqual(lower,0)
            p = fsum(q for n,q in occ.LEVELS[i] if n <= least)
            self.assertAlmostEqual(p,self.new_stats["min_fit"][i])
        self.assertLess(max(self.new_stats["log10_attempt_exhaustion"]),-513)

    def test_integer_occupancy_and_nonce_exhaustion(self):
        limits = risk.constraints(ROOT)
        self.assertEqual(limits[1:], ([30,30,30],[256,4096,1000000]))
        bounds = risk.exhaustion(occ,mp,self.new,self.installed,CAP,limits)
        self.assertEqual([r["min_cut"] for r in bounds["levels"]],[25731,17345,15985])
        self.assertLess(Decimal(bounds["union_upper"]), Decimal("1.203e-42"))
        for row in bounds["levels"]:
            self.assertLess(Decimal(row["nonce_miss_upper"]), Decimal("1.203e-42"))

    def test_fit_stability(self):
        self.assertEqual((mp.PRICE, mp.RATE), (66.,.005))
        self.assertEqual((mp.PRICE, mp.RATE), (fitter.PRICE, fitter.RATE))
        for rate in (.001,.003):
            args = self.lengths, occ.LEVELS, occ.PAIRED
            alternate = mp.fit(*args, rate=rate)
            self.assertEqual(fitter.fit(self.lengths, rate=rate), alternate)
            other = mp.analyze(*args, alternate)
            self.assertLess(abs(other["mean_bytes"] - self.new_stats["mean_bytes"]), 6)
            self.assertLess(abs(mp.compare(other, self.new_stats)["delta_percent"]), .001)
        self.assertEqual((mp.TOP_PRICE, fitter.TOP_PRICE), (0, 0))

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
        self.assertAlmostEqual(a["mean_bytes"],73476.52801,places=4)
        self.assertAlmostEqual(a["mean_query_M"],16.008102,places=5)
        self.assertAlmostEqual(b["mean_bytes"],73398.64781,places=4)
        self.assertAlmostEqual(b["mean_query_M"],15.562683,places=5)
        self.assertAlmostEqual(b["sd_query_M"],11.618186,places=5)
        self.assertEqual(b["median_bytes"],73451)
        self.assertAlmostEqual(b["probability_at_goal"],1.)
        self.assertLess(b["query_tail_over_M"][100],.000197)
        self.assertEqual(set(b["wire_pmf"]),WIRES)
        self.assertAlmostEqual(b["wire_pmf"][73793],.05690192)
        self.assertLess(mp.compare(a,b,seconds=5.35)["delta_percent"], -.14)
        # The earlier release capped the search at 73,223 bytes with a 275-byte price on that length.
        mp.TOP_PRICE, mp.GOAL = 275, 73223
        try:
            capped = [n for n in mp.PARENT if n + occ.FRONT <= 73223]
            old = mp.analyze(capped, occ.LEVELS, occ.PAIRED, mp.fit(capped, occ.LEVELS, occ.PAIRED))
        finally:
            mp.TOP_PRICE, mp.GOAL = 0, 73793
        self.assertAlmostEqual(old["mean_bytes"],73096.20246,places=4)
        delta=mp.compare(old,a)
        self.assertTrue(-53 < delta["delta_ms"] < -52)
        self.assertLess(delta["delta_percent"], -.43)

    def test_strict_score_and_wire_targets(self):
        self.assertEqual((mp.SCORE,mp.SIZE_LIMIT),(400000,73794))
        legal = [mp.FRONT+n for n in occ.wire_lengths(ROOT)]
        self.assertEqual({n for n in legal if n<mp.SIZE_LIMIT},WIRES)
        self.assertEqual(max(self.new_stats["wire_pmf"]),mp.GOAL)
        p = self.new_stats["joint_success_by_nonquery_s"]
        self.assertAlmostEqual(p[5.4],.38019627,places=6)
        self.assertAlmostEqual(p[5.325],.82972695,places=6)
        self.assertAlmostEqual(p[5.35],.73305022,places=6)
        self.assertEqual(p[5.5],0.)
        self.assertEqual([p[t] for t in sorted(p)],sorted(p.values(), reverse=True))


if __name__ == "__main__":
    unittest.main()
