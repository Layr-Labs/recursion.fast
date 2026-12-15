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

CAP = 58424
PAYLOADS = [57696, 57780, 57864, 57948, 58032, 58116, 58200, 58284, CAP]
WIRES = {72392, 72476, 72560, 72644, 72728, 72812, 72896, 72980, 73120}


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

    def test_diagnostics_track_all_emitted_sizes(self):
        from check_runs import ALLOWED
        from stream_diag import H19
        self.assertEqual(H19, WIRES)
        self.assertEqual(ALLOWED, WIRES)
        self.assertEqual({n + occ.FRONT for n in self.lengths}, WIRES)

    def test_table_regeneration_and_lookup(self):
        self.assertEqual([len(t) for t in self.new], [1,26,49])
        self.assertEqual(self.new[0], [(CAP,25424)])
        self.assertEqual(fitter.fit(self.lengths), self.new)
        self.assertEqual(self.installed[0](CAP),25424)
        for i in (1,2):
            for rem in range(CAP+1):
                bound = self.installed[i](rem)
                self.assertEqual(bound,mp.limit(self.new[i],rem))
                self.assertTrue(0 <= bound <= rem)

    def test_full_decoder_and_search_are_distinct(self):
        params = (ROOT/"prover/crates/fs6/src/params.rs").read_text()
        rust = fitter.RUST.read_text()
        cuts = re.search(r'PB_COMPACT_CUTS: .*?if B_VARLEN \{ &\[([\d, ]+)\]',params)[1]
        self.assertEqual(self.all_lengths, sorted(CAP-int(d) for d in cuts.split(",")))
        self.assertEqual(len(self.all_lengths),9)
        self.assertEqual(self.lengths,PAYLOADS)
        self.assertEqual((occ.FRONT, occ.RESERVE, occ.TARGET), (14696,0,73120))
        self.assertEqual(self.all_lengths, PAYLOADS)
        self.assertEqual(rust.count("payload_cap - 0\n"),1)
        self.assertEqual(rust.count("let rem = cap.saturating_sub(payload.len());"),2)
        self.assertIn("payload_cap == fs6::params::PB_COMPACT_PAYLOAD && payload_cap == 58_424",rust)
        self.assertIn("Some((&mut payload, search_cap))",rust)
        self.assertIn("fs6::params::compact_payload_len(payload.len())",rust)
        self.assertLess(rust.index("assert!(len <= search_cap"),rust.index("payload.resize(len, 0)"))
        # Check every payload, including an exhausted search returning too much.
        for used in range(CAP+1):
            padded = self.all_lengths[bisect_left(self.all_lengths,used)]
            self.assertEqual(padded <= CAP, used <= CAP)
            if used <= CAP:
                self.assertEqual(padded,self.lengths[bisect_left(self.lengths,used)])
                self.assertIn(padded+mp.FRONT,WIRES)
            else:
                self.assertEqual(padded+mp.FRONT,73120)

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
        self.assertLess(max(self.new_stats["log10_attempt_exhaustion"]),-157)

    def test_integer_occupancy_and_nonce_exhaustion(self):
        limits = risk.constraints(ROOT)
        # `narrow`: query fields of 29/28/28 bits (30 before); each level's miss bound stays below the
        # one-shot `g + 5` margin e^-32 = 1.27e-14
        self.assertEqual(limits[1:], ([29,28,28],[256,4096,1000000]))
        bounds = risk.exhaustion(occ,mp,self.new,self.installed,CAP,limits)
        self.assertEqual([r["min_cut"] for r in bounds["levels"]],[25424,17148,15852])
        self.assertLess(Decimal(bounds["union_upper"]), Decimal("1.368e-16"))
        for row in bounds["levels"]:
            self.assertLess(Decimal(row["nonce_miss_upper"]), Decimal("1.364e-16"))

    def test_fit_stability(self):
        self.assertEqual((mp.PRICE, mp.RATE), (66.,.005))
        self.assertEqual((mp.PRICE, mp.RATE), (fitter.PRICE, fitter.RATE))
        for rate in (.001,.003):
            args = self.lengths, occ.LEVELS, occ.PAIRED
            alternate = mp.fit(*args, rate=rate)
            self.assertEqual(fitter.fit(self.lengths, rate=rate), alternate)
            self.assertLess(abs(mp.analyze(*args, alternate)["mean_bytes"] - self.new_stats["mean_bytes"]), 2)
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
        # The search uses every decoder length, so the refit over all ten is the installed policy.
        self.assertEqual(a,b)
        self.assertAlmostEqual(b["mean_bytes"],72727.32754,places=4)
        self.assertAlmostEqual(b["mean_query_M"],13.791531,places=5)
        self.assertAlmostEqual(b["sd_query_M"],10.214555,places=5)
        self.assertEqual(b["median_bytes"],72728)
        self.assertAlmostEqual(b["probability_at_goal"],1.)
        self.assertLess(b["query_tail_over_M"][100],.000199)
        self.assertEqual(set(b["wire_pmf"]),WIRES)
        self.assertAlmostEqual(b["wire_pmf"][73120],.06964230)
        # A bounded search (the seven shortest lengths, as 209c0d23's bounded policy) costs more trials than it saves.
        capped = PAYLOADS[:-2]
        old = mp.analyze(capped, occ.LEVELS, occ.PAIRED, mp.fit(capped, occ.LEVELS, occ.PAIRED))
        self.assertAlmostEqual(old["mean_bytes"],72683.08210,places=4)
        delta=mp.compare(old,b)
        self.assertTrue(-6 < delta["delta_ms"] < -5)
        self.assertLess(delta["delta_percent"], -.03)

    def test_strict_score_and_wire_targets(self):
        self.assertEqual((mp.SCORE,mp.SIZE_LIMIT),(400000,73121))
        legal = [mp.FRONT+n for n in occ.wire_lengths(ROOT)]
        self.assertEqual({n for n in legal if n<mp.SIZE_LIMIT},WIRES)
        self.assertEqual(max(self.new_stats["wire_pmf"]),mp.GOAL)
        p = self.new_stats["joint_success_by_nonquery_s"]
        self.assertAlmostEqual(p[5.4],.78705195,places=6)
        self.assertAlmostEqual(p[5.325],.95499049,places=6)
        self.assertAlmostEqual(p[5.35],.9242634,places=6)
        self.assertAlmostEqual(p[5.5],.03772488,places=6)
        self.assertEqual([p[t] for t in sorted(p)],sorted(p.values(), reverse=True))


if __name__ == "__main__":
    unittest.main()
