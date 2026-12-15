"""Run python3 -B tools/test_median_policy.py from submissions/final."""
import contextlib
import hashlib
import json
import io
import re
import unittest
from unittest.mock import patch
from bisect import bisect_left
from decimal import Decimal
from pathlib import Path
from math import fsum

import median_policy as mp

ROOT = Path(__file__).resolve().parents[1]
import occupancy as occ
import opening_policy as fitter
import projected_risk as risk

CAP = 58491
PAYLOADS = [58035, 58149, 58234, 58291, 58348, 58405, 58434, 58462, CAP]
WIRES = {72767, 72881, 72966, 73023, 73080, 73137, 73166, 73194, 73223}


class PolicyTests(unittest.TestCase):
    """Re-run the #359 checks using its pinned Rust lookup tables."""
    premium = 275
    counts = [1,28,39]
    # SHA-256 of json.dumps([L0,L1,L2]) from #359 open6.rs.
    table_hash = "abff6c07da544b1c780ae20f028feb11734313c89e2f57b911d1b8f0f42cd854"

    @classmethod
    def setUpClass(cls):
        cls.lengths, cls.installed = occ.policy(ROOT)
        if cls.premium == 275:
            # Scope the historical fit to this class. Leave the active pair
            # of modules untouched for the tests of the installed candidate.
            for module in (mp, fitter):
                ctx = patch.object(module, "TOP_PRICE", 275)
                ctx.start()
                cls.addClassCleanup(ctx.stop)
        cls.all_lengths = occ.wire_lengths(ROOT)
        args = cls.lengths, occ.LEVELS, occ.PAIRED
        full = cls.all_lengths, occ.LEVELS, occ.PAIRED
        cls.new = mp.fit(*args)
        if hashlib.sha256(json.dumps(cls.new).encode()).hexdigest() != cls.table_hash:
            raise AssertionError("opening fit no longer matches its Rust table digest")
        if cls.premium == 275:
            # The historical arrays are absent from today's Rust. Verify the
            # pinned fit above, then use a linear scan independent of mp.limit.
            def lookup(table):
                def bound(rem):
                    for start, cut in reversed(table):
                        if start <= rem:
                            return min(rem,cut)
                    return rem
                return bound
            cls.installed = [lambda _: 25360, lookup(cls.new[1]), lookup(cls.new[2])]
        cls.old_stats = mp.analyze(*full, mp.fit(*full))
        cls.new_stats = mp.analyze(*args, cls.new)

    def test_diagnostics_track_all_emitted_sizes(self):
        from check_runs import ALLOWED
        from stream_diag import H19
        self.assertEqual(H19, WIRES)
        self.assertEqual(ALLOWED, WIRES)
        self.assertEqual({n + occ.FRONT for n in self.lengths}, WIRES)

    def test_table_regeneration_and_lookup(self):
        self.assertEqual([len(t) for t in self.new], self.counts)
        self.assertEqual(self.new[0], [(CAP,25360)])
        self.assertEqual(fitter.fit(self.lengths), self.new)
        self.assertEqual(self.installed[0](CAP),25360)
        for i in (1,2):
            for rem in range(CAP+1):
                bound = self.installed[i](rem)
                self.assertEqual(bound,mp.limit(self.new[i],rem))
                self.assertTrue(0 <= bound <= rem)

    def test_full_decoder_and_search_are_distinct(self):
        params = (ROOT/"prover/crates/fs6/src/params.rs").read_text()
        rust = fitter.RUST.read_text()
        cuts = re.search(r'PB_COMPACT_CUTS: .*?if B_VARLEN \{ &\[([\d, ]+)\]',params)[1]
        self.assertEqual(self.all_lengths, sorted(59061-int(d) for d in cuts.split(",")))
        self.assertEqual(len(self.all_lengths),10)
        self.assertEqual(self.lengths,PAYLOADS)
        self.assertEqual((occ.FRONT, occ.RESERVE, occ.TARGET), (14732,570,73223))
        self.assertEqual(self.all_lengths, PAYLOADS + [59061])
        self.assertEqual(rust.count("payload_cap - 570\n"),1)
        self.assertEqual(rust.count("let rem = cap.saturating_sub(payload.len());"),2)
        self.assertIn("payload_cap == fs6::params::PB_COMPACT_PAYLOAD && payload_cap == 59_061",rust)
        self.assertIn("Some((&mut payload, search_cap))",rust)
        self.assertIn("fs6::params::compact_payload_len(payload.len())",rust)
        self.assertLess(rust.index("assert!(len <= search_cap"),rust.index("payload.resize(len, 0)"))
        # Check every payload, including an exhausted search returning too much.
        for used in range(59062):
            padded = self.all_lengths[bisect_left(self.all_lengths,used)]
            self.assertEqual(padded <= CAP, used <= CAP)
            if used <= CAP:
                self.assertEqual(padded,self.lengths[bisect_left(self.lengths,used)])
                self.assertIn(padded+mp.FRONT,WIRES)
            else:
                self.assertEqual(padded+mp.FRONT,73793)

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
        self.assertEqual(limits[1:], ([30,30,30],[256,4096,1000000]))
        bounds = risk.exhaustion(occ,mp,self.new,self.installed,CAP,limits)
        self.assertEqual([r["min_cut"] for r in bounds["levels"]],[25360,17231,15899])
        self.assertLess(Decimal(bounds["union_upper"]), Decimal("8.257e-27"))
        self.assertEqual(Decimal(bounds["union_upper"]), Decimal("8.256772e-27"))
        self.assertEqual([row["nonce_miss_upper"] for row in bounds["levels"]],
                         ["1.791269E-32","1.069462E-32","8.256743E-27"])
        self.assertEqual([row["tries_miss_upper"] for row in bounds["levels"]],
                         ["9.329183E-158","6.030816E-206","1.911407E-14880"])
        for row in bounds["levels"]:
            self.assertLess(Decimal(row["nonce_miss_upper"]), Decimal("8.257e-27"))

    def test_fit_stability(self):
        self.assertEqual((mp.PRICE, mp.RATE), (66.,.005))
        self.assertEqual((mp.PRICE, mp.RATE), (fitter.PRICE, fitter.RATE))
        for rate in (.001,.003):
            args = self.lengths, occ.LEVELS, occ.PAIRED
            alternate = mp.fit(*args, rate=rate)
            self.assertEqual(fitter.fit(self.lengths, rate=rate), alternate)
            self.assertLess(abs(mp.analyze(*args, alternate)["mean_bytes"] - self.new_stats["mean_bytes"]), 2)
        self.assertEqual((mp.TOP_PRICE, fitter.TOP_PRICE), (self.premium, self.premium))

    def test_forward_moments(self):
        with contextlib.redirect_stdout(io.StringIO()):
            mean,work,var,cov = occ.evaluate("ref",(self.lengths,self.installed),extras=[])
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
        self.assertAlmostEqual(b["mean_bytes"],73096.20246,places=4)
        self.assertAlmostEqual(b["mean_query_M"],26.652728,places=5)
        self.assertAlmostEqual(b["sd_query_M"],18.988303,places=5)
        self.assertEqual((a["median_bytes"],b["median_bytes"]),(73793,73137))
        self.assertAlmostEqual(b["probability_at_goal"],1.)
        self.assertLess(b["query_tail_over_M"][100],.00574)
        self.assertEqual(set(b["wire_pmf"]),WIRES)
        self.assertAlmostEqual(b["wire_pmf"][73223],.08620317)
        self.assertLess(b["wire_pmf"][73223],.09)
        delta=mp.compare(a,b)
        self.assertTrue(52 < delta["delta_ms"] < 53)

    def test_strict_score_and_wire_targets(self):
        self.assertEqual((mp.SCORE,mp.SIZE_LIMIT),(400000,73224))
        legal = [mp.FRONT+n for n in occ.wire_lengths(ROOT)]
        self.assertEqual({n for n in legal if n<mp.SIZE_LIMIT},WIRES)
        self.assertEqual(max(self.new_stats["wire_pmf"]),mp.GOAL)
        p = self.new_stats["joint_success_by_nonquery_s"]
        self.assertAlmostEqual(p[5.4],.30408218,places=6)
        self.assertAlmostEqual(p[5.325],.66143631,places=6)
        self.assertAlmostEqual(p[5.35],.56190452,places=6)
        self.assertEqual(p[5.5],0.)
        self.assertEqual([p[t] for t in sorted(p)],sorted(p.values(), reverse=True))


class ZeroPremiumTests(PolicyTests):
    """Exercise the deployed tables and every wire and exhaustion check."""
    premium = 0
    counts = [1,28,41]
    table_hash = "df78e976f1c0516e986f9ff93f886db2c8a08e5d2a4e4fcd201efacd1fdd2c46"

    def test_tradeoff(self):
        a,b = self.old_stats,self.new_stats
        self.assertAlmostEqual(a["mean_bytes"],73476.52801,places=4)
        self.assertAlmostEqual(b["mean_bytes"],73106.189632,places=5)
        self.assertAlmostEqual(b["mean_query_M"],26.310816345,places=7)
        self.assertAlmostEqual(b["sd_query_M"],18.984627166,places=7)
        self.assertEqual((a["median_bytes"],b["median_bytes"]),(73793,73137))
        self.assertAlmostEqual(b["probability_at_goal"],1.)
        self.assertEqual(set(b["wire_pmf"]),WIRES)
        pmf = [0.034463246804361, 0.052955234873594, 0.079482609519484,
               0.085623718786776, 0.127002671800238, 0.186085710910288,
               0.125462906111584, 0.141949105996303, 0.166974795197371]
        for size,p in zip(sorted(WIRES),pmf,strict=True):
            self.assertAlmostEqual(b["wire_pmf"][size],p,places=12)
        tail = {50: .108061203490647, 100: .005747822812828,
                150: .000293429894566, 200: .000015323156871}
        self.assertEqual(set(b["query_tail_over_M"]),set(tail))
        for million,p in tail.items():
            self.assertAlmostEqual(b["query_tail_over_M"][million],p,places=12)
        self.assertAlmostEqual(mp.compare(a,b)["delta_ms"],50.66493877,places=6)

    def test_strict_score_and_wire_targets(self):
        self.assertEqual((mp.SCORE,mp.SIZE_LIMIT),(400000,73224))
        legal = [mp.FRONT+n for n in occ.wire_lengths(ROOT)]
        self.assertEqual({n for n in legal if n<mp.SIZE_LIMIT},WIRES)
        self.assertEqual(max(self.new_stats["wire_pmf"]),mp.GOAL)
        p = self.new_stats["joint_success_by_nonquery_s"]
        self.assertAlmostEqual(p[5.4],.30914098,places=6)
        self.assertAlmostEqual(p[5.325],.66637701,places=6)
        self.assertAlmostEqual(p[5.35],.56766124,places=6)
        self.assertEqual(p[5.5],0.)
        self.assertEqual([p[t] for t in sorted(p)],sorted(p.values(), reverse=True))

    def test_expected_product_vs_359(self):
        args = self.lengths,occ.LEVELS,occ.PAIRED
        with patch.object(mp,"TOP_PRICE",275):
            ref = mp.fit(*args)
        self.assertEqual(hashlib.sha256(json.dumps(ref).encode()).hexdigest(), PolicyTests.table_hash)
        a,b = mp.analyze(*args,ref),self.new_stats
        self.assertAlmostEqual(b["mean_bytes"]-a["mean_bytes"],9.9871683,places=5)
        self.assertAlmostEqual(b["mean_query_M"]-a["mean_query_M"],-.3419117,places=6)
        self.assertGreater(b["wire_pmf"][73223],a["wire_pmf"][73223])
        self.assertLess(b["query_tail_over_M"][50],a["query_tail_over_M"][50])
        for million in (100,150,200):
            self.assertGreater(b["query_tail_over_M"][million],a["query_tail_over_M"][million])
        # E[bytes * seconds] includes the byte/trial covariance. These are
        # modeled costs, with no parallel overshoot or measured CPU timing.
        # The difference is affine in both prices, so the corners bound the
        # full rectangle of fixed costs and seconds per million nonce trials.
        def cost(d,fixed,per_million):
            return ((fixed + per_million*d["mean_query_M"])*d["mean_bytes"]
                    + per_million*d["query_size_covariance"])
        def delta(fixed,price):
            return cost(b,fixed,price)-cost(a,fixed,price)
        edges = [delta(t,p) for t in (5.20,5.35) for p in (.004,.006)]
        self.assertAlmostEqual(min(edges),-96.605,places=3)
        self.assertAlmostEqual(max(edges),-45.594,places=3)
        self.assertAlmostEqual(delta(5.30,.00491763),-68.811,places=3)
        self.assertTrue(all(d < 0 for d in edges))


if __name__ == "__main__":
    unittest.main()
