"""Run python3 -B tools/test_median_policy.py from an H19 entry."""
import sys
import unittest
from pathlib import Path
from math import fsum

import median_policy as mp

ROOT = Path(__file__).resolve().parents[1]
if not (ROOT/"lean"/"R15Terminal.lean").exists():
    ROOT = Path(__file__).resolve().parent/"fixtures"
    sys.path.insert(0, str(ROOT))
import occupancy as occ
import opening_policy as original


class PolicyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lengths, cls.installed = occ.policy(ROOT)
        args = cls.lengths, occ.LEVELS, occ.PAIRED
        cls.base = mp.fit(*args, penalty=0)
        cls.new = mp.fit(*args)
        cls.old_stats = mp.analyze(*args, cls.base)
        cls.new_stats = mp.analyze(*args, cls.new)

    def test_existing_fit_reproduced(self):
        self.assertEqual([len(t) for t in self.new], [1,26,51])
        self.assertEqual(self.new[0], self.base[0])
        self.assertEqual(self.new[0], [(58999,25783)])
        expected = self.base if ROOT.name == "fixtures" else self.new
        self.assertEqual(original.fit(self.lengths), expected)
        for level, table in enumerate(expected):
            for rem in range(58999 if level == 0 else 0,59000):
                self.assertEqual(self.installed[level](rem), mp.limit(table,rem))

    def test_safety(self):
        self.assertEqual(self.old_stats["min_fit"], self.new_stats["min_fit"])
        for wire in self.new_stats["wire_pmf"]:
            self.assertIn(wire-mp.FRONT,self.lengths)
        for level in [1,2]:
            for rem in range(59000):
                self.assertTrue(0 <= mp.limit(self.new[level],rem) <= rem)
        self.assertLess(max(self.new_stats["log10_attempt_exhaustion"]),-290)

    def test_tail_formula_against_enumeration(self):
        a,b,c = .3,.5,.75
        for n in range(12):
            cdf = fsum(a*b*c*(1-a)**(i-1)*(1-b)**(j-1)*(1-c)**(k-1)
                       for i in range(1,n+1) for j in range(1,n-i+1)
                       for k in range(1,n-i-j+1))
            self.assertAlmostEqual(mp.survival((a,b,c),n),1-cdf,places=12)

    def test_tradeoff(self):
        a,b = self.old_stats,self.new_stats
        self.assertAlmostEqual(a["mean_bytes"],73588.18107,places=4)
        self.assertAlmostEqual(b["mean_bytes"],73564.39192,places=4)
        self.assertAlmostEqual(b["mean_query_M"],19.29742,places=4)
        self.assertEqual((a["median_bytes"],b["median_bytes"]),(73652,73566))
        self.assertGreater(b["probability_at_goal"],.52)
        self.assertLess(b["query_tail_over_M"][100],.00066)
        delta=mp.compare(a,b)
        self.assertGreater(delta["delta_ms"],0)
        self.assertLess(delta["delta_ms"],2.3)
        self.assertLess(delta["delta_percent"],.008)


if __name__ == "__main__":
    unittest.main()
