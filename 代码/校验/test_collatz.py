"""运行方式见项目 README。"""
import unittest
from collections import Counter
from fractions import Fraction
from collatz import B, S, T, Status, breathe, first_split, in_A, kg, v2
from diag_breath import sample
from exit_distribution import bounds, counts, exit_state, reference_kg, reference_step


class Foundations(unittest.TestCase):
    def test_domain(self):
        for x in (0, -1, False, 3.0, "3"):
            for fn in (T, v2, kg, S, B):
                with self.assertRaises(ValueError):
                    fn(x)
        for x in (1, 2, 5, 19):
            with self.assertRaises(ValueError):
                breathe(x)
        for bad in (-1, True, 0.5):
            with self.assertRaises(ValueError):
                breathe(3, bad)
        for fn in (first_split, exit_state):
            with self.assertRaises(ValueError):
                fn(1)

    def test_one(self):
        self.assertEqual((T(1), T(4), T(2), S(1)), (4, 2, 1, 1))
        self.assertEqual(kg(1), (1, 0))
        self.assertFalse(in_A(1))
        self.assertEqual(first_split(19), (19, 0))

    def test_all_ones(self):
        for k in (2, 3, 8, 64, 128, 512, 4096):
            n = (1 << k)-1
            self.assertEqual(kg(n), (k, 0))
            self.assertEqual(kg(S(n)), (k-1, 1))
            self.assertEqual(first_split(n)[0], exit_state(n)[0])

    def test_no_early_return(self):
        r = breathe(7)  # 7 -> 11 -> 17 -> 13 -> 5 -> 1
        self.assertEqual((r.a, r.b, r.split, r.last, r.end), (2, 3, 17, 1, None))
        self.assertIs(r.status, Status.HIT_ONE)
        self.assertIsNone(B(7))

    def test_cutoff(self):
        self.assertEqual(breathe(43, 0).last, 65)
        self.assertIs(breathe(43, 2).status, Status.LIMIT)
        with self.assertRaises(TimeoutError):
            B(43, 2)
        self.assertEqual(B(43, 3), 7)
        self.assertIsNone(B(3, 1))
        self.assertEqual(B(27, 1), 31)
        self.assertEqual(B(351), 791)

    def test_reference(self):
        for n in range(3, 20000, 2):
            self.assertEqual(kg(n), reference_kg(n))
            self.assertEqual(S(n), reference_step(n))
            self.assertEqual(first_split(n)[0], exit_state(n)[0])
            if not in_A(n):
                continue
            r = breathe(n)
            x = n
            for j in range(1, r.a + r.b + 1):
                x = reference_step(x)
                k, g = reference_kg(x)
                if j < r.a + r.b:
                    self.assertNotEqual(x, 1)
                    self.assertEqual(k > g, j < r.a)
            self.assertEqual(x, r.last)
            self.assertTrue(x == 1 or in_A(x))
            if r.R >= 3:
                self.assertEqual(r.b, 1)
                self.assertGreater(r.end, n)

    def test_counts(self):
        for k in range(2, 15):
            actual = Counter(kg(first_split((u << k)-1)[0])[0]
                             for u in range(2**k+1, 2**(k+1), 2))
            self.assertEqual(actual, Counter(counts(k)))
        lo, hi = bounds(2, 60)
        self.assertLessEqual(lo, Fraction(7, 16))
        self.assertGreaterEqual(hi, Fraction(7, 16))
        self.assertEqual(hi-lo, Fraction(3, 2**60))

    def test_statistics(self):
        t, groups = sample(10000)
        self.assertEqual(t.outcomes, Counter({Status.COMPLETE:1629, Status.HIT_ONE:41}))
        self.assertEqual(sum(g.outcomes[Status.COMPLETE] for g in groups.values()), 1629)
        self.assertEqual(len(groups[8].logs), 39)
        self.assertEqual(t.grew, 771)
        self.assertAlmostEqual(t.gm, 0.44736419770355457, places=12)
        cut, _ = sample(10000, 0)
        self.assertEqual(cut.outcomes, Counter({Status.LIMIT:1670}))
        self.assertIsNone(cut.gm)

    def test_million(self):
        t, _ = sample(1000000)
        self.assertEqual(t.outcomes, Counter({Status.COMPLETE:165648, Status.HIT_ONE:1024}))
        self.assertEqual(sum(c for r,c in t.exits.items() if r >= 4), 5179)
        self.assertEqual(t.grew, 76739)
        self.assertAlmostEqual(t.gm, 0.3705425196573567, places=12)


if __name__ == "__main__":
    unittest.main()
