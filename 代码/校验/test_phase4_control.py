"""Checks for the fourth-stage controls and their stopping conventions."""
import unittest

from collatz import breathe, in_A, kg, odd_step, split_bound
from phase4_control import Affine, MODELS, SingleChange, observe, peak_certificate, scan


def repeated_halves(q, r, x):
    value = q*x + r
    exponent = 0
    while value % 2 == 0:
        exponent += 1
        value //= 2
    return value, exponent


def low_word(step, x, bit_count):
    """All exponents determined by the given low bits. Keep going at 1."""
    exponents = []
    while bit_count > 1:
        x, s = step(x)
        if s >= bit_count:
            break
        exponents.append(s)
        bit_count -= s
    return tuple(exponents)


class ControlTests(unittest.TestCase):
    def test_domains(self):
        for q, r in ((1, 1), (0, 1), (2, 1), (3, -1), (3, 2), (True, 1)):
            with self.assertRaises(ValueError):
                Affine(q, r)
        for i in (None, -1, 3.0, True):
            with self.assertRaises(ValueError):
                observe(odd_step, 3, i)
        with self.assertRaises(ValueError):
            Affine(5).rank(3)
        with self.assertRaises(ValueError):
            SingleChange(2)
        with self.assertRaises(ValueError):
            observe(Affine(5), 2)

    def test_affine_steps(self):
        for model in MODELS:
            for n in range(1, 2000, 2):
                self.assertEqual(model(n), repeated_halves(model.q, model.r, n))

    def test_original_model(self):
        for n in range(3, 10_001, 2):
            if in_A(n):
                ref = breathe(n)
                t = observe(Affine(3), n, 200)
                self.assertEqual((t.a, t.split, t.b, t.c, t.status, t.points[-1]),
                                 (ref.a, ref.split, ref.b, ref.c, ref.status.value, ref.last))
        c = scan(Affine(3))
        self.assertEqual(c["finished_D"], 4999)
        for name in ("a_long", "b_long", "c_short", "growth_mismatch"):
            self.assertEqual(c[name], 0)

    def test_limits_and_stopping_at_one(self):
        model = Affine(5)
        self.assertEqual(model(1), (3, 1))
        self.assertEqual(observe(model, 1, 0).status, "hit_one")
        self.assertIsNone(observe(model, 3).split)
        for n, expected in ((0, "limit_A"), (1, "limit_A"),
                            (2, "limit_D"), (3, "complete")):
            self.assertEqual(observe(model, 43, n).status, expected)
        self.assertEqual(observe(model, 1087, 6).status, "limit_D")
        self.assertEqual(observe(model, 1087, 7).status, "cycle_D")

    def test_cycles_and_phase_failures(self):
        t = observe(Affine(5), 1087)
        self.assertEqual(t.points, (1087, 1359, 1699, 531, 83, 13, 33, 83))
        self.assertEqual((t.a, t.status, t.complete_D), (2, "cycle_D", False))
        for model, cycle in ((Affine(5), (43, 27, 17, 43)),
                             (Affine(5, 3), (3, 9, 3)), (Affine(7, 5), (3, 13, 3)),
                             (Affine(3, 5), (31, 49, 19, 31))):
            t = observe(model, cycle[0])
            self.assertEqual((t.status, t.points), ("complete", cycle))
        for model, n in ((Affine(5), 11), (Affine(7), 3), (Affine(11), 7)):
            self.assertGreater(observe(model, n).a, kg(n)[0]-1)
        for model, n in ((Affine(5), 21), (Affine(7), 19), (Affine(11), 71)):
            t = observe(model, n)
            self.assertTrue(t.complete_D)
            self.assertLess(t.c, 2*t.b-1)
            self.assertGreater(t.points[-1], n)
            self.assertNotIn((t.b, t.c), ((1, 1), (2, 3)))

    def test_general_rank_and_exact_k_law(self):
        for q in range(3, 18, 2):
            for r in range(1, 18, 2):
                if (q+r) % 4:
                    continue
                f = Affine(q, r)
                for n in range(3, 1024, 4):
                    k = kg(n)[0]
                    y, s = f(n)
                    self.assertEqual(s, 1)
                    self.assertEqual(f.rank(y), f.rank(n)-1)
                    self.assertGreater(y, n)
                    if q == r+2:
                        self.assertEqual(kg(y)[0], k-1)
                    if in_A(n):
                        t = observe(f, n, f.rank(n)-1)
                        self.assertIsNotNone(t.a)
                        self.assertLess(t.a, f.rank(n))

    def test_finite_word_residues(self):
        # For any odd r, multiplying the residue by r carries qn+1 to qn+r.
        for bits in range(2, 12):
            for q in (3, 5, 7, 11):
                f = Affine(q)
                for m in range(1, 1 << bits, 2):
                    word = low_word(f, m, bits)
                    for r in (3, 5):
                        n = (r*m) % (1 << bits)
                        self.assertEqual(low_word(Affine(q, r), n, bits), word)

    def test_single_change_preserves_both_phase_lengths(self):
        for j in (3, 4, 7, 30, 128):
            f = SingleChange(j)
            original = observe(odd_step, f.seed)
            changed = observe(f, f.seed)
            self.assertEqual(original.points, (f.seed, f.site, (18 << j)-5))
            self.assertEqual(changed.points, (f.seed, f.site, f.seed))
            self.assertEqual((changed.a, changed.b, changed.c), (1, 1, 2))
            self.assertEqual(changed.exponents, original.exponents)
        step = SingleChange(3)
        modified = 0
        for n in range(3, 10_001, 2):
            t = observe(step, n, 200)
            ref = observe(odd_step, n, 200)
            self.assertEqual((t.a, t.split, t.exponents, t.status),
                             (ref.a, ref.split, ref.exponents, ref.status))
            self.assertTrue(t.complete_D)
            self.assertLessEqual(t.b, split_bound(t.split))
            self.assertGreaterEqual(t.c, 2*t.b-1)
            self.assertEqual(t.points[-1] > t.split, (t.b, t.c) in ((1, 1), (2, 3)))
            modified += t.points[-1] != ref.points[-1]
        self.assertGreater(modified, 0)

    def test_peak_certificate(self):
        with self.assertRaises(TimeoutError):
            peak_certificate(27, 1)
        peak, seed, longest = peak_certificate()
        self.assertEqual((peak, seed, longest), (18_997_161_173, 704_511, 111))
        self.assertLess(peak, SingleChange(30).site)
        x = seed
        reached = [seed]
        while x >= seed:
            x, _ = repeated_halves(3, 1, x)
            reached.append(x)
        self.assertEqual(max(reached), peak)


if __name__ == "__main__":
    unittest.main()
