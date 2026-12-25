"""Tests for the deterministic earlier-R construction and the visible suffix."""
import unittest

from collatz import first_split, kg, v2
from phase4_history import (
    alignment, certificate, check_agreement, check_suffix, direct_history,
    high_route, signature, small_suffix, start, trace, upstream,
)


class BreathHistory(unittest.TestCase):
    def test_short_example(self):
        pair = []
        for r, d in ((13, 3), (77, 1)):
            for j in (0, 1, 4, 23, 101):
                n = start(r, j)
                v = 1 + (1 + 3*j) * 2**r
                self.assertEqual(kg(n), (r + 1, 1))
                self.assertEqual(first_split(n), (2**r * v - 1, 1))
                rows = trace(n, 4)
                self.assertEqual(tuple(b.R for b in rows), (r, 5, 3, 1))
                self.assertEqual(signature(rows[2]), (4, 1, 3, 1, 1, 1))
                y = rows[3].start
                self.assertEqual(y, 12 * 3**(r-3) * v - 1)
                self.assertEqual(y % 1024, 1003)
                self.assertEqual(rows[3].last > y, d == 1)
                self.assertEqual(((27*y+23)//32) % 256, 111 if d == 3 else 15)
                if not j:
                    pair.append(y)
        self.assertEqual(pair[0], 5805461483)
        self.assertEqual(v2(abs(pair[1]-pair[0])), 10)

    def test_order_formula_against_exhaustive(self):
        for r in range(5, 260, 8):
            p = high_route(r)
            self.assertEqual(p[-2:], (5, 3))
            for a, b in zip(p, p[1:]):
                choices = [t for t in range(1, a) if pow(3, a-t, 1 << t) == 1]
                self.assertEqual(max(choices), b)
            rows = trace(start(r), len(p))
            self.assertEqual(tuple(b.R for b in rows), p)

    def test_full_history(self):
        for m, k in ((0, 3), (1, 3), (0, 4)):
            pair = [direct_history(m, k, d) for d in (1, 3)]
            self.assertEqual(len(pair[0]), len(pair[1]))
            self.assertNotEqual(pair[0][0].R, pair[1][0].R)
            for b, c in zip(pair[0][-m-3:-1], pair[1][-m-3:-1]):
                self.assertEqual(signature(b), signature(c))
            for b, c in zip(pair[0][-m-3:], pair[1][-m-3:]):
                self.assertEqual((kg(b.start), b.R), (kg(c.start), c.R))
                self.assertEqual((b.start-c.start) % 2**(k+6), 0)
            self.assertEqual(kg(pair[0][-1].last)[0], k-1)
            self.assertEqual(kg(pair[1][-1].last)[0], k)
            self.assertEqual(v2(abs(pair[0][-1].start - pair[1][-1].start)), k+6)

    def test_congruence_classes(self):
        for m in range(5):
            for k in range(3, 11):
                L = 3*m + 2*k + 8
                pair = []
                for d in (1, 3):
                    r = upstream(m, k, d)
                    got = certificate(m, k, d, r)
                    larger = certificate(m, k, d, r + 2**(L-2))
                    self.assertEqual(got, larger)
                    with self.assertRaises(ArithmeticError):
                        certificate(m, k, 4-d, r)
                    pair.append(got)
                check_agreement(*pair, m, k)

    def test_time_alignment(self):
        for r in (5, 13, 77, 1189):
            lifted = r + (1 << (r-2))
            self.assertEqual(high_route(lifted), (lifted,) + high_route(r))
        for m, k in ((0, 3), (1, 3), (2, 4), (20, 17)):
            (r, i), (s, j) = alignment(m, k)
            self.assertEqual(len(high_route(r))+i, len(high_route(s))+j)
        r = upstream(0, 3, 3)
        self.assertEqual(certificate(0, 3, 3, r),
                         certificate(0, 3, 3, r + (1 << (r-2))))

    def test_materialized_suffixes(self):
        for m, k in ((0, 3), (1, 4), (32, 13), (128, 32), (1000, 128)):
            pair = []
            for d in (1, 3):
                records = trace(small_suffix(m, k, d), m+1)
                check_suffix(records, m, k, d)
                pair.append([b.start for b in records])
            check_agreement(*pair, m, k)

    def test_domain(self):
        for args in ((-1, 4, 1), (1, 2, 3), (1, 4, 5), (True, 3, 1)):
            with self.assertRaises(ValueError):
                upstream(*args)
        with self.assertRaises(ValueError):
            high_route(7)


if __name__ == "__main__":
    unittest.main()
