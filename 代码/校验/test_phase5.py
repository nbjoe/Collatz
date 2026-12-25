"""第五阶段回归测试。与实际 S 轨道、小区间直接枚举交叉核对。"""
import unittest
from itertools import product
from math import gcd

from collatz import S
from phase5 import (W, actual, affine, bound, canonical, certificate, coefficients,
                    first_hits, largest, least, potential, scan, short47, spacing)


class OddModTests(unittest.TestCase):
    def test_crt_orbits(self):
        for n in range(5):
            for u in product((1, 2, 3), repeat=n):
                a, d, c = coefficients(u)
                r = least(u)
                self.assertTrue(0 < r < 2*d and r % 2)
                for m in (1, 3, 5, 9, 15):
                    tab = first_hits(u, m)
                    inputs = set()
                    for t in range(m):
                        x = r+2*d*t
                        inputs.add(x % m)
                        path = actual(u, x)
                        j = next((j for j, y in enumerate(path) if y % m == 0), None)
                        self.assertEqual(tab[x % m], j)
                        self.assertEqual(d*path[-1], a*x+c)
                    self.assertEqual(len(inputs), m)

    def test_exact_windows(self):
        for n, m, times in [(2, 5, [0, 3, 5, 1, 9]), (3, 7, [0, 2, 1, 15, 8, 4, 10]),
                            (3, 11, [0, 7, 3, 10, 15, 6, 13, 1, 2, 4, 12])]:
            self.assertEqual(list(first_hits(W(n), m).values()), times)
            self.assertIn(None, first_hits(W(n)[:max(times)-1], m).values())

    def test_distinguish_return_and_hit(self):
        for u, covers, returns in [((1, 1), False, True), (W(2)[:9], True, False),
                                   (W(2), True, True)]:
            a, d, c = coefficients(u)
            self.assertEqual(None not in first_hits(u, 5).values(), covers)
            self.assertEqual(gcd(a-d, c) % 5 == 0, returns)

    def test_spacing(self):
        self.assertEqual(spacing(2), (5, 32, 320, 304011, 113898163451))
        for n in range(2, 9):
            m, old, simple, sharp, x = spacing(n)
            a, d, c = coefficients(W(n))
            self.assertEqual(simple, 10*old)
            self.assertTrue(simple < sharp <= x)
            self.assertTrue((a-d)*(sharp-1)+c < 4*d*d*m <= (a-d)*sharp+c)
            self.assertEqual(actual(W(n+1), x)[len(W(n))] % m, x % m)

    def test_avoid(self):
        for m in (1, 3, 5*7*11, 3*5*7*11*13):
            x = (1 << 101)*m-1
            path = actual([1]*100, x)
            self.assertTrue(all((y+1) % m == 0 for y in path))
            self.assertTrue(all(a < b for a, b in zip(path, path[1:])))

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            first_hits([1,2], 4)
        with self.assertRaises(ValueError):
            actual([1], 5)
        with self.assertRaises(ValueError):
            coefficients([0])
        with self.assertRaises(ValueError):
            spacing(1)


class PrimeTests(unittest.TestCase):
    def test_scan(self):
        totals, primes = scan(4, 7, 100000)
        self.assertEqual(totals, {(7,): 381, (3, 19, 83, 113, 17, 5): 92172,
                                  (43, 179, 241, 971, 1297, 1039, 181): 7446})
        self.assertEqual({len(c): v for c, v in primes.items()}, {1: 1, 6: 8881, 7: 710})
        for cyc in totals:
            ds, a, d, c = certificate(cyc, 4, 7)
            self.assertEqual((d-a)*cyc[0], c)
            self.assertEqual(len(ds), len(cyc))

    def test_short47(self):
        count, cycles, peak = short47()
        self.assertEqual(count, 49098)
        self.assertEqual(cycles, [(3, 19, 83, 113, 17, 5), (7,),
                                  (43, 179, 241, 971, 1297, 1039, 181)])
        self.assertGreater(peak, 600000)
        for cycle in cycles:
            certificate(cycle, 4, 7)

    def test_31(self):
        totals, _ = scan(3, 1, 100000)
        self.assertEqual(totals, {(2, 7, 11, 17, 13, 5): 99999})
        self.assertEqual((S(23), largest(3*23+1)), (35, 7))

    def test_original_inputs(self):
        self.assertEqual(largest(12), 3)
        self.assertEqual([largest(4*p+7) for p in (47, 13, 59)], [13, 59, 3])
        self.assertEqual(canonical([5, 3, 19, 83, 113, 17]), (3, 19, 83, 113, 17, 5))
        self.assertEqual(affine([1, 1, 3, 27, 15, 9], 4, 7), (4096, 10935, 20517))

    def test_caps(self):
        self.assertEqual(scan(4, 7, 50, cap=2)[0], {None: 49})
        self.assertEqual(scan(4, 7, 2, steps=1)[0], {None: 1})
        with self.assertRaises(ValueError):
            certificate((3, 19), 4, 7)
        with self.assertRaises(ValueError):
            largest(1)

    def test_potential_any_prime_divisor(self):
        for b in range(1, 9):
            for k in range(1, 10):
                for x in range(2, 301):
                    z = k*(x+b)
                    while z > 1:
                        y = largest(z)
                        self.assertTrue(potential(b, y) <= bound(k, b) or
                                        potential(b, y) < potential(b, x))
                        z //= y

    def test_small_bruteforce(self):
        primes = [i for i in range(2, 501) if all(i % j for j in range(2, i))]
        for x in range(2, 501):
            self.assertEqual(largest(x), max(p for p in primes if x % p == 0))


if __name__ == "__main__":
    unittest.main()
