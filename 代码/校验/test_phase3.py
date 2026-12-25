"""Analytic special cases, independent dyadic counts, and two-step regressions."""
from collections import Counter
from fractions import Fraction as F
import unittest

from collatz import breathe, in_A, kg
from exit_distribution import bounds, reference_kg, reference_step
from phase3_bits import evaluate, growth
from phase3_check import scan, verify_families
from phase3_density import branches, classes, law_from, limits, slope_cdf, two_breaths


class PhaseThree(unittest.TestCase):
    def test_partition(self):
        # Exhaust all low words, omitting k>5, and check each conditional mass.
        K = 5
        for q in range(1, 8):
            for z in range(1, 1 << q, 2):
                actual = Counter()
                for u,m,k,a,prob in classes(z,q,K):
                    self.assertEqual(u % (1 << q), z)
                    self.assertEqual(prob, F(1, 1 << (m-q)))
                    actual[k,a] += prob
                counted = Counter()
                for n in range(z, 1 << (2*K), 1 << q):
                    # Append 1 above the observed bits to avoid all-ones exceptions.
                    k,g = reference_kg(n + (1 << (2*K)))
                    if k <= K:
                        counted[k,k>g] += F(1, 1 << (2*K-q))
                self.assertEqual(actual, counted)

    def test_uniform_renewal(self):
        # Enumerate words of D1/D2 blocks without the row recurrence.
        for kind in ('G','U'):
            J = 13
            unit = 1 << 64
            totals = Counter()
            def extend(p,c,w):
                totals[p,c,'A'] += w/3
                totals[p+1,c+1,'H'] += w/24
                for length in (1,2):
                    for s in range(2*length,J-c+1):
                        extend(p+length,c+s,w/(1 << s))
            if kind == 'U':
                extend(1,2,F(1))
            else:
                for j in range(J-1):
                    extend(1,2+j,F(1,2 << j))
            table = law_from({(1,1,2,kind):F(1)},J,unit,True)
            result = Counter()
            for _,p,c,tag,w in table:
                result[p,c,tag] += F(w,3*unit)
            self.assertEqual(totals,result)

    def test_density_against_identities(self):
        data, mass, gap, first = two_breaths(18,95)
        self.assertLess(F(gap,mass), F(1,5000))
        self.assertLessEqual(first,F(460392247807,10**12))
        self.assertGreaterEqual(first+F(gap,mass),F(460392247643,10**12))
        r = data['R=3']
        self.assertLessEqual(r['mass']-r['down'],mass//1024)
        self.assertGreaterEqual(r['mass']-r['down']+gap,mass//1024)
        for k in (4,6):
            self.assertEqual(data[f'R={k}']['down'],data[f'R={k}']['mass'])
        for k in (5,7,8,9,12):
            self.assertEqual(data[f'R={k}']['down'],0)
        lo,hi = bounds(3,45)
        self.assertLessEqual(data['R>=3']['mass'], hi*mass)
        self.assertGreaterEqual(data['R>=3']['mass']+gap,lo*mass)
        lo,hi = limits(data['grow']['below'],data['grow']['mass'],gap)
        self.assertTrue(F(527,1000) < lo <= hi < F(529,1000))

    def test_biased_source(self):
        unit = 1 << 190
        # n=11 mod 16 is the entire (2,1) class.
        mass,down = slope_cdf(branches((11,4),20),88,unit)
        self.assertLessEqual(F(mass-down(0,0),3*unit),F(37,96))
        self.assertGreaterEqual(1-F(down(0,0),3*unit),F(37,96))

    def test_two_breath_paths(self):
        def reference(n):
            if n==1:
                return 1
            visited_D = False
            for _ in range(100):
                n = reference_step(n)
                k,g = reference_kg(n)
                if n==1 or (visited_D and k>g):
                    return n
                visited_D |= k<=g
            raise AssertionError('reference step limit')
        for n in range(3, 20000, 2):
            if in_A(n):
                y = reference(n)
                self.assertEqual(breathe(n).last, y)
                self.assertEqual(1 if y==1 else breathe(y).last, reference(y))
        groups,at,matrix = scan(n for n in range(3,10001,2) if in_A(n))
        self.assertEqual(groups['all']['N'],1670)
        self.assertEqual(groups['grow']['N'],771)
        self.assertEqual(at[1]['hit'],41)
        self.assertEqual(sum(r[1] for r in matrix.values()),41)
        self.assertEqual(at[2]['consecutive'],771-groups['grow']['second_down'])

    def test_bit_laws(self):
        for m in range(1,14):
            p,ambiguity,risk = evaluate(m)
            self.assertEqual(p,F(37,96))
            if m >= 6:
                q = m-2
                self.assertEqual(ambiguity,F((q+1)//2,1 << (q+1)))
                self.assertEqual(risk,F(1,6*4**(q//2)))
            for h in range(1,1 << min(m,8),2):
                self.assertEqual(growth(h,m),
                                 (growth(h,m+1)+growth(h+(1 << m),m+1))/2)
        verify_families()

    def test_history_examples(self):
        for n,y,z in ((31,107,91), (127,971,11), (4655,10475,13259),
                      (351,791,167), (703,1583,3563)):
            self.assertEqual(breathe(n).end,y)
            self.assertEqual(breathe(y).end,z)
        for n in range(11, 100000, 16):
            h = (n-3)//8
            # If this cell has probability zero or one, all ordinary lifts agree.
            # The exceptional all-ones values are omitted only in density formulas.
            p = growth(h,12)
            y = 9*h+4
            if (3*y+1)%8 == 4 and kg((3*y+1)//4)[1] == 0:
                continue
            if p in (0,1):
                self.assertEqual(breathe(n).last > n,bool(p))


if __name__ == '__main__':
    unittest.main()
