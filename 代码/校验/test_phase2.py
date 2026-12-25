"""第二阶段回归。"""
import unittest
from fractions import Fraction as F
from collatz import S, breathe, in_A, kg, split_bound, Status
from exit_distribution import bounds
from phase2_density import law, entries, uniform
from phase2_check import certified


class PhaseTwo(unittest.TestCase):
    def test_examples(self):
        for n, expected in [(3,(1,4,1)), (27,(1,2,31)), (231,(2,3,587)),
                            (351,(1,1,791)), (43,(3,8,7))]:
            r = breathe(n)
            self.assertEqual((r.b,r.c,r.last), expected)
        self.assertEqual(breathe(43,0).c, 0)
        self.assertEqual(breathe(43,2).c, 4)
        self.assertIs(breathe(43,2).status, Status.LIMIT)

    def test_blocks(self):
        for x in range(3, 30000, 2):
            if in_A(x):
                continue
            k = kg(x)[0]
            y = S(x)
            if k == 1:
                self.assertLessEqual(4*(y-1), 3*(x-1))
            elif k == 2:
                self.assertEqual(kg(y), (1,1))
                self.assertLessEqual(16*(S(y)-1), 9*(x-1))
            else:
                self.assertTrue(in_A(y))
            self.assertGreater(split_bound(x), 0)

    def test_entry_classes(self):
        for r in (1,2):
            for a in range(1,10):
                classes = entries(r,a)
                for v in range(1, 1 << (r+a), 2):
                    count = sum(v % (1 << q) == z for z,q in classes)
                    valid = v % (1 << r) == 1 and all(
                        (v-3**h) % (1 << (r+h)) for h in range(1,a+1))
                    self.assertEqual(count, int(valid))

    def test_density(self):
        j, growth, err = law()
        p, p_hi = bounds(3,60)
        self.assertTrue(0 < err < F(3,10**6))
        self.assertTrue(j[2,3] <= F(1,32) <= j[2,3]+err)
        one = sum(v for (b,c),v in j.items() if b == 1)
        self.assertTrue(one <= p_hi+F(1,4) and one+err >= p+F(1,4))
        self.assertTrue(F(46039,100000) < growth < growth+err < F(46040,100000))
        self.assertEqual(uniform(0,0),4)
        self.assertEqual(uniform(1,1),1)
        # 两个 s=2 单步、一个 c=4 双步、s=3 后接立即返回。
        self.assertEqual(uniform(2,4),4+4+1)

    def test_low_bits(self):
        q = 14
        for n in range(1, 1 << q, 2):
            fixed = certified(n, q)
            if fixed:
                for h in (1, 7):
                    r = breathe(n + (h << q))
                    self.assertEqual((r.a,r.b,r.c), fixed)
                    self.assertIs(r.status, Status.COMPLETE)


if __name__ == '__main__':
    unittest.main()
