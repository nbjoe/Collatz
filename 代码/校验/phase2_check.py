"""独立的模 2^q 前缀穷举，以及实际整数轨道的逐段检验。"""
from collections import Counter
from fractions import Fraction as F
from collatz import Status, breathe, in_A, kg, split_bound, v2
from phase2_density import law


def certified(n, q):
    """只用已知低位正向迭代。位数不足即返回未知，不猜测高位。"""
    a = b = c = 0
    while q > 0:
        z = n % (1 << q)
        k = v2(z+1)
        if k >= q:
            break
        high = z >> k
        if not high and q < 2*k:
            break
        inside = bool(high and v2(high) < k)
        if inside and b:
            return a, b, c
        if not inside and not a:
            return None
        t = 3*z+1
        s = v2(t)
        if s >= q:
            break
        n, q = t >> s, q-s
        if inside:
            a += 1
        else:
            b += 1
            c += s
    return None


def residue_check(q=18):
    """已判定类给出每格的下界，剩余不确定质量保留。"""
    cells = Counter()
    grew = 0
    for n in range(1, 1 << q, 2):
        hit = certified(n, q)
        if hit:
            a, b, c = hit
            cells[b, c] += 1
            grew += 3**(a+b) > 2**(a+c)
    weight = F(3, 1 << (q-1))
    slack = 1 - weight*sum(cells.values())
    joint, growth, error = law()
    assert 0 <= slack < 1
    assert sum(max(F(0), count*weight-joint[key]) for key,count in cells.items()) <= error
    assert weight*grew <= growth+error and growth <= weight*grew+slack
    print('residues', q, 'certified cells', len(cells), 'mass', float(1-slack),
          'growth bounds', float(weight*grew), float(weight*grew+slack))


def sample(upper=1000000):
    counts = Counter()
    peaks = Counter()
    for n in range(3, upper+1, 2):
        if not in_A(n):
            continue
        r = breathe(n)
        x = r.split
        b = c = 0
        while x != 1 and not in_A(x):
            k = kg(x)[0]
            old = x
            length = 2 if k == 2 else 1
            for _ in range(length):
                t = 3*x+1
                while t % 2 == 0:
                    t //= 2
                    c += 1
                x = t
                b += 1
            if k >= 3:
                assert in_A(x)
            else:
                assert (x-1) * 4**length <= (old-1) * 3**length
            assert b <= split_bound(r.split)
        assert (x,b,c) == (r.last,r.b,r.c)
        assert c >= 2*b-1
        assert (x > r.split) == ((b,c) in ((1,1),(2,3)))
        assert (x == 1) == (r.status is Status.HIT_ONE)
        # 唯一的全 1 前驱例外是 3 -> 5 -> 1。
        assert r.R != 1 or n == 3 or (3*r.split+1) % 8 == 4
        counts['starts'] += 1
        counts['hit_one'] += x == 1
        counts['D_grew'] += x > r.split
        counts['whole_grew'] += x > n
        counts['one_step'] += b == 1
        counts['two_step_growth'] += (b,c) == (2,3)
        counts['b_sum'] += b
        counts['c_sum'] += c
        peaks['b_max'] = max(b, peaks['b_max'])
        peaks['c_max'] = max(c, peaks['c_max'])
    print(upper, dict(counts), dict(peaks))
    return counts


if __name__ == '__main__':
    residue_check()
    sample()
