"""首次可拆尾长的精确计数与独立轨道校验。仅用 Python 标准库。"""
from fractions import Fraction as F
from diag_breath import report
from collections import Counter
from collatz import positive, odd


def counts(k):
    """u 模 2^k 的奇剩余类，含起点就可拆的 r=k 类。"""
    positive(k)
    first = {}
    for r in range(k, 0, -1):
        first[r] = 2**(k-r) - sum(
            first[s] for s in range(r+1, k+1) if pow(3, s-r, 2**r) == 1)
    assert min(first.values()) >= 0 and sum(first.values()) == 2**(k-1)
    return first


def bounds(m, K):
    positive(m)
    positive(K)
    # 相对全体奇数的权重为 2^-k，再除以不可拆密度 1/3。
    lo = sum(F(3 * sum(c for r, c in counts(k).items() if m <= r < k),
               2**(2*k-1)) for k in range(2, K+1))
    return lo, lo + F(3, 2**K)


def reference_kg(x):
    bits = bin(x)[2:]
    prefix = bits.rstrip('1')
    return len(bits)-len(prefix), len(prefix)-len(prefix.rstrip('0'))


def reference_step(x):
    odd(x)
    t = 3*x+1
    while t % 2 == 0:
        t //= 2
    return t


def exit_state(x):
    odd(x)
    if x == 1:
        raise ValueError("1 是终点")
    for _ in range(reference_kg(x)[0]):
        k, g = reference_kg(x)
        if k <= g:
            return x, k
        x = reference_step(x)
    raise ArithmeticError("未能在理论上界内退出")


def verify():
    for k in range(2, 15):
        # 取 u>1，避开有限二进制全 1 的特殊约定。
        actual = Counter(exit_state((u << k)-1)[1]
                         for u in range(2**k+1, 2**(k+1), 2))
        assert actual == Counter(counts(k)), (k, actual)
    print('Complete residue checks passed: k=2..14')


if __name__ == '__main__':
    verify()
    print('k=5', counts(5))
    for m in (2, 3, 4, 5):
        a, b = bounds(m, 60)
        print('r >=', m, 'bounds x 10^15 (rounded out)',
              int(a*10**15), -((-b*10**15)//1))
    for limit in (10000, 1000000):
        report(limit)
