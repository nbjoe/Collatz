"""第五阶段。模奇数的命中、回返及最大质因数迭代。运行时不写文件。"""
from collections import Counter
from functools import lru_cache
from math import gcd, prod

from collatz import odd_step, positive


def W(n):
    if type(n) is not int or n < 0:
        raise ValueError("层数必须为非负整数")
    u = (1, 2)
    for _ in range(n):
        u = u + u + (1, 1)
    return u


def affine(ds, k=3, b=1):
    """逐步除以 ds 中的实际除数，返回 A,D,C 使 D*y=A*x+C。"""
    positive(k)
    positive(b)
    a, d, c = 1, 1, 0
    for e in ds:
        positive(e)
        a, d, c = k*a, d*e, k*c + b*d
    return a, d, c


def coefficients(u):
    u = tuple(u)
    for s in u:
        positive(s)
    return affine([1 << s for s in u])


def least(u):
    """终点为奇数的条件给出唯一低位类。"""
    a, d, c = coefficients(u)
    return (d-c) * pow(a, -1, 2*d) % (2*d)


def actual(u, x):
    out = [x]
    for s in u:
        x, t = odd_step(x)
        if s != t:
            raise ValueError("轨道不匹配")
        out.append(x)
    return out


def first_hits(u, m):
    """每个输入剩余类首次命中 0 的下标，含起点，未命中记 None。"""
    positive(m)
    if m % 2 == 0:
        raise ValueError("模数必须为奇数")
    invs = []
    for s in u:
        positive(s)
        invs.append(pow(2, -s, m))
    hits = {}
    for r in range(m):
        y = r
        hits[r] = 0 if y == 0 else None
        if y == 0:
            continue
        for j, inv in enumerate(invs, 1):
            y = (3*y+1)*inv % m
            if y == 0:
                hits[r] = j
                break
    return hits


def spacing(n):
    """计算实现 W(n+1) 的起点下界，区分常数倍与精确的仿射增益。"""
    if n < 2:
        raise ValueError("模 5 回返要求 n >= 2")
    u = W(n)
    a, d, c = coefficients(u)
    m = gcd(a-d, c)
    gap = 4*d*m
    refined = max(1, (d*gap - c + a-d-1)//(a-d))
    old = 1 << ((1 << n)+1)
    x = least(W(n+1))
    y = actual(u, x)[-1]
    if m % 5 or (y-x) % gap or x < max(refined, 10*old):
        raise ArithmeticError("间距或下界检验未通过")
    return m, old, 10*old, refined, x


@lru_cache(maxsize=200000)
def largest(n):
    """用于小整数实验的试除，n >= 2。"""
    positive(n)
    if n < 2:
        raise ValueError("1 没有质因数")
    p = 2
    while p*p <= n:
        while n % p == 0:
            n //= p
            if n == 1:
                return p
        p = 3 if p == 2 else p+2
    return n


def potential(b, x):
    return x+(b+1)*((x-1) % (b+1))


def bound(k, b):
    return k+b+2*(b+1)*b


def canonical(seq):
    i = seq.index(min(seq))
    return tuple(seq[i:]+seq[:i])


def scan(k, b, limit, *, steps=10000, cap=10**9):
    """按原始 N 和按质数各计一次。超限的起点以 None 单列，不推断发散。"""
    for value in (k, b, limit, steps, cap):
        positive(value)
    known = {}
    all_n, primes = Counter(), Counter()
    for n in range(2, limit+1):
        p = p0 = largest(n)
        path, seen = [], {}
        while p not in known and p not in seen:
            if len(path) >= steps or k*p+b > cap:
                cycle = None
                break
            seen[p] = len(path)
            path.append(p)
            p = largest(k*p+b)
        else:
            cycle = known[p] if p in known else canonical(path[seen[p]:])
            for q in path:
                known[q] = cycle
        all_n[cycle] += 1
        if n == p0:
            primes[cycle] += 1
    return all_n, primes


def short47():
    """Lean 的 short47 给出严格截断。只从可能的最小质数开始，逐条检查至第 9 步。"""
    limit = 600000
    if not all((4*limit+7)**t < (4**t+7)*limit**t for t in range(1, 10)):
        raise ArithmeticError("截断条件未满足")
    prime = bytearray([1])*limit
    prime[0:2] = bytes(2)
    for p in range(2, limit):
        if prime[p] and p*p < limit:
            for j in range(p*p, limit, p):
                prime[j] = 0
    cycles = []
    peak = 0
    for p in range(2, limit):
        if not prime[p]:
            continue
        seq = [p]
        for _ in range(9):
            value = 4*seq[-1]+7
            peak = max(peak, value)
            y = largest(value)
            if y == p:
                cycles.append(tuple(seq))
                break
            if y < p:  # p 不可能为此环的最小项
                break
            seq.append(y)
    return sum(prime), cycles, peak


def certificate(cycle, k, b):
    """直接检查每个最大质因数和闭环方程，不用整除条件替代动力学。"""
    if not cycle or len(set(cycle)) != len(cycle):
        raise ValueError("需要一个最小周期")
    ds = []
    for x, y in zip(cycle, cycle[1:]+cycle[:1]):
        if largest(k*x+b) != y:
            raise ValueError("下一项不是最大质因数")
        ds.append((k*x+b)//y)
    a, d, c = affine(ds, k, b)
    if d <= a or (d-a)*cycle[0] != c or prod(ds) != d:
        raise ArithmeticError("周期方程不符")
    return ds, a, d, c


if __name__ == "__main__":
    for n, m in [(2, 5), (3, 7), (3, 11)]:
        print("W", n, "mod", m, first_hits(W(n), m))
    print("n, gcd, previous, x10, affine, least")
    for n in range(2, 6):
        print(n, *spacing(n))
    print("short47", short47())
    for k, b in [(4, 7), (3, 1)]:
        all_n, primes = scan(k, b, 100000)
        print("K,B", k, b, "unresolved", all_n[None])
        for cycle in all_n:
            if cycle is not None:
                print(cycle, all_n[cycle], primes[cycle], certificate(cycle, k, b))
