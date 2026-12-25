"""以 A 中起点等权。用有理数计算 (b,c) 联合分布和增长密度包围区间。"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from collatz import v2
from exit_distribution import bounds


def entries(r, a):
    """v 模 2^q 的互斥类，x=2^r v-1 为第 a 步首次可拆点。"""
    cells = [(1, r)]
    for h in range(1, a+1):
        stop = r+h
        bad = pow(3, h, 1 << stop)
        keep = []
        for z, q in cells:
            if (bad-z) % (1 << q):
                keep.append((z, q))
            else:
                # 每层保留与 bad 首次在该位不同的一支。
                for j in range(q, stop):
                    keep.append(((bad ^ (1 << j)) % (2 << j), j+1))
        cells = keep
    return cells


def prefixes(z, q, b, c, mass):
    """x=z mod 2^q。输出 (b,c,是否剩余均匀奇数,质量)。"""
    if q == 1:
        yield b, c, True, mass
        return
    if q == 2 and z == 3:
        for t in (3, 7, 11, 15):
            yield from prefixes(t, 4, b, c, mass/4)
        return
    if z % 4 == 1:
        length, t = 1, 3*z+1
    elif z % 16 == 3 and q >= 4:
        length, t = 2, 9*z+5
    elif q == 3 and z == 3:
        for u in (3, 11):
            yield from prefixes(u, 4, b, c, mass/2)
        return
    else:
        # 已排除 k=1 与可拆的 k=2；其余在 A 停止或从 D_{>=3} 一步返回。
        k = v2(z+1)
        if k == q:
            p = F(4, 3 * 2**q)
        elif k < 3 or (z+1-(1 << k)) % (1 << min(q, 2*k)):
            p = F(0)
        else:
            p = F(1, 2**max(0, 2*k-q))
        yield b, c, False, mass*(1-p)
        yield b+1, c+1, False, mass*p
        return
    s = v2(t)
    if s >= q:
        # t/2^q 均匀，额外消去 j 位的条件概率为 2^(-j-1)。
        # 以 q 位为起点，余下几何级数由下游按截断展开。
        yield b+length, c+q, 'geometric', mass
    else:
        yield from prefixes((t >> s) % (1 << (q-s)), q-s, b+length, c+s, mass)


@lru_cache(None)
def uniform(b, c):
    """均匀奇数开始，已在 A 则 b=c=0。系数单位 1/(12*2^c)。"""
    if b < 0 or c < 0 or c < 2*b-1:
        return 0
    seed = 4 * (b == c == 0) + int(b == c == 1)
    return seed + cumulative(b-1, c-2) + cumulative(b-2, c-4)


@lru_cache(None)
def cumulative(b, c):
    if b < 0 or c < 0:
        return 0
    return uniform(b, c) + cumulative(b, c-1)


@lru_cache(None)
def tail(b, c, geometric):
    if b < 0 or c < 0:
        return F(0)
    if geometric:
        return F(cumulative(b, c), 24 << c)
    return F(uniform(b, c), 12 << c)


def law(A=20, B=36, C=100):
    """a<=A 时展开 R=1,2。R>=3 单列。b<=B,c<=C 之外的质量计入误差。"""
    if min(A, B, C) < 1:
        raise ValueError("截断参数须为正")
    joint = defaultdict(F)
    joint[1, 1] = bounds(3, 60)[0]  # 此组可拆段与整次呼吸均增长
    growth = joint[1, 1]
    pending = defaultdict(F)
    for a in range(1, A+1):
        for r in (1, 2):
            for v, q in entries(r, a):
                weight = F(3, 1 << (a+r+q-1))
                for b, c, kind, p in prefixes((v << r)-1, q+r, 0, 0, weight):
                    if p and b <= B and c <= C:
                        pending[a, b, c, kind] += p
    for (a, b, c, kind), p in pending.items():
        for i in range((B-b if kind else 0)+1):
            for j in range(max(0, 2*i-1), (C-c if kind else 0)+1):
                f = tail(i, j, kind == 'geometric') if kind else F(1)
                if f:
                    w = p*f
                    joint[b+i, c+j] += w
                    if 3**(a+b+i) > 1 << (a+c+j):
                        growth += w
    missing = 1-sum(joint.values())
    assert 0 <= missing <= 1
    return joint, growth, missing


def interval(lo, error):
    scale = 10**12
    return int(lo*scale), -((-(lo+error)*scale)//1)


if __name__ == '__main__':
    joint, growth, error = law(32, 65, 210)
    print('intervals x 10^12; A=32 B=65 C=210')
    print('unassigned', float(error))
    print('whole growth', interval(growth, error))
    print('D growth', interval(joint[1,1]+joint[2,3], error))
    for b in range(1, 11):
        print('b', b, interval(sum(w for (i,j),w in joint.items() if i == b), error))
    for c in range(1, 8):
        print('c', c, interval(sum(w for (i,j),w in joint.items() if j == c), error))
    print('P(b=2,c=3)', interval(joint[2,3], error))
