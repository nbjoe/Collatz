"""Exact one-breath direction probabilities given (k,g)=(2,1) and h mod 2^m."""
from fractions import Fraction as F

from collatz import v2


def late_growth(w, q):
    """Probability of D_{>=3} in an odd class modulo 2**q."""
    if q == 1:
        return F(1,24)
    if q == 2:
        return F(1,12) if w == 3 else F(0)
    k = v2(w+1)
    if k == q:
        return F(4, 3*(1 << q))
    if k < 3 or (w-(1 << k)+1) % (1 << min(q, 2*k)):
        return F(0)
    return F(1, 1 << max(0, 2*k-q))


def growth(h, m):
    if type(m) != int or m < 1 or type(h) != int or h % 2 != 1:
        raise ValueError('need m>=1 and odd h')
    y = (9*h+4) % (1 << m)
    if m == 1:
        return F(37,96)
    if y % 4 == 3:
        if m == 2:
            return F(3,4)
        if m == 3:
            return F(1,2) if y == 3 else F(1)
        return F(int(y % 16 != 3))
    if m == 2:
        return F(1,48)
    if y % 8 != 1:
        return F(0)
    w = ((3*y+1)//4) % (1 << (m-2))
    return late_growth(w, m-2)


def evaluate(m):
    total = error = ambiguous = 0
    for h in range(1, 1 << m, 2):
        p = growth(h,m)
        total += p
        error += min(p,1-p)
        ambiguous += 0 < p < 1
    count = 1 << (m-1)
    return F(total, count), F(ambiguous,count), F(error,count)


if __name__ == '__main__':
    print('m  growth  ambiguous  best-error')
    for m in (1,2,3,4,6,8,12,16):
        print(m, *evaluate(m))
