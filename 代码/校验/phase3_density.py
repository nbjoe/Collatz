"""Two breaths from compatible odd residue classes. No floating-point decisions."""
from collections import Counter
from fractions import Fraction as F

from collatz import v2


def classes(z, q, K):
    """Partition z mod 2^q by k and A/D, omitting k>K. Weight is conditional."""
    k = v2(z+1)
    if k == q:
        if q <= K:
            for digit in (0, 1):
                for u, m, j, inside, w in classes(z+(digit << q), q+1, K):
                    yield u, m, j, inside, w/2
    elif k <= K:
        if z >> k or q >= 2*k:
            yield z, q, k, bool((z >> k) % (1 << k)), F(1)
        else:
            # g not yet fixed. Refine up to and including bit 2*k-1.
            for j in range(q, 2*k):
                yield z+(1 << j), j+1, k, True, F(1, 2**(j+1-q))
            yield z, 2*k, k, False, F(1, 2**(2*k-q))


def sources(source, K):
    if source == 'A':
        for k in range(2, K+1):
            for g in range(1, k):
                yield (1 << (k+g))+(1 << k)-1, k+g+1, F(3, 2**(k+g))
    elif source == 'H':
        # Image under S of uniform D with k>=3.
        for k in range(3, K+1):
            yield 3*(1 << (k-1))-1, 2*k-1, F(24, 2**(2*k-1))
    else:
        yield *source, F(1)


def walk(z, q, K, p, c, r, mass):
    """Return (R, #S, #divisions, endpoint class or uniform suffix tag, mass)."""
    if q == 1:
        assert r
        yield r, p, c, 'U', mass
        return
    for u, m, k, inside, w in classes(z, q, K):
        prob = mass*w
        if inside and r:
            yield r, p, c, (u, m), prob
            continue
        R = r if inside or r else k
        t = 3*u+1
        s = v2(t)
        if s >= m:
            # s=m+j, P(j)=2^(-j-1). Quotient uniform odd, independent of j.
            assert R
            yield R, p+1, c+m, 'G', prob
        else:
            yield from walk((t >> s) % (1 << (m-s)), m-s, K,
                            p+1, c+s, R, prob)


def branches(source, K):
    rows = Counter()
    for z, q, w in sources(source, K):
        for r, p, c, tag, prob in walk(z, q, K, 0, 0, 0, w):
            rows[r, p, c, tag] += prob
    return rows

def halve(x, bits=1):
    """No rounding is allowed in the integer weight tables."""
    if x & ((1 << bits)-1):
        raise ArithmeticError("insufficient weight precision")
    return x >> bits


def renew(seeds, J):
    """Paths starting at uniform odd points. Stop before A or D_{>=3}."""
    prev2 = prev = [0]*(J+1)
    for p in range(1, J+1):
        row = [0]*(J+1)
        geo = 0
        for j in range(p, J+1):
            geo = halve(geo + seeds[p, j, 'G'])
            w = seeds[p, j, 'U'] + geo
            if j >= 2:
                w += halve(prev[j-2], 2)
            if j >= 4:
                w += halve(prev2[j-4], 4)
            if w:
                yield p, j, w
            row[j] = w + halve(row[j-1])
        prev2, prev = prev, row


def law_from(rows, J, unit, keep_r):
    """Rows (R,p,c,endpoint), in units of 1/(3*unit). Only renewal j is capped."""
    from collections import defaultdict
    seeds = defaultdict(Counter)
    for (r, p, c, tag), w in rows.items():
        value, rem = divmod(unit*w.numerator, w.denominator)
        if rem:
            raise ArithmeticError("insufficient prefix precision")
        if isinstance(tag, tuple):
            yield r, p, c, tag, 3*value
        elif c <= J:
            seeds[r if keep_r else 0][p, c, tag] += value
    for r, seed in seeds.items():
        for p, c, value in renew(seed, J):
            yield r, p, c, 'A', value
            yield r, p+1, c+1, 'H', halve(value, 3)


def slope_cdf(rows, J, unit):
    """Integer comparisons for the law of 3**p / 2**c."""
    from bisect import bisect_right
    from itertools import accumulate
    weights = Counter()
    for _, p, c, _, w in law_from(rows, J, unit, False):
        weights[p,c] += w
    bits = max((c for p,c in weights), default=0)
    pairs = sorted((3**p << (bits-c), w) for (p,c),w in weights.items())
    keys = [k for k,w in pairs]
    cumulative = list(accumulate((w for k,w in pairs), initial=0))

    def down(p, c):
        # No equality, as the combined exponent of 3 is positive.
        return cumulative[bisect_right(keys, (1 << (bits+c)) // 3**p)]
    return cumulative[-1], down


def two_breaths(K=22, J=110):
    """Subprobability table (event -> [mass, second down, final below start])."""
    from collections import defaultdict
    if K < 5 or J < 6:
        raise ValueError("K >= 5 and J >= 6 required")
    unit = 1 << (5*K+J+8)
    den = 3*unit
    data = defaultdict(Counter)
    initial = branches('A', K)
    first = defaultdict(list)
    for r, p, c, tag, w in law_from(initial, J, unit, True):
        first[tag].append((r,p,c,w))
    first_grew = 0
    for tag, group in first.items():
        rows = initial if tag == 'A' else branches(tag, K)
        size, down = slope_cdf(rows, J, unit)
        if size > den:
            raise ArithmeticError("non-disjoint second cylinders")
        falls = down(0,0)
        for r, p, c, w in group:
            grew = 3**p > 1 << c
            if grew:
                first_grew += w
            labels = ['all', 'grow' if grew else 'fall', f'R={r}']
            if r >= 3:
                labels.append('R>=3')
            if grew and r < 3:
                labels.append('grow,R<=2')
            final = down(p,c)
            for label in labels:
                row = data[label]
                row['mass'] += w*size
                row['down'] += w*falls
                row['below'] += w*final
    mass = den**2
    omitted = mass - data['all']['mass']
    if omitted < 0:
        raise ArithmeticError("non-disjoint first cylinders")
    return data, mass, omitted, F(first_grew, den)


def limits(numerator, denominator, unassigned):
    """Put all missing mass inside the conditioning event, either side."""
    return F(numerator, denominator+unassigned), F(numerator+unassigned, denominator+unassigned)


def outward(lo, hi, digits=10):
    scale = 10**digits
    return (int(lo*scale), -((-hi*scale)//1))


def report(K, J):
    data, mass, gap, first = two_breaths(K, J)
    print(f'K={K}, J={J}, unassigned={float(F(gap,mass)):.12g}, bounds x 10^10')
    print('first growth:', outward(first, first+F(gap,mass)))
    print('second growth and R=3:', outward(
        F(data['R=3']['mass']-data['R=3']['down'],mass),
        F(data['R=3']['mass']-data['R=3']['down']+gap,mass)))
    for key in ('all','grow','fall','grow,R<=2','R>=3',*(f'R={r}' for r in range(1,11))):
        row = data.get(key)
        if not row:
            continue
        print(key, 'weight', outward(F(row['mass'], mass), F(row['mass']+gap,mass)),
              'second down', outward(*limits(row['down'], row['mass'], gap)),
              'net down', outward(*limits(row['below'], row['mass'], gap)))


if __name__ == '__main__':
    report(40, 220)
