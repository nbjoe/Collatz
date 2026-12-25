"""Finite trajectories, deterministic large samples, and explicit families."""
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random

from collatz import S, breathe, in_A, kg


def pair(m):
    """Opposite signs with identical (2,1,h mod 2^m)."""
    k = max(3, m)
    mod = 1 << (2*k+5)
    targets = ((1 << k)-1, 3*(1 << k)-1)
    return tuple(mod + (32*w-23)*pow(27, -1, mod) % mod for w in targets)


def streak(m, q=1):
    """A run of m complete growing breaths; (k,g)=(2,1) at each endpoint."""
    if m < 1 or q < 1:
        raise ValueError("positive m,q required")
    return (q << (3*m+4))-5


def verify_families():
    for m in (1,2,3,4,6,8,12,16,32,64,256,512):
        a,b = pair(m)
        assert kg(a) == kg(b) == (2,1)
        assert (a-b) % (1 << (m+3)) == 0
        assert breathe(a).last > a and breathe(b).last < b
    for m in (1,2,4,10,100,1000):
        n = streak(m)
        x = n
        for i in range(1,m+1):
            r = breathe(x)
            assert (r.a,r.b,r.c) == (1,1,2)
            assert r.last > x and kg(r.last) == (2,1)
            assert r.last+5 == 9**i * ((n+5) >> (3*i))
            x = r.last


def random_A(bits, size, seed):
    rng = Random(seed)
    while size:
        n = (1 << (bits-1)) | (rng.getrandbits(bits-2) << 1) | 1
        if in_A(n):
            yield n
            size -= 1


def scan(numbers, horizon=20):
    """HIT_ONE is absorbing. No limit truncation, no dropping short orbits."""
    if horizon < 2:
        raise ValueError('horizon >= 2 required')
    lookup = lru_cache(maxsize=100000)(breathe)
    groups = defaultdict(Counter)
    at = defaultdict(Counter)
    matrix = defaultdict(Counter)
    for n in numbers:
        f = lookup(n)
        y = f.last
        sec = lookup(y) if y != 1 else None
        z = sec.last if sec else 1
        k,g = kg(n)
        matrix[min(k,8)][min(kg(y)[0],8)] += 1
        grew = y > n
        group = ['all', 'grow' if grew else 'fall' if y<n else 'equal', f'R={f.R}']
        if f.R >= 3:
            assert kg(y) == (f.R-1,1)
            group.append('R>=3')
            if f.R % 2 and f.R >= 5 or f.R >= 8 and f.R % 4 == 0:
                assert z > y
            if f.R in (4,6):
                assert z < y
            if f.R == 3:
                w = S(S(S(y)))
                assert (z>y) == (f.a == 1 and w == (27*y+23)//32
                                  and (27*y+23)%32 == 0 and not in_A(w) and kg(w)[0]>=3)
        elif grew:
            group.append('grow,R<=2')
        if (k,g) == (2,1):
            group.append('natural_21')
        for name in group:
            row = groups[name]
            row['N'] += 1
            row['grow'] += grew
            row['second_down'] += z < y
            row['below'] += z < n
            row['hit1'] += y == 1
            row['hit2'] += z == 1 and y > 1
            row['next_k2'] += kg(y)[0] == 2
        x = n
        consecutive = True
        for m in range(1,horizon+1):
            previous = x
            if m == 1:
                x = y
            elif m == 2:
                x = z
            elif x > 1:
                x = lookup(x).last
            consecutive = consecutive and x > previous
            if m in (1,2,3,4,5,6,8,10,15,20,horizon):
                row = at[m]
                row['above'] += x > n
                row['hit'] += x == 1
                row['equal'] += x == n
                row['consecutive'] += consecutive
    lookup.cache_clear()
    return groups, at, matrix


def show(data):
    groups, at, matrix = data
    fields = ('N','grow','second_down','below','hit1','hit2','next_k2')
    print('group', *fields)
    for name in ('all','grow','fall','grow,R<=2','R>=3','natural_21',*(f'R={r}' for r in range(3,11))):
        print(name, *(groups[name][field] for field in fields))
    print('m above hit equal consecutive')
    for m,row in at.items():
        print(m, row['above'], row['hit'], row['equal'], row['consecutive'])
    print('k -> 1 2 3 4 5 6 7 >=8')
    for k,row in sorted(matrix.items()):
        print(k, *(row[j] for j in range(1,9)))


def long_sample(bits=1024, size=2048, seed=31028, marks=(10,40,80)):
    """Fixed-length large inputs. Return statistics by trajectory, not by endpoint."""
    from math import exp, log
    from statistics import median
    data = {i: Counter() for i in marks}
    rates = defaultdict(list)
    for n in random_A(bits,size,seed):
        x = n
        steps = twos = k2 = 0
        for i in range(1, max(marks)+1):
            if x == 1:
                break
            r = breathe(x)
            x = r.last
            steps += r.a+r.b
            twos += r.a+r.c
            k2 += kg(x)[0] == 2
            if i in data and x != 1:
                rates[i].append(exp((log(x)-log(n))/i))
                data[i].update(steps=steps, twos=twos, k2=k2, count=1)
    print('long sample', bits, size, seed, 'm count steps/m twos/m k2 median-rate')
    for i,row in data.items():
        length = i * row['count']
        if length:
            print(i, row['count'], *(row[a]/length for a in ('steps','twos','k2')),
                  median(rates[i]))
        else:
            print(i, 0, 'no complete observations')


if __name__ == '__main__':
    verify_families()
    print('All A up to one million')
    show(scan(n for n in range(3,1000001,2) if in_A(n)))
    print('128-bit A, 32768 draws, seed=31027')
    show(scan(random_A(128,32768,31027)))
    long_sample()
