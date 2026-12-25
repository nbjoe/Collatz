"""Fourth-stage history witnesses for the project's 3n+1 breath map.

The two modest upstream examples run the actual odd orbit. The general
construction uses modular certificates, never numbers with 2**r bits.
The small suffix witnesses are separate, actual positive-integer orbits.
"""
from collatz import S, Status, breathe, kg, v2


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def parameters(m, k, d):
    if type(m) is not int or m < 0 or type(k) is not int or k < 3:
        raise ValueError("m >= 0 and k >= 3 must be integers")
    if type(d) is not int or d not in (1, 3):
        raise ValueError("d must be 1 (growth) or 3 (drop)")


def start(r, j=0):
    """One complete residue class with first R=r and a=1. Materialized."""
    if type(r) is not int or r < 3 or r % 2 == 0 or type(j) is not int or j < 0:
        raise ValueError("r odd >= 3, j >= 0 required")
    # 1+2**r == 0 (mod 3) for odd r.
    u = ((1 << r) + 1) // 3 + (j << r)
    return (u << (r + 1)) - 1


def high_route(r):
    """Deterministic R values through the last high split D3."""
    if type(r) is not int or r < 5 or r % 8 != 5:
        raise ValueError("r >= 5, r = 5 (mod 8) required")
    route = [r]
    while r > 3:
        # t<r, 2**(t-2) divides r-t, hence t <= floor(log2 r)+2.
        r = next(t for t in range(min(r - 1, r.bit_length() + 1), 2, -1)
                 if (r - t) % (1 << (t - 2)) == 0)
        route.append(r)
    require(route[-2:] == [5, 3], "missing D5->D3 tail")
    return tuple(route)


def upstream(m, k, d):
    """Construct an earlier R forcing m identical low rises, then sign d."""
    parameters(m, k, d)
    length = 3*m + 2*k + 8
    modulus = 1 << length
    rhs = (80 + (d << (k + 5))) << (3*m + 3)
    # The required odd residue for 3**(r+1) is 1 mod 8. Lift one bit at a time.
    target = (rhs * pow(27 * 9**m, -1, modulus) - 39) % modulus
    require(target % 8 == 1, "wrong initial residue")
    exponent = 0
    power = 1
    jump = 9
    for j in range(3, length):
        if (power ^ target) & (1 << j):
            power = power * jump % modulus
            exponent += 1 << (j - 2)
        jump = jump * jump % modulus
    r = exponent - 1
    if r < length:
        r += 1 << (length - 2)
    require(r >= length and r % 8 == 5 and pow(3, r + 1, modulus) == target,
            "inconsistent lifted R")
    return r


def certificate(m, k, d, r):
    """Verify via forward modular arithmetic, without calling upstream()."""
    parameters(m, k, d)
    length = 3*m + 2*k + 8
    require(r >= length and r % 8 == 5, "insufficient precision at high split")
    p = pow(3, r + 1, 1 << length)
    require(p % 8 == 1, "nonintegral w")
    w = (p - 1) // 8
    require(w % 16 == 11 and v2(w + 5) == 3*m + 4, "wrong entrance into low run")
    # A representative modulo 2**(length-3) suffices at w. Each rise
    # consumes three known bits. The target then has 2*k+5 known bits.
    values = [w]
    for _ in range(m):
        t = values[-1]
        require((t + 5) % 128 == 0, "not a low-to-low rise")
        values.append((9*t + 5)//8)
    t = values[-1]
    require(t % 16 == 11, "wrong last low state")
    require((27*t + 55) % (1 << (2*k + 5)) == d << (k + 5), "wrong final W")
    return values


def alignment(m, k):
    """Return (r, number of symbolic prepends) for signs 1, 3.

    A prepend replaces r by r + 2**(r-2) and extends high_route by one.
    Do not materialize this operation on huge r.
    """
    pair = [upstream(m, k, d) for d in (1, 3)]
    counts = [len(high_route(r)) for r in pair]
    return tuple((r, max(counts)-h) for r, h in zip(pair, counts))


def small_suffix(m, k, d):
    """Materialize w only. These witnesses need not have the specified past."""
    parameters(m, k, d)
    modulus = 1 << (2*k + 1)
    q = (5 + (d << (k + 1))) * pow(27*9**m, -1, modulus) % modulus + modulus
    return (q << (3*m + 4)) - 5


def trace(n, count):
    records = []
    for _ in range(count):
        b = breathe(n)
        require(b.status is Status.COMPLETE, "incomplete breath")
        records.append(b)
        n = b.last
    return records


def signature(b):
    return (*kg(b.start), b.R, b.a, b.b, b.c)


def check_suffix(records, m, k, d):
    """Check actual complete breaths from w through the differing last sign."""
    parameters(m, k, d)
    require(len(records) == m + 1, "wrong suffix length")
    for b in records[:-1]:
        require(signature(b) == (2, 1, 1, 1, 1, 2), "shared record mismatch")
        require(8*(b.last + 5) == 9*(b.start + 5), "wrong affine growth")
    b = records[-1]
    t = b.start
    W = S(S(S(t)))
    require(32*W == 27*t + 23 and (W + 1) % (1 << (2*k)) == d << k,
            "W congruence mismatch")
    if d == 1:
        require(signature(b) == (2, 1, 1, 1, 3, 5) and b.last > t and
                kg(b.last) == (k-1, 1) and 64*b.last == 81*t + 101,
                "growth branch mismatch")
    else:
        require(signature(b) == (2, 1, 1, 1, 2, 4) and b.last < t and
                kg(b.last) == (k, 1) and b.last == W, "drop branch mismatch")


def check_agreement(up, down, m, k):
    """Exact valuation of differences at all m+1 shared low starts."""
    require(len(up) == len(down) == m+1, "wrong pair length")
    for i, (x, y) in enumerate(zip(up, down)):
        require(v2(abs(x-y)) == k + 6 + 3*(m-i), "low bits mismatch")


def direct_history(m, k, d, j=0):
    """Run the full history from a moderate r. Large cases use certificate()."""
    r = upstream(m, k, d)
    if r > 100_000:
        raise ValueError("use certificate() or small_suffix() for this large r")
    high = high_route(r)
    h = len(high)
    rows = trace(start(r, j), h + m + 2)
    require(rows[0].a == 1 and tuple(b.R for b in rows[:h]) == high,
            "theoretical R route and first splits disagree")
    require(signature(rows[h-1]) == (4, 1, 3, 1, 1, 1), "wrong D3 entry")
    require(signature(rows[h]) == (2, 1, 1, 1, 2, 4), "wrong prelude")
    predicted = certificate(m, k, d, r)
    check_suffix(rows[h+1:], m, k, d)
    for i, b in enumerate(rows[h+1:]):
        require((predicted[i] - b.start) % (1 << (3*(m-i) + 2*k + 5)) == 0,
                "modular and actual boundary disagree")
    return rows


def main():
    print("Short example, fields (k,g,R,a,b,c), fourth-start low ten bits")
    for r in (13, 77):
        rows = trace(start(r), 4)
        print("R0 =", r, "start =", rows[0].start)
        print([signature(b) for b in rows])
        b = rows[-1]
        print("fourth:", b.start, "->", b.last, "low10 =", b.start % 1024)
    print("Full orbit checks: m, k, first R pair, target residues, next k pair")
    for m, k in ((0, 3), (1, 3)):
        pair = [direct_history(m, k, d) for d in (1, 3)]
        check_agreement(*[[b.start for b in rows[-m-1:]] for rows in pair], m, k)
        print(m, k, [rs[0].R for rs in pair],
              [rs[-1].start % (1 << (k+6)) for rs in pair],
              [kg(rs[-1].last)[0] for rs in pair])
    print("Modular certificates and independent actual suffixes: m, k, common bits")
    for m, k in ((0, 4), (2, 6), (8, 16), (64, 32), (256, 64), (1000, 128)):
        pair = [certificate(m, k, d, upstream(m, k, d)) for d in (1, 3)]
        check_agreement(*pair, m, k)
        rows = [trace(small_suffix(m, k, d), m + 1) for d in (1, 3)]
        for d, rs in zip((1, 3), rows):
            check_suffix(rs, m, k, d)
        check_agreement(*[[b.start for b in rs] for rs in rows], m, k)
        print(m, k, k+6)


if __name__ == "__main__":
    main()
