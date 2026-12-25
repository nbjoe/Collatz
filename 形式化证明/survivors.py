"""Count odd residues passing the Lean Prefix.lean filter. No floating-point tests."""
import argparse
from decimal import Decimal, localcontext
from itertools import accumulate
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "代码" / "校验"))
from collatz import odd_step  # noqa: E402


def thresholds(length):
    power = 1
    h = [0]
    for _ in range(length):
        power *= 3
        h.append(power.bit_length() - 1)
    return h


def by_exponents(h):
    """Number of words ending with total exponent q, then weight by 2^(H-q)."""
    counts = [1]
    for bound in h[1:]:
        # A new positive exponent changes the old total r to any q > r.
        counts = [0] + list(accumulate(counts + [0] * (bound - len(counts))))
    total = 0
    for count in counts:
        total = 2 * total + count
    return total


def by_bitstrings(h):
    """Backward counting of binary strings with at least j ones by position h[j]."""
    length = len(h) - 1
    ways = [int(k >= length) for k in range(h[-1] + 1)]
    for j in range(length - 1, -1, -1):
        # k is the number of ones already seen. Add the next one or two bits.
        width = h[j + 1] - h[j]
        if width == 1:
            ways = [0] * j + [ways[k] + ways[k + 1] for k in range(j, h[j] + 1)]
        elif width == 2:
            ways = [0] * j + [ways[k] + 2 * ways[k + 1] + ways[k + 2]
                               for k in range(j, h[j] + 1)]
        else:
            raise ArithmeticError("unexpected threshold increment")
    return ways[0]


def brute(h):
    """One full period of odd starts above one million, directly checking S."""
    modulus = 1 << (h[-1] + 1)
    base = (1_000_000 // modulus + 1) * modulus
    total = 0
    for r in range(1, modulus, 2):
        n = x = base + r
        q = 0
        for bound in h[1:]:
            x, s = odd_step(x)
            q += s
            if (q > bound) != (x < n):
                raise AssertionError((n, x, q, bound))
            if x < n:
                break
        else:
            total += 1
    return total


def check(length):
    h = thresholds(length)
    total = by_exponents(h)
    other = by_bitstrings(h)
    if total != other:
        raise AssertionError((length, total, other))
    if length <= 11 and total != brute(h):
        raise AssertionError(f"direct trajectory mismatch at length {length}")
    return total, h[-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--length", type=int, default=2965, choices=range(2966), metavar="0..2965")
    parser.add_argument("--exact", action="store_true", help="print the full integer numerator")
    args = parser.parse_args()
    for length in range(12):
        check(length)
    print("Both counts and direct enumeration agree for lengths 0..11.")
    print("L   H   numerator_bits   fraction_among_odd_residues")
    marks = {1, 2, 3, 5, 10, 20, 50, 100, 200, 500, 1000, 2000, args.length}
    for length in sorted(k for k in marks if k <= args.length):
        total, bound = check(length)
        with localcontext() as ctx:
            ctx.prec = 24
            ratio = Decimal(total) / Decimal(1 << bound)
            print(length, bound, total.bit_length(), ratio)
    if args.exact:
        print(f"{total} / 2^{bound}")


if __name__ == "__main__":
    main()
