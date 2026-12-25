"""Compare TSV from the built Lean binary to the project's independent Python code."""
import argparse
from collections import Counter
from itertools import zip_longest
import os
from pathlib import Path
from random import Random
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "代码" / "校验"))
from collatz import breathe, in_A, kg, odd_step, split_bound  # noqa: E402

EXE = ROOT / ".lake" / "build" / "bin" / ("collatz.exe" if os.name == "nt" else "collatz")
HEADER = "n k g s S class a x R b c z status".split()


def expected(n):
    k, g = kg(n)
    y, s = odd_step(n)
    if n == 1:
        return (n, k, g, s, y, "1", "-", "-", "-", "-", "-", 1, "terminal")
    if in_A(n):
        r = breathe(n)
        return (n, k, g, s, y, "A", r.a, r.split, r.R, r.b, r.c, r.last, r.status.value)
    # The CLI also accepts D-starts. Here the ascent is empty.
    z, b, c = n, 0, 0
    max_steps = split_bound(n)
    while z != 1 and not in_A(z):
        if b >= max_steps:
            raise AssertionError(f"Python exceeded split_bound at D-start {n}")
        z, exp = odd_step(z)
        c += exp
        b += 1
    return (n, k, g, s, y, "D", 0, n, k, b, c, z, "hit_one" if z == 1 else "complete")


def check(numbers, lines):
    lines = iter(lines)
    if next(lines, "").strip().split("\t") != HEADER:
        raise AssertionError("unexpected header, rebuild the Lean executable")
    counts = Counter()
    for n, line in zip_longest(numbers, lines):
        if n is None or line is None:
            raise AssertionError(f"missing or extra row at {n}: {line!r}")
        fields = line.rstrip("\r\n").split("\t")
        ref = list(map(str, expected(n)))
        if fields != ref:
            raise AssertionError(f"{n}: expected {ref}, received {fields}")
        counts["rows"] += 1
        counts[fields[5]] += 1
        if fields[5] == "A":
            counts[fields[-1]] += 1
            counts["growth"] += int(int(fields[-2]) > n)
    return counts


def big_cases():
    rng = Random(20261220)
    for bits in (128, 1024):
        for _ in range(512):
            yield rng.getrandbits(bits) | 1 | (1 << (bits - 1))
    for bits in (2, 3, 4, 8, 31, 64, 127, 256, 512, 1024):
        yield (1 << bits) - 1
        yield (1 << bits) * ((1 << bits) + 1) - 1
    for m in (1, 2, 8, 100, 1000):
        yield (1 << (3 * m + 4)) - 5
    # The explicit pair in LowBits.lean.
    for m in (0, 1, 8, 16, 32, 64):
        p = 1 << (18 * m + 13)
        r = (32 * p - 1) // 27
        yield 55 * r
        yield 55 * r + 32 * p * (p - 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upto", type=int, default=10_000)
    limit = parser.parse_args().upto
    if limit < 1:
        parser.error("--upto must be positive")
    if not EXE.is_file():
        parser.error("run lake build first")
    with subprocess.Popen([EXE, "--upto", str(limit)], stdout=subprocess.PIPE,
                          text=True, encoding="ascii") as proc:
        try:
            small = check(range(1, limit + 1, 2), proc.stdout)
        except BaseException:
            proc.kill()
            raise
    if proc.returncode:
        raise SystemExit(f"Lean exited with {proc.returncode}")
    print("odd inputs through", limit, dict(small), flush=True)
    cases = list(big_cases())
    large = subprocess.run([EXE, "--stdin"], input="".join(f"{n}\n" for n in cases),
                           text=True, encoding="ascii", stdout=subprocess.PIPE, check=True)
    print("large and special inputs", dict(check(cases, large.stdout.splitlines())))
    print("All 13 fields agree.")


if __name__ == "__main__":
    main()
