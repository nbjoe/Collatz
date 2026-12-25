"""第四阶段反向检验。仅对单次呼吸或从 D 开始的后半段计数。

原轨道仍由 collatz.py 定义。本文件保留原 k、g、A、D 和命中 1 时停止
的口径。进入重复的 D 点与到达计算上限分开报告。
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from typing import Callable

from collatz import in_A, kg, odd, odd_step, positive, split_bound, v2

Step = Callable[[int], tuple[int, int]]


@dataclass(frozen=True)
class Affine:
    q: int
    r: int = 1

    def __post_init__(self):
        odd(self.q)
        odd(self.r)
        if self.q < 3:
            raise ValueError("q 必须是至少为 3 的奇数")

    def __call__(self, n):
        """原始奇支，允许从 1 再走一步。"""
        odd(n)
        value = self.q * n + self.r
        s = v2(value)
        return value >> s, s

    def rank(self, n):
        """q+r 为 4 的倍数时，适用于 A 段的替代尾长。"""
        odd(n)
        if (self.q + self.r) % 4:
            raise ValueError("要求 q+r 是 4 的倍数")
        return v2((self.q - 2) * n + self.r)


@dataclass(frozen=True)
class SingleChange:
    """只改一个 D₁ 点的奇支分子，不动偶支。"""
    j: int

    def __post_init__(self):
        if type(self.j) is not int or self.j < 3:
            raise ValueError("要求整数 j≥3")

    @property
    def seed(self):
        return (16 << self.j) - 5

    @property
    def site(self):
        return (24 << self.j) - 7

    def __call__(self, n):
        odd(n)
        if n != self.site:
            return odd_step(n)
        value = 3 * n + 1 - (1 << (self.j + 3))
        s = v2(value)
        return value >> s, s


MODELS = (Affine(3), Affine(5), Affine(7), Affine(11),
          Affine(5, 3), Affine(7, 5), Affine(3, 5))


@dataclass(frozen=True)
class Trace:
    points: tuple[int, ...]
    exponents: tuple[int, ...]
    a: int | None
    status: str

    @property
    def b(self):
        return None if self.a is None else len(self.exponents) - self.a

    @property
    def c(self):
        return None if self.a is None else sum(self.exponents[self.a:])

    @property
    def split(self):
        return None if self.a is None else self.points[self.a]

    @property
    def complete_D(self):
        return self.a is not None and self.status in ("complete", "hit_one")


def observe(step: Step, n: int, limit: int = 96) -> Trace:
    """总预算为 limit 个 S 步。到达 D 后首次回 A 即完成，包括回到起点。

    a=None 表示尚未见到 D。limit_* 只记录观测前缀。
    """
    odd(n)
    if type(limit) is not int or limit < 0:
        raise ValueError("limit 必须是非负整数")
    points, exponents, seen = [n], [], set()
    a = None
    while True:
        x = points[-1]
        if x == 1:
            status = "hit_one"
            break
        if in_A(x):
            if a is not None:
                status = "complete"
                break
        elif a is None:
            a = len(exponents)
        if x in seen:
            status = "cycle_A" if a is None else "cycle_D"
            break
        if len(exponents) == limit:
            status = "limit_A" if a is None else "limit_D"
            break
        seen.add(x)
        y, s = step(x)
        points.append(y)
        exponents.append(s)
    return Trace(tuple(points), tuple(exponents), a, status)


def scan(model: Affine, maximum=10_000, limit=96):
    """以大于 1 的奇数为起点，逐条检验原模型的候选迁移律。"""
    positive(maximum)
    count = Counter()
    for n in range(3, maximum + 1, 2):
        t = observe(model, n, limit)
        count[t.status] += 1
        if t.a is not None and t.a > kg(n)[0] - 1:
            count["a_long"] += 1
        if not t.complete_D:
            continue
        count["finished_D"] += 1
        if t.b > split_bound(t.split):
            count["b_long"] += 1
        if t.c < 2*t.b - 1:
            count["c_short"] += 1
        growth = t.points[-1] > t.split
        if growth != ((t.b, t.c) in ((1, 1), (2, 3))):
            count["growth_mismatch"] += 1
    return count


def peak_certificate(maximum=1_000_000, limit=300):
    """强归纳证书的独立 Python 计算。原奇数轨道降到更小正奇数即交接。

    返回实际见过的最大奇数、触达它的起点、最长首次下降时间。
    未能认证时明确失败，不能从超时推断发散。
    """
    positive(maximum)
    positive(limit)
    maximum_odd = (maximum - 1) | 1
    peak, seed, longest = maximum_odd, maximum_odd, 0
    for n in range(3, maximum + 1, 2):
        x = n
        for j in range(1, limit + 1):
            x, _ = odd_step(x)
            if x > peak:
                peak, seed = x, n
            if x < n:
                longest = max(longest, j)
                break
        else:
            raise TimeoutError(f"未完成下降证书 n={n}, limit={limit}")
    return peak, seed, longest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maximum", type=int, default=10_000)
    parser.add_argument("--limit", type=int, default=96)
    parser.add_argument("--peak-maximum", type=int, default=1_000_000)
    parser.add_argument("--j", type=int, default=30)
    args = parser.parse_args()
    if args.maximum < 3 or args.limit < 0 or args.peak_maximum < 1 or args.j < 3:
        parser.error("maximum≥3, limit≥0, peak-maximum≥1, j≥3")

    columns = ("complete", "hit_one", "cycle_A", "cycle_D", "limit_A", "limit_D",
               "a_long", "finished_D", "b_long", "c_short", "growth_mismatch")
    print("maximum", args.maximum, "limit", args.limit)
    print("model", *columns)
    for model in MODELS:
        c = scan(model, args.maximum, args.limit)
        print(f"{model.q}n+{model.r}", *(c[k] for k in columns))

    # 单独用固定预算复核反例。与上表可调的 limit 相互独立。
    print("witnesses (limit 96)")
    for model, starts in ((Affine(5), (3, 11, 21, 43, 1087)),
                          (Affine(7), (3, 13, 19)), (Affine(11), (7, 71)),
                          (Affine(5, 3), (3, 51)), (Affine(7, 5), (3, 5, 9)),
                          (Affine(3, 5), (5, 31))):
        for n in starts:
            t = observe(model, n)
            print(f"{model.q}n+{model.r}", t.status, *t.points,
                  "s", t.exponents, "a,b,c", (t.a, t.b, t.c))
    changed = SingleChange(args.j)
    peak, seed, longest = peak_certificate(args.peak_maximum)
    print("peak_maximum", args.peak_maximum, "peak", peak,
          "seed", seed, "longest_first_drop", longest)
    print("site_above_peak", changed.site > peak)
    print("original", observe(odd_step, changed.seed))
    print("changed", observe(changed, changed.seed))


if __name__ == "__main__":
    main()
