"""等权枚举不可拆起点。仅完整呼吸参与倍率统计。"""
from collections import Counter
from dataclasses import dataclass, field
from math import exp, fsum, log
from collatz import Status, breathe, in_A, kg


@dataclass
class Stats:
    outcomes: Counter = field(default_factory=Counter)
    exits: Counter = field(default_factory=Counter)
    logs: list = field(default_factory=list)
    grew: int = 0
    steps: int = 0

    def add(self, r):
        self.outcomes[r.status] += 1
        self.exits[r.R] += 1
        if r.end is not None:
            self.logs.append(log(r.end / r.start))
            self.grew += r.end > r.start
            self.steps += r.a + r.b

    @property
    def gm(self):
        return exp(fsum(self.logs) / len(self.logs)) if self.logs else None


def sample(upper, limit=None):
    total = Stats()
    groups = {k: Stats() for k in range(2, 9)}
    for n in range(3, upper + 1, 2):
        if in_A(n):
            r = breathe(n, limit)
            groups[min(kg(n)[0], 8)].add(r)
            total.add(r)
    return total, groups


def report(upper):
    total, groups = sample(upper)
    high = sum(c for r, c in total.exits.items() if r >= 4)
    print(f"3 <= n <= {upper}, R>=4: {high}/{sum(total.exits.values())}")
    print("k starts complete hit_one limit grew GM AM mean_steps")
    for k, row in [*groups.items(), ('all', total)]:
        count = len(row.logs)
        means = (f"{row.gm:.9f} {fsum(map(exp, row.logs))/count:.6f} "
                 f"{row.steps/count:.3f}") if count else "- - -"
        print('>=8' if k == 8 else k, sum(row.outcomes.values()),
              count, row.outcomes[Status.HIT_ONE], row.outcomes[Status.LIMIT],
              row.grew, means)


if __name__ == "__main__":
    for upper in (5000, 10000, 1000000):
        report(upper)
