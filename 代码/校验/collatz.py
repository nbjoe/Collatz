"""角谷研究统一定义。步数默认以奇数映射 S 为单位。"""
from dataclasses import dataclass
from enum import Enum


def positive(n):
    if type(n) is not int or n <= 0:
        raise ValueError("需要正整数")


def odd(n):
    positive(n)
    if not n & 1:
        raise ValueError("需要正奇数")


def v2(n):
    positive(n)
    return (n & -n).bit_length() - 1


def T(n):
    """原始单步。"""
    positive(n)
    return 3*n + 1 if n & 1 else n // 2


def S(n):
    """奇数到奇数。S(1)=1，轨道统计在首次到达 1 时停止。"""
    return odd_step(n)[0]


def odd_step(n):
    """返回 (S(n), s(n))。"""
    odd(n)
    t = 3*n + 1
    s = v2(t)
    return t >> s, s


def kg(n):
    odd(n)
    k = v2(n + 1)
    high = n >> k
    return k, v2(high) if high else 0


def in_A(n):
    k, g = kg(n)
    return n > 1 and k > g


def first_split(n):
    """返回 (首次可拆点, 不可拆段步数)，可拆起点允许零步。"""
    odd(n)
    if n == 1:
        raise ValueError("1 是终点")
    x = n
    for a in range(kg(n)[0]):
        if not in_A(x):
            return x, a
        x = S(x)
    raise ArithmeticError("违反不可拆阶段步数上界")


class Status(Enum):
    COMPLETE = "complete"
    HIT_ONE = "hit_one"
    LIMIT = "limit"


@dataclass(frozen=True)
class Breath:
    start: int
    split: int
    last: int
    a: int
    b: int
    status: Status
    c: int  # 可拆段累计除 2 次数，截断时只记观测前缀

    @property
    def R(self):
        return kg(self.split)[0]

    @property
    def end(self):
        """B(n) 仅在完整呼吸上有值。"""
        return self.last if self.status is Status.COMPLETE else None


def split_bound(x):
    """由 (3/4)^3 < 1/2 得到保守整数上界。"""
    if in_A(x) or x == 1:
        raise ValueError("需要可拆奇数")
    return 3 * (x - 1).bit_length() + 1


def breathe(n, limit=None):
    """默认使用理论上界。显式 limit 仅限制可拆段 S 步数。"""
    if not in_A(n):
        raise ValueError("呼吸必须从大于 1 的不可拆奇数出发")
    if limit is not None and (type(limit) is not int or limit < 0):
        raise ValueError("limit 应为非负整数")
    split, a = first_split(n)
    x = split
    c = 0
    bound = split_bound(split)
    budget = bound if limit is None else min(bound, limit)
    for b in range(1, budget + 1):
        x, s = odd_step(x)
        c += s
        if x == 1:
            return Breath(n, split, x, a, b, Status.HIT_ONE, c)
        if in_A(x):
            return Breath(n, split, x, a, b, Status.COMPLETE, c)
    if limit is None or limit >= bound:
        raise ArithmeticError("违反可拆段理论上界")
    return Breath(n, split, x, a, limit, Status.LIMIT, c)


def B(n, limit=None):
    """返回完整呼吸的终点。先到 1 返回 None，截断抛出异常。"""
    result = breathe(n, limit)
    if result.status is Status.LIMIT:
        raise TimeoutError("可拆阶段达到步数上限")
    return result.end
