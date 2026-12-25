"""局部性质有限检验。任一失败均以非零状态退出。"""
from collatz import S, first_split, in_A, kg, v2


def require(ok, n, label):
    if not ok:
        raise AssertionError((n, label))


def check(upper=200000):
    starts = peaks = bound_hits = 0
    for n in range(3, upper, 2):
        k, g = kg(n)
        x = S(n)
        p, q = kg(x)
        if k >= 2:
            require(v2(3*n+1) == 1 and p == k-1, n, "ascent")
        if in_A(n):
            starts += 1
            split, a = first_split(n)
            require(1 <= a <= k-1 and not in_A(split), n, "exit")
            bound_hits += a == k-1
            delta = (p-q) - (k-g)
            if g == 1:
                require(delta == -q and q >= 2, n, "delta g=1")
            else:
                require(q == 1 and delta == g-2, n, "delta")
        else:
            low = (1 << k)-1
            overlap = (3*(n-low)) & (3*low+1)
            require(bool(overlap) == (n % 8 == 5), n, "carry")
            if k == 1:
                s = v2(3*n+1)
                require((s >= 3 if g == 1 else s == 2) and x < n, n, "k=1")
            elif k == 2:
                require((p,q) == (1,1) and S(x) < n, n, "k=2")
            else:
                require(in_A(x) and x > n, n, "k>=3")
        if n < 100000:
            cur = peak = n
            for _ in range(10000):
                cur = S(cur)
                peak = max(peak, cur)
                if cur == 1:
                    break
            else:
                raise TimeoutError(n)
            require(kg(peak)[0] == 1, n, "peak")
            peaks += 1
    print(f"3 <= n < {upper}: A={starts}, a=k-1: {bound_hits}, "
          f"peaks checked={peaks}, violations=0")


if __name__ == "__main__":
    check()
