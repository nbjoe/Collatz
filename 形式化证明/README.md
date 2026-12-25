# 角谷猜想的二进制拆分法 · Lean 4

[第五阶段 A · 奇模约束与重复间距](../报告/第五阶段_奇模约束与重复间距.md) · [第五阶段 B · 最大质因数迭代](../报告/第五阶段_最大质因数迭代.md)

[第四阶段审计与无限路径](../报告/第四阶段_研究审计与无限路径.md) · [研究记录与证明路线](形式化研究记录.md) · [原项目统一定义](../论文/研究定义与原稿勘误.md) · [Python 实现](../代码/校验/collatz.py)

**目前可以复核的结论**包括一次呼吸的有限性和增长判据、连续增长的构造、有限低位预测的局限、部分第二次呼吸的方向、周期的整数判据，以及以下带明确范围的结论。

* `OddMod.W_minimum` 与 `OddMod.W_precise` 给出 $n\ge2$ 时实现 $W_{n+1}$ 的起点下界。`OddMod.separated` 适用于两处状态不同且指数词相同的轨道片段。
* `PrimeDynamics.original_cycle` 证明最大质因数迭代在 $K\mid B$ 时最终入环。`PrimeDynamics.cycles47` 独立核实 $4p+7$ 的三个周期。`PrimeDynamics.short47` 证明周期至多为 9 的环必有一项小于 600000，有限范围的枚举由 Python 完成。
* `hits_million` 证明每个 $1\le n\le 10^6$ 的正整数在原始映射 $T$ 下最终到达 1。中间值可以超过 $10^6$。
* `nontrivial_S_period` 与 `nontrivial_T_period` 证明任意非平凡周期至少包含 2,966 次奇数迭代和 4,701 次除二，共至少 7,667 个原始步。
* `short_window_iff` 证明，对大于 100 万的奇数，前 2,965 个奇数步内曾经降到起点以下，当且仅当至少一个前缀满足 $2^{Q_j}>3^j$。这里 $Q_j$ 为前 $j$ 步累计除二次数。

**全体正整数的收敛仍是开放问题。** 当前证明没有排除更长的周期或逃逸轨道。研究报告中的密度、概率极限和文献新颖性均未在这里验证。

## 在本机复核

在 PowerShell 中切换至含 `lean-toolchain` 的目录。以下环境设置只作用于当前进程。使用仓库中的 `lean-toolchain` 和 `lake-manifest.json` 固定依赖。

```powershell
Set-Location -LiteralPath '形式化证明'
$env:LEAN_NUM_THREADS = '3'
elan show
lake build
.\.lake\build\bin\collatz.exe 3 7 27 43 231 351
```

日常入口 [Collatz.lean](Collatz.lean) 导入通用证明和小样例。计算量最大的 [Million.lean](Collatz/Million.lean) 单独构建。完整复核按顺序执行以下命令，每条均应成功退出。

```powershell
lake build Collatz Collatz.Residues Collatz.SmokeTest Collatz.Controls Collatz.FalsePath Collatz.SharedHistory Collatz.OddSpacing Collatz.PrimeShort collatz
lake env lean Audit.lean
lake env leanchecker -v Collatz
```

* 第一条构建全部证明、可执行程序和 Mathlib 自检。首轮百万证书的编译在本机耗时约 198 秒，缓存可复用。第五阶段还会构建本地 Mathlib 的 Nat.Prime 依赖。
* [Audit.lean](Audit.lean) 检查各导入模块的声明，遇到允许列表之外的公理会报错。此次覆盖 37 个模块、1,360 个声明，包括定义、证明、私有引理和自动生成的声明。全部依赖的并集为 `propext`、`Classical.choice`、`Quot.sound`。这三个名字分别表示命题外延性、选择公理和商类型的等价规则。
* `leanchecker` 调用 Lean 自带内核重放已编译声明。重放会再次计算有限证书，可能需要数分钟。命令行验证与编辑器的 Infoview 无关。
* 有限证书使用 `decide +kernel`。项目没有引入自定义公理，也没有以未经核验的占位证明、编译器求值结果或 Python 输出充当数学证明。

## 对照已有代码

```powershell
$py = 'python'
& $py -B verify.py --upto 1000000
& $py -B -m unittest discover -s ..\代码\校验 -p 'test_*.py' -v
& $py -B survivors.py --exact
& $py -B ..\代码\校验\phase5.py
```

[verify.py](verify.py) 按行检查 Lean 可执行文件与原项目 Python 代码的 13 个字段。上限为 100 万时，全部 500,000 个正奇数匹配，另有 1,061 个大数与特殊样例匹配。第五阶段新增 13 项，Python 测试共 50 项通过。

[survivors.py](survivors.py) 用两种整数递推核对通过短前缀筛选的奇剩余类比例，并在前 11 步内使用完整周期的直接枚举核对。$L=2965$ 时结果约为 $1.04488744\times10^{-75}$。分母为模 $2^{4700}$ 的全部奇类数。具体数值由 Python 计算，含义与限制见[研究记录第 6 节](形式化研究记录.md)。

| 起点范围 | 不可拆起点 | 完整呼吸 | 先到 1 | 整次增长 |
|---|---:|---:|---:|---:|
| $3\le n\le10^6$，只统计 $n\in A$ | 166,672 | 165,648 | 1,024 | 76,739 |

[Main.lean](Main.lean) 接受正奇数列表、`--upto N` 或 `--stdin`。无参数时输出内置样例。字段依次为 `n k g s S class a x R b c z status`，用制表符分隔。`s` 和 `S` 是从起点出发的首步指数与下一奇数。`a` 从原起点数到首次可拆点 `x`，`R=k(x)`，`b,c` 从 `x` 起算。`z` 是可拆段终点。输入已在 $D$ 时 `a=0`，只观察可拆段。输入 1 单列为终点，不适用的字段显示 `-`。

| n | x | a | R | b | c | z | 释义 |
|---:|---:|---:|---:|---:|---:|---:|---|
| 7 | 17 | 2 | 1 | 3 | 9 | 1 | 先到 1，部分映射 $B$ 无值 |
| 27 | 41 | 1 | 1 | 1 | 2 | 31 | 可拆段下降，整次增长 |
| 43 | 65 | 1 | 1 | 3 | 8 | 7 | 两段合计下降 |
| 231 | 521 | 2 | 1 | 2 | 3 | 587 | 可拆段两步后增长 |
| 351 | 527 | 1 | 4 | 1 | 1 | 791 | 可拆段一步后增长 |

## 源码入口

| 研究问题 | 文件与定理 |
|---|---|
| 奇数映射与原始步数 | [Basic](Collatz/Basic.lean) 的 `S_via_T`、[OriginalSteps](Collatz/OriginalSteps.lean) 的 `T_to_odd_steps` |
| 尾长、全 1 数、首次可拆点 | [Ascent](Collatz/Ascent.lean) 的 `k_step`、`g_step`、`ascent_closed` 和 [FirstExit](Collatz/FirstExit.lean) 的 `first_A` |
| 可拆段三类、上界、增长 | [Blocks](Collatz/Blocks.lean) 的 `path_exists`、[Bound](Collatz/Bound.lean) 的 `first_D`、[Growth](Collatz/Growth.lean) 的 `split_growth_iff` |
| 呼吸与全局猜想 | [Breath](Collatz/Breath.lean) 的 `as_T`、[Reduction](Collatz/Reduction.lean) 的 `conjecture_iff_descent` |
| 同一路径的增长次数与位数限制 | [Signature](Collatz/Signature.lean) 的 `streak_max`、[LongGrowth](Collatz/LongGrowth.lean) 的 `no_uniform_descent`、[LowBits](Collatz/LowBits.lean) 的 `no_fixed_bits_rule` |
| 第二次呼吸方向 | [History](Collatz/History.lean) 的 `second_rise`、`second_drop` 和 [ReturnThree](Collatz/ReturnThree.lean) 的 `second_three_history` |
| 指数序列、剩余类、周期 | [Congruence](Collatz/Congruence.lean)、[Words](Collatz/Words.lean)、[Affine](Collatz/Affine.lean)、[Cycles](Collatz/Cycles.lean)、[Alternatives](Collatz/Alternatives.lean) |
| 百万证书和周期下界 | [Finite](Collatz/Finite.lean)、[Million](Collatz/Million.lean)、[CycleBound](Collatz/CycleBound.lean)、[Certificate](Collatz/Certificate.lean) |
| 首次下降与筛选 | [Prefix](Collatz/Prefix.lean) 的 `short_window_iff`、`conjecture_iff_survivors` 和 [Residues](Collatz/Residues.lean) 的 `residue_lifts`、`survives_example` |


Lean 4.37.1 · Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。全新环境需要先获取依赖。
