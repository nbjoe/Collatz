# 定理与来源对照 · Claim provenance

[证据状态](../RESEARCH_STATUS.md)给出完成程度。这里区分数学先例、背景比较和项目实际证明。编号对应仓库命题，原文定位按所引版本。

| 编号 | 可复核入口 | 来源与边界 |
|---|---|---|
| 基础 | [`ascent_closed`](../形式化证明/Collatz/Ascent.lean) | [Simons 2007, p. 11](references.md#simons2007) 的连续上升运算是先例。须区分奇步只除一次 2 与直接取奇部的停止位置。 |
| 基础 | [`affine_iff`](../形式化证明/Collatz/Affine.lean) | [Tao 预印本](references.md#tao2019) 式 (1.7) 给仿射表示，引理 2.1 也已给出以奇终点识别指数词的唯一性。项目用整数等式和同余类证明相应表述。见[期刊版](references.md#tao2022)。 |
| BB-01 | [`arbitrarily_long`](../形式化证明/Collatz/LongGrowth.lean) | [Fu 与 Wang](references.md#fu2026) 提供方向相位背景。这里按项目定义的完整呼吸构造连续增长，长度改变时起点可以改变。 |
| BB-02 | [`shared_history`](../形式化证明/Collatz/SharedHistory.lean) | 项目成对构造，限定观测变量和低位。不能凭此推出任何概率模型的非马尔可夫性。 |
| IP-01 | [`bounded_iff`](../形式化证明/Collatz/InfinitePath.lean) | [Bernstein 与 Lagarias](references.md#bernstein1996)、[Rozier](references.md#rozier2018) 是二进编码背景。项目以最小正代表有界刻画正整数实现，属于兼容剩余类的基本推论。 |
| IP-02 | [`no_single_start`](../形式化证明/Collatz/FalsePath.lean) | 项目递归词构造。只排除该词的共同起点。 |
| MC-01 | [`return_iff`](../形式化证明/Collatz/OddSpacing.lean)、[`separated`](../形式化证明/Collatz/OddSpacing.lean) | 以仿射恒等式及互素整除为基础，间距结论要求两状态不同。未证明所有异常轨道都违反此界。 |
| MC-02 | [`coverage_iff`](../形式化证明/Collatz/OddMod.lean) | 先证明剩余类覆盖等价，再核验 5、7、11 的特定窗口。逐类首次下标见 Python。 |
| PF-01 | [`original_cycle`](../形式化证明/Collatz/PrimeDynamics.lean) | [Palcoux 2017](references.md#palcoux2017) 是相关问题，讨论常数项 1。这里的势函数针对正整数 $K$ 整除 $B$，不覆盖 $K>1,B=1$。 |
| PF-02 | [`cycles47`](../形式化证明/Collatz/PrimeDynamics.lean) | 项目核验 $4p+7$ 的三组闭环。Palcoux 问题已有其他参数多环的计算例，不能声称首次发现多环现象。 |
| PF-03 | [`short47`](../形式化证明/Collatz/PrimeShort.lean) | Lean 证明周期至多 9 则有一项小于 600000。[剩余穷举](../代码/校验/phase5.py)和[独立核对](../报告/第五阶段_最大质因数迭代.md)均在 Lean 外。 |
| PF-04 | [双参数猜想](../报告/第五阶段_最大质因数迭代.md) | 项目未解决。原问题由维护者提出，相关先例见 PF-01，未认定优先权。 |
| CC-01 | [`hits_million`](../形式化证明/Collatz/Million.lean) | 本地有限证书。与 [Barina 2025](references.md#barina2025) 比较验证范围，未使用其数据作为证明前提。 |
| CC-02 | [`conjecture_iff_descent`](../形式化证明/Collatz/Reduction.lean) | 等价归约。经典停时背景见 [Terras](references.md#terras1976) 和 [Everett](references.md#everett1977)。全称收敛保持开放。 |
| 周期界 | [`nontrivial_S_period`](../形式化证明/Collatz/Certificate.lean) | 以奇数步计数。[Simons 与 de Weger](references.md#simons2005)、[Hercher](references.md#hercher2023) 与[更正](references.md#hercher2026)涉及的局部极小值个数另计。 |
