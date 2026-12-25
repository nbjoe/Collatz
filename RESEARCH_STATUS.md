# Claim register · 命题状态

[Theorem sources](references/theorem-sources.md) · [Priority review](references/novelty-audit.md) · [Errata](references/errata.md)

Each row records the scope of the evidence. The linked statements determine the precise hypotheses. No priority claims are made.

| ID | Claim | Evidence | Source |
|---|---|---|---|
| BB-01 | Arbitrarily long increases of complete breathing cycles | Lean proof | [arbitrarily_long](形式化证明/Collatz/LongGrowth.lean) |
| BB-02 | Fixed histories of the selected observations can precede opposite directions | Lean proof | [shared_history](形式化证明/Collatz/SharedHistory.lean) |
| IP-01 | One start realizes all levels iff the least representatives stay bounded | Lean proof | [bounded_iff](形式化证明/Collatz/InfinitePath.lean) |
| IP-02 | Realizable growing prefixes need not have a common start | Lean proof | [no_single_start](形式化证明/Collatz/FalsePath.lean) |
| MC-01 | Modular return criterion and spacing for distinct states | Lean proof | [return_iff and separated](形式化证明/Collatz/OddSpacing.lean) |
| MC-02 | Specific coverage windows for 5, 7 and 11 | Lean proof with finite kernel checks | [coverage_iff and sharp_windows](形式化证明/Collatz/OddMod.lean) |
| PF-01 | Eventual repetition when K divides B | Lean proof | [original_cycle](形式化证明/Collatz/PrimeDynamics.lean) |
| PF-02 | Cycle length independent of start for fixed parameters | Refuted by explicit cycles | [cycles47](形式化证明/Collatz/PrimeDynamics.lean) |
| PF-03 | Exactly three cycles of least period at most 9 for 4p+7 | Computer-assisted, partially formalized | [Lean cutoff](形式化证明/Collatz/PrimeShort.lean) and [Python enumeration](代码/校验/phase5.py) |
| PF-04 | Eventual repetition for all positive K and B | Open here | [Report](报告/第五阶段_最大质因数迭代.md) |
| CC-01 | All starts from 1 to one million reach 1 | Lean finite certificate | [hits_million](形式化证明/Collatz/Million.lean) |
| CC-02 | Convergence for every positive integer | Open | [Equivalent formulations](形式化证明/Collatz/Reduction.lean) |

## Review priorities

1. Check which assumptions force early repeated exponent blocks on a hypothetical escaping orbit.
2. Distinguish verified finite-history statements from [probabilistic arguments under review](报告/第四阶段_呼吸历史传递.md).
3. Replace the external short-cycle enumeration with a kernel-checked certificate.
