# Collatz Research

[How to cite](ACADEMIC_INTEGRITY.md) · [Sources](references/README.md) · [Claim provenance](references/theorem-sources.md) · [AI disclosure](AI_DISCLOSURE.md)

[中文导览](README.zh-CN.md) · [Claim register](RESEARCH_STATUS.md) · [Lean project](形式化证明/README.md) · [Reproduction](#reproduce)

This repository studies the odd Collatz map $S(n)=(3n+1)/2^{v_2(3n+1)}$ through binary runs, exponent sequences and modular constraints. A separate line of work studies affine iterations that retain the largest prime factor.

**The Collatz conjecture remains open.** We distinguish general arguments, finite computations checked by the Lean kernel, and independent Python experiments. The [claim register](RESEARCH_STATUS.md) records what each result covers.

## Two starting points

- **Can one integer realize infinitely many prescribed steps?** [Compatible residues](形式化证明/Collatz/InfinitePath.lean) give a boundedness criterion. [FalsePath](形式化证明/Collatz/FalsePath.lean) constructs a non-eventually-periodic sequence with realizable finite prefixes but no common positive integer start. [OddSpacing](形式化证明/Collatz/OddSpacing.lean) studies repeated exponent blocks.
- **When do prime-factor iterations repeat?** For positive integers $K,B$ with $K$ dividing $B$, [PrimeDynamics](形式化证明/Collatz/PrimeDynamics.lean) proves eventual repetition of $N_{i+1}=K P^+(N_i)+B$ for every $N_1>1$. The example $4p+7$ lies outside that family. Its short-cycle classification uses [a Lean bound](形式化证明/Collatz/PrimeShort.lean) and [external enumeration](代码/校验/phase5.py).

## Reproduce

Run from the repository root with Python 3.12 and elan. Python tests use the standard library. Lake uses the checked-in toolchain and dependency manifest. The first build includes large certificates and may take several minutes.

```sh
python -B -m unittest discover -s 代码/校验 -p 'test_*.py'
python -B 代码/校验/phase5.py
cd 形式化证明
lake build Collatz Collatz.Residues Collatz.SmokeTest Collatz.Controls Collatz.FalsePath Collatz.SharedHistory Collatz.OddSpacing Collatz.PrimeShort collatz
lake env lean Audit.lean
python -B verify.py --upto 10000
lake env leanchecker -v Collatz
```

The audit checks dependencies against `propext`, `Classical.choice` and `Quot.sound`. The kernel replay can also be requested manually in Actions. Reports are in Chinese. Start with the [definitions and corrections](论文/研究定义与原稿勘误.md).

## Research practice

AI tools assisted mathematical exploration, drafting, programming and Lean formalization. A successful build checks the stated formal claims. Novelty and the correspondence between prose and formal statements require separate review. Please include a minimal example or a theorem reference in [feedback](CONTRIBUTING.md).
