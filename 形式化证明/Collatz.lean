import Collatz.LongGrowth
import Collatz.LowBits
import Collatz.ReturnThree
import Collatz.OriginalSteps

/-! 日常构建入口。大规模有限计算与 Mathlib 自检分别通过
    Collatz.Certificate、Collatz.SmokeTest 单独构建。 -/

namespace Collatz.Examples

/-- 全 1 数的 g 取 0，1 单列为终点。 -/
theorem boundary :
    g 1 = 0 ∧ ¬ A 1 ∧ ¬ D 1 ∧ A 3 ∧ g 3 = 0 ∧ B 3 = none ∧ Bhat 3 = 1 := by
  decide +kernel

theorem seven :
    a 7 = 2 ∧ splitPoint 7 = 17 ∧ b 17 = 3 ∧ c 17 = 9 ∧ B 7 = none := by
  decide +kernel

/-- 27 和 43 的初始状态与首次可拆尾长相同，整次呼吸方向相反。 -/
theorem opposite :
    k 27 = 2 ∧ g 27 = 1 ∧ R 27 = 1 ∧ B 27 = some 31 ∧
    k 43 = 2 ∧ g 43 = 1 ∧ R 43 = 1 ∧ B 43 = some 7 := by
  decide +kernel

theorem delayed :
    a 231 = 2 ∧ splitPoint 231 = 521 ∧ b 521 = 2 ∧ c 521 = 3 ∧ B 231 = some 587 := by
  decide +kernel

theorem instant : B 351 = some 791 ∧ R 351 = 4 := by decide +kernel

/-- [2] 只产生 1，[1,2] 的 2^Q 小于 3^t。 -/
theorem rejected : ¬ Candidate [2] ∧ ¬ Candidate [1,2] := by decide +kernel

end Collatz.Examples
