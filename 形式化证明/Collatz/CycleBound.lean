import Collatz.Finite

-- References [simons2005 hercher2023 hercher2026] in references/references.bib
-- Compare cycle counting conventions. Consult the correction to Theorem 21.

/-! 下界 M 把每步的 3x+1 放大率限制在 3+1/M。
    全程使用自然数，避免对临界对数比作浮点舍入。 -/
namespace Collatz

theorem product_bound {M t x : Nat} (h : ∀ i, i < t → M ≤ run S i x) :
    (M^t * 2^cost t x) * run S t x ≤ (3*M+1)^t * x := by
  induction t generalizing x with
  | zero => simp [cost]
  | succ t ih =>
    have hm : M ≤ x := h 0 (by omega)
    have hh := ih (x := S x) (fun i hi => h (i+1) (by omega))
    have hstep : M*(2^s x*S x) ≤ (3*M+1)*x := by
      rw [← S_eq, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      rw [show M*(3*x) = 3*M*x by ac_rfl]
      omega
    rw [cost,Nat.pow_add 2,run_succ,Nat.pow_succ M,Nat.pow_succ (3*M+1)]
    calc
      _ = (M*2^s x) * (M^t * 2^cost t (S x) * run S t (S x)) := by ac_rfl
      _ ≤ (M*2^s x) * ((3*M+1)^t * S x) := Nat.mul_le_mul_left _ hh
      _ = (3*M+1)^t * (M*(2^s x*S x)) := by ac_rfl
      _ ≤ (3*M+1)^t * ((3*M+1)*x) := Nat.mul_le_mul_left _ hstep
      _ = _ := by rw [Nat.mul_assoc]

def impossiblePeriod (M t : Nat) : Bool :=
  decide ((3*M+1)^t < 2^((3^t : Nat).log2+1) * M^t)

theorem cycle_power_bounds {M x t : Nat} (hx : 1 < x) (ho : x%2 = 1)
    (ht : 0 < t) (he : run S t x = x) (hm : ∀ i, i < t → M ≤ run S i x) :
    3^t < 2^cost t x ∧ 2^cost t x * M^t ≤ (3*M+1)^t := by
  have hne : word t x ≠ [] := List.ne_nil_of_length_pos (by simpa using ht)
  have hh := offset_odd hne (word_pos ho t)
  have h1 := actual_affine ho t
  have h2 := product_bound hm
  rw [he] at h1 h2
  rw [Nat.mul_comm (M^t)] at h2
  exact ⟨Nat.lt_of_mul_lt_mul_right (by rw [h1]; omega),
         Nat.le_of_mul_le_mul_right h2 (by omega)⟩

theorem period_lower {M x t L : Nat} (hx : 1 < x) (ho : x%2 = 1)
    (ht : 0 < t) (he : run S t x = x) (hm : ∀ i, i < t → M ≤ run S i x)
    (hc : allFirst (impossiblePeriod M) L = true) : L < t := by
  apply Nat.lt_of_not_ge
  intro hl
  have hh := allFirst_sound hc t ht hl
  unfold impossiblePeriod at hh
  have hlt := of_decide_eq_true hh
  obtain ⟨h1,h2⟩ := cycle_power_bounds hx ho ht he hm
  have hp : (3^t : Nat).log2+1 ≤ cost t x :=
    (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3)))).mpr h1
  have hle := Nat.mul_le_mul_right (M^t) (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  exact Nat.not_lt_of_le (Nat.le_trans hle h2) hlt

/-- 用严格的整数幂比较，为 Q/t 取得左侧有理界。 -/
theorem ratio_lower {a b t q : Nat} (ht : 0 < t) (hs : 3^t < 2^q)
    (hl : 2^a < 3^b) : a*t < b*q := by
  have h1 := Nat.pow_lt_pow_left hl (Nat.ne_of_gt ht)
  have h2 := Nat.pow_le_pow_left (Nat.le_of_lt hs) b
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h1 h2
  rw [Nat.mul_comm t b, Nat.mul_comm q b] at h2
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_lt_of_le h1 h2)

/-- 同样得到右侧有理界。 -/
theorem ratio_upper {M a b t q : Nat} (ht : 0 < t) (hs : 2^q * M^t ≤ (3*M+1)^t)
    (hu : (3*M+1)^b < 2^a * M^b) : b*q < a*t := by
  have h1 := Nat.pow_le_pow_left hs b
  have h2 := Nat.pow_lt_pow_left hu (Nat.ne_of_gt ht)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h1 h2
  rw [Nat.mul_comm t b, Nat.mul_comm q b] at h1
  have hh := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h1 h2)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh

/-- 665·3647 − 1054·2301 = 1。开区间内任意 Q/t 的分母至少为 2966。 -/
theorem fraction_bound {q t : Nat} (hl : 1054*t < 665*q) (hu : 2301*q < 3647*t) :
    2966 ≤ t := by
  have h1 := Nat.mul_le_mul_left 2301 (show 1 ≤ 665*q-1054*t by omega)
  have h2 := Nat.mul_le_mul_left 665 (show 1 ≤ 3647*t-2301*q by omega)
  omega

theorem lower_power : 2^1054 < 3^665 := by decide +kernel

theorem upper_power : (3*1000001+1)^2301 < 2^3647 * (1000001:Nat)^2301 := by
  decide +kernel

theorem period_of_large_cycle {x t : Nat} (hx : 1 < x) (ho : x%2 = 1)
    (ht : 0 < t) (he : run S t x = x) (hm : ∀ i, i < t → 1000001 ≤ run S i x) :
    2966 ≤ t := by
  obtain ⟨h1,h2⟩ := cycle_power_bounds hx ho ht he hm
  exact fraction_bound (ratio_lower ht h1 lower_power) (ratio_upper ht h2 upper_power)

end Collatz
