import Collatz.CycleBound

/-! 奇数回归与原始 T 回归的精确换算。 -/
namespace Collatz

/-- 两个相邻奇数之间没有遗漏的奇数点。 -/
theorem even_before_S {n j : Nat} (ho : n%2 = 1) (hj : j < s n) :
    run T (j+1) n % 2 = 0 := by
  have hp : 2 ∣ 2^(s n-j) := Nat.pow_dvd_pow 2 (show 1 ≤ s n-j by omega)
  have he : 3*n+1 = 2^j * (2^(s n-j) * S n) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, show j+(s n-j) = s n by omega]
    exact S_eq n
  rw [run_succ,show T n = 3*n+1 by simp [T,ho],he,T_halves]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hp _)

/-- 从奇数到奇数的任意 T 轨道都精确划分成若干个完整 S 步。 -/
theorem T_to_odd_steps {n p : Nat} (ho : n%2 = 1) (he : run T p n%2 = 1) :
    ∃ t, p = t + cost t n ∧ run T p n = run S t n := by
  induction p using Nat.strongRecOn generalizing n with
  | ind p ih =>
    by_cases h0 : p = 0
    · exact ⟨0,by rw [h0]; rfl,by rw [h0]; rfl⟩
    have hp : s n+1 ≤ p := by
      apply Nat.le_of_not_lt
      intro hl
      have hh := even_before_S (j := p-1) ho (by omega)
      rw [show p-1+1=p by omega] at hh
      omega
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hp
    have hh : run T p n = run T q (S n) := by rw [hq,run_add,S_via_T ho]
    rw [hh] at he
    obtain ⟨t,ht,hx⟩ := ih q (by omega) (S_odd n) he
    exact ⟨t+1,by rw [cost]; omega,hh.trans hx⟩

def Trivial (n : Nat) : Prop := n = 1 ∨ n = 4 ∨ n = 2

theorem one_orbit (j : Nat) : Trivial (run T j 1) := by
  induction j with
  | zero => exact .inl rfl
  | succ j ih =>
    rw [run_last]
    rcases ih with h | h | h <;> rw [h] <;> unfold Trivial T <;> decide

theorem odd_point_of_cycle {n p : Nat} (hn : 0 < n) (h : ¬ Trivial n)
    (hp : 0 < p) (he : run T p n = n) :
    1 < part n ∧ part n%2 = 1 ∧ run T p (part n) = part n := by
  have ⟨ho,hd⟩ := factor hn
  have hy : run T (v2 n) n = part n :=
    (congrArg (run T (v2 n)) hd).trans (T_halves _ _)
  have hc : run T p (part n) = part n := by
    rw [← hy, ← run_add, Nat.add_comm, run_add, he]
  have hh : part n ≠ 1 := by
    intro he'
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left (v2 n) hp)
    have hm := periodic_multiples he (v2 n)
    rw [hr,run_add,hy,he'] at hm
    exact h (hm ▸ one_orbit r)
  exact ⟨by omega,ho,hc⟩

set_option exponentiation.threshold 5000 in
theorem large_cycle_steps {x t : Nat} (hx : 1 < x) (ho : x%2 = 1)
    (ht : 0 < t) (he : run S t x = x) (hm : ∀ i, i < t → 1000001 ≤ run S i x) :
    2966 ≤ t ∧ 4701 ≤ cost t x := by
  have h1 := period_of_large_cycle hx ho ht he hm
  have h2 := (cycle_power_bounds hx ho ht he hm).1
  have h3 : 2^4700 < 3^2966 := by decide +kernel
  have h4 : 3^2966 ≤ 3^t := Nat.pow_le_pow_right (n := 3) (by decide) h1
  have hh := Nat.lt_trans (Nat.lt_of_lt_of_le h3 h4) h2
  exact ⟨h1,(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh⟩

end Collatz
