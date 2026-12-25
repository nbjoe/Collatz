import Collatz.Basic

-- References [simons2007] in references/references.bib
-- Continuous ascent under the shortcut map. Compare the stopping convention before identifying a block.

/-! 从模 4 判据到连续上升段。所有下标都是 S 步数。 -/
namespace Collatz

theorem v2_one_iff (n : Nat) : v2 n = 1 ↔ n % 4 = 2 := by
  by_cases hn : n = 0
  · simp [hn]
  have h1 := pow_dvd_iff (n := n) (a := 1) (by omega)
  have h2 := pow_dvd_iff (n := n) (a := 2) (by omega)
  change 2 ∣ n ↔ _ at h1
  change 4 ∣ n ↔ _ at h2
  omega

theorem two_le_k {n : Nat} : 2 ≤ k n ↔ n % 4 = 3 := by
  unfold k
  rw [← pow_dvd_iff (by omega)]
  change 4 ∣ n+1 ↔ _
  omega

theorem k_one {n : Nat} : k n = 1 ↔ n % 4 = 1 := by
  unfold k
  rw [v2_one_iff]
  omega

theorem g_one {n : Nat} : g n = 1 ↔ u n % 4 = 3 := by
  have := u_odd n
  unfold g
  rw [v2_one_iff]
  omega

theorem g_zero {n : Nat} : g n = 0 ↔ u n = 1 := by
  have := u_odd n
  by_cases h : u n = 1
  · simp [g, h]
  have hh := pow_dvd_iff (n := u n - 1) (a := 1) (by omega)
  change 2 ∣ u n - 1 ↔ _ at hh
  unfold g
  omega

theorem k_one_D {n : Nat} (hn : 1 < n) (hk : k n = 1) : D n := by
  have he := decomp n
  rw [hk] at he
  have ho := k_one.mp hk
  have hm := g_zero (n := n)
  unfold D
  omega

theorem A_k {n : Nat} (h : A n) : 2 ≤ k n := by
  have hp := k_pos h.2.1
  have hh : k n ≠ 1 := fun he => not_stop (k_one_D h.1 he) (.inr h)
  omega

theorem s_one {n : Nat} (hk : 2 ≤ k n) : s n = 1 := by
  have := two_le_k.mp hk
  unfold s
  rw [v2_one_iff]
  omega

theorem up_eq {n : Nat} (hk : 2 ≤ k n) : 2 * S n = 3*n+1 := by
  simpa [s_one hk] using (S_eq n).symm

theorem up_gt {n : Nat} (hk : 2 ≤ k n) : n < S n := by
  have := up_eq hk
  omega

theorem up_factor {n : Nat} (hk : 2 ≤ k n) :
    S n + 1 = 2 ^ (k n-1) * (3*u n) := by
  have h : n+1 = 2 ^ (k n-1) * 2 * u n := by
    rw [← Nat.pow_succ, show (k n-1).succ = k n by omega]
    exact decomp n
  have := up_eq hk
  rw [Nat.mul_right_comm] at h
  rw [Nat.mul_left_comm]
  omega

theorem k_step {n : Nat} (hk : 2 ≤ k n) : k (S n) = k n - 1 := by
  unfold k at *
  rw [up_factor (n := n) hk]
  exact v2_pow_mul _ (by have := u_odd n; omega)

theorem u_step {n : Nat} (hk : 2 ≤ k n) : u (S n) = 3 * u n := by
  have h := decomp (S n)
  rw [k_step hk, up_factor hk] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) h.symm

theorem g_step {n : Nat} (hk : 2 ≤ k n) :
    (g n = 1 → 2 ≤ g (S n)) ∧ (g n ≠ 1 → g (S n) = 1) := by
  have he := u_step hk
  have hu := u_odd n
  have h0 := g_zero (n := S n)
  have h1 := g_one (n := S n)
  have h2 := g_one (n := n)
  omega

theorem delta_d {n : Nat} (hk : 2 ≤ k n) :
    d (S n) - d n = (g n : Int) - (g (S n) : Int) - 1 := by
  have := k_step hk
  unfold d
  omega

theorem ascent {n j : Nat} (hj : j < k n) :
    k (run S j n) = k n - j ∧ u (run S j n) = 3^j * u n := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨hk,hu⟩ := ih (by omega)
    have h : 2 ≤ k (run S j n) := by omega
    rw [run_last, k_step h, u_step h, hu, Nat.pow_succ]
    exact ⟨by omega, by grind⟩

theorem ascent_closed {n j : Nat} (hj : j < k n) :
    run S j n + 1 = 2^(k n-j) * (3^j * u n) := by
  obtain ⟨hk,hu⟩ := ascent hj
  rw [decomp (run S j n), hk, hu]

/-- 可拆判据排除全 1 数。 -/
theorem split_iff {n : Nat} (hn : 1 < n) (ho : n%2 = 1) :
    D n ↔ u n ≠ 1 ∧ 2 ^ k n ∣ (u n - 1) := by
  have hu := u_odd n
  have h0 := g_zero (n := n)
  have hp := k_pos ho
  by_cases he : u n = 1
  · unfold D
    omega
  rw [pow_dvd_iff (by omega)]
  simp [D, hn, ho, he, g]

end Collatz
