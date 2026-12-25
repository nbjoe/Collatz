import Collatz.FirstExit

/-! 可拆点的三种局部转移。每个不立即返回 A 的块严格下降。 -/
namespace Collatz

def cost : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => s x + cost t (S x)

theorem S_le_of_s {x j : Nat} (h : j ≤ s x) : 2^j * S x ≤ 3*x+1 := by
  rw [S_eq x]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem s_two_le {x : Nat} (h : k x = 1) : 2 ≤ s x := by
  have := k_one.mp h
  unfold s
  rw [← pow_dvd_iff (by omega)]
  change 4 ∣ 3*x+1
  omega

theorem s_three_iff {x : Nat} (h : k x = 1) : 3 ≤ s x ↔ g x = 1 := by
  have he := decomp x
  rw [h] at he
  change x+1 = 2*u x at he
  unfold s
  rw [← pow_dvd_iff (by omega), g_one]
  change 8 ∣ 3*x+1 ↔ _
  omega

theorem s_two_iff {x : Nat} (h : k x = 1) : s x = 2 ↔ x % 8 = 1 := by
  have h2 := s_two_le h
  have h4 := k_one.mp h
  have h8 := pow_dvd_iff (a := 3) (n := 3*x+1) (by omega)
  change 8 ∣ 3*x+1 ↔ 3 ≤ s x at h8
  omega

theorem D_step {x : Nat} (h : D x) (hk : 2 ≤ k x) :
    k (S x) = k x - 1 ∧ g (S x) = 1 ∧ 1 < S x := by
  have := h.2.2
  exact ⟨k_step hk, (g_step hk).2 (by omega), Nat.lt_trans h.1 (up_gt hk)⟩

theorem D_high {x : Nat} (h : D x) (hk : 3 ≤ k x) : A (S x) := by
  obtain ⟨ht,hg,hn⟩ := D_step h (by omega)
  exact ⟨hn, S_odd _, by omega⟩

theorem D_one {x : Nat} (h : D x) (hk : k x = 1) :
    2 ≤ s x ∧ 4 * S x ≤ 3*x+1 ∧ S x < x := by
  have hn := h.1
  have hs := s_two_le hk
  have he : 4 * S x ≤ 3*x+1 := S_le_of_s hs
  exact ⟨hs, he, by omega⟩

theorem D_two {x : Nat} (h : D x) (hk : k x = 2) :
    D (S x) ∧ s x = 1 ∧ 3 ≤ s (S x) ∧
    16 * S (S x) ≤ 9*x+5 ∧ S (S x) < x ∧ 19 ≤ x := by
  obtain ⟨ht,hg,hn⟩ := D_step h (by omega)
  have hk' : k (S x) = 1 := by omega
  have hs := (s_three_iff hk').mpr hg
  have h8 : 8 * S (S x) ≤ 3*S x+1 := S_le_of_s hs
  have he := up_eq (n := x) (by omega)
  have hx := h.1
  have hu := u_odd x
  have hd := decomp x
  have ⟨hu1,h4⟩ := (split_iff hx h.2.1).mp h
  rw [hk] at hd h4
  change 4 ∣ u x-1 at h4
  exact ⟨k_one_D hn hk', s_one (by omega), hs, by omega, by omega, by omega⟩

/-- 两步块的精确公式与总除二次数。 -/
theorem D_two_exact {x : Nat} (hk : k x = 2) :
    9*x+5 = 2^(s x + s (S x)) * S (S x) ∧ v2 (9*x+5) = s x + s (S x) := by
  have he := up_eq (n := x) (by omega)
  have hm : 9*x+5 = 2^(s x + s (S x)) * S (S x) := by
    rw [Nat.pow_add, Nat.mul_assoc, ← S_eq (S x), s_one (by omega)]
    omega
  exact ⟨hm, by rw [hm, v2_pow_mul _ (S_odd _)]⟩

/-- 从任意奇数出发，按块分解一直到 1 或 A。 -/
inductive DPath : Nat → Nat → Prop
  | stop {x} (h : Stop x) : DPath x 0
  | high {x} (h : D x) (hk : 3 ≤ k x) : DPath x 1
  | one {x t} (h : D x) (hk : k x = 1) (tail : DPath (S x) t) : DPath x (t+1)
  | two {x t} (h : D x) (hk : k x = 2) (tail : DPath (S (S x)) t) : DPath x (t+2)

theorem path_exists (x : Nat) (ho : x%2 = 1) : ∃ t, DPath x t := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases stop_or_D ho with hs | h
    · exact ⟨0, .stop hs⟩
    have hp := k_pos ho
    by_cases h1 : k x = 1
    · obtain ⟨t,p⟩ := ih (S x) (D_one h h1).2.2 (S_odd x)
      exact ⟨t+1, .one h h1 p⟩
    by_cases h2 : k x = 2
    · obtain ⟨t,p⟩ := ih (S (S x)) (D_two h h2).2.2.2.2.1 (S_odd _)
      exact ⟨t+2, .two h h2 p⟩
    exact ⟨1, .high h (by omega)⟩

theorem DPath.first {x t : Nat} (p : DPath x t) :
    First D x t ∧ Stop (run S t x) := by
  induction p with
  | stop h => exact ⟨.zero (fun hd => not_stop hd h), h⟩
  | high h hk =>
    have hs := D_high h hk
    exact ⟨(First.zero (fun hd => not_stop hd (.inr hs))).cons h, .inr hs⟩
  | one h _ _ ih => exact ⟨ih.1.cons h, ih.2⟩
  | two h hk _ ih => exact ⟨(ih.1.cons (D_two h hk).1).cons h, ih.2⟩

theorem DPath.cost_bound {x t : Nat} (p : DPath x t) : 2*t ≤ cost t x + 1 := by
  induction p with
  | stop => simp
  | high h hk => simp [cost, s_one (show 2 ≤ k _ from Nat.le_trans (by decide : 2 ≤ 3) hk)]
  | one h hk _ ih =>
    have := s_two_le hk
    rw [cost]
    omega
  | two h hk _ ih =>
    obtain ⟨_,hs,hs',_⟩ := D_two h hk
    rw [cost,cost]
    omega

end Collatz
