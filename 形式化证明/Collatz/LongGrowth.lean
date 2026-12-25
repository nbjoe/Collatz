import Collatz.Signature

/-! 无任意起点通用的固定下降时限。这里只排除一致上界。 -/
namespace Collatz

theorem Streak.suffix {n m i : Nat} (h : Streak m n) (hi : i ≤ m) :
    Streak (m-i) (run Bhat i n) := by
  induction i generalizing m n with
  | zero => simpa using h
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [run_succ, Nat.succ_sub_succ_eq_sub]
      exact ih h.step.2.2.2 (by omega)

theorem Streak.rising {n m i : Nat} (h : Streak m n) (hi : i < m) :
    B (run Bhat i n) = some (run Bhat (i+1) n) ∧ run Bhat i n < run Bhat (i+1) n := by
  have hh := h.suffix (i := i) (by omega)
  rw [show m-i = (m-i-1)+1 by omega] at hh
  rw [run_last]
  exact ⟨hh.step.1,hh.step.2.1⟩

theorem Streak.increase {n m i : Nat} (h : Streak m n) (hi : i ≤ m) :
    n ≤ run Bhat i n := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (h.rising (i := i) hi).2)

theorem Streak.scaled {n m i : Nat} (h : Streak m n) (hi : i ≤ m) :
    8^i * (run Bhat i n + 5) = 9^i * (n+5) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh := h.suffix (i := i) (by omega)
    rw [show m-i = (m-i-1)+1 by omega] at hh
    rw [run_last, Nat.pow_succ, Nat.mul_assoc, hh.step.2.2.1,
      Nat.mul_left_comm, ih (by omega), Nat.pow_succ]
    ac_rfl

def seed (m q : Nat) := 2^(3*m+4) * q - 5

theorem seed_add (m : Nat) {q : Nat} (hq : 0 < q) : seed m q + 5 = 2^(3*m+4)*q := by
  have he : 16 ≤ 2^(3*m+4) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 3*m+4 by omega)
  have := Nat.le_mul_of_pos_right (2^(3*m+4)) hq
  exact Nat.sub_add_cancel (by omega)

theorem seed_streak (m : Nat) {q : Nat} (hq : 0 < q) : Streak m (seed m q) :=
  streak_dvd.mpr ⟨q,seed_add m hq⟩

theorem seed_formula {m i q : Nat} (hq : 0 < q) (hi : i ≤ m) :
    run Bhat i (seed m q) + 5 = 9^i * 2^(3*(m-i)+4) * q := by
  have he := (seed_streak m hq).scaled hi
  have hp : 2^(3*m+4) = 8^i * 2^(3*(m-i)+4) := by
    change _ = (2^3)^i * 2^(3*(m-i)+4)
    rw [← Nat.pow_mul, ← Nat.pow_add, show 3*i+(3*(m-i)+4) = 3*m+4 by omega]
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 8) (n := i))
  rw [he, seed_add m hq, hp]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem arbitrarily_long (m : Nat) :
    ∃ n, A n ∧ ∀ i, i < m → run Bhat i n < run Bhat (i+1) n := by
  have h := seed_streak m (q := 1) (by decide)
  exact ⟨_,h.low.in_A,fun i hi => (h.rising hi).2⟩

/-- 全称与存在量词不能互换。即使只从 Low 起步，也没有统一的有限下降时限。 -/
theorem no_uniform_descent :
    ¬ ∃ M, ∀ n, A n → ∃ t, t ≤ M ∧ run Bhat t n < n := by
  rintro ⟨M,h⟩
  have hs := seed_streak M (q := 1) (by decide)
  obtain ⟨t,ht,hd⟩ := h _ hs.low.in_A
  exact Nat.not_lt_of_le (hs.increase ht) hd

theorem no_infinite_streak (n : Nat) : ¬ ∀ m, Streak m n := by
  intro h
  have := streak_iff.mp (h (v2 (n+5)))
  omega

end Collatz
