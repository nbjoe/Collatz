import Std

/-! 奇数映射与二进制尾部。只依赖 Lean 标准库。 -/
namespace Collatz

/-- v₂ 在正数上的通常定义。对 0 取 0，以实现全 1 数的 g 约定。 -/
def v2 (n : Nat) : Nat :=
  if n = 0 then 0 else if n % 2 = 0 then v2 (n / 2) + 1 else 0
termination_by n
decreasing_by omega

def part (n : Nat) := n / 2 ^ v2 n

@[simp] theorem v2_zero : v2 0 = 0 := by rw [v2]; decide
theorem v2_odd {n : Nat} (h : n % 2 = 1) : v2 n = 0 := by
  rw [v2, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem v2_double {n : Nat} (hn : 0 < n) : v2 (2*n) = v2 n + 1 := by
  rw [v2, ite_eq_right (by omega), ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem v2_pow_mul (a : Nat) {u : Nat} (hu : u % 2 = 1) :
    v2 (2^a*u) = a := by
  induction a with
  | zero => simpa using v2_odd hu
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc, v2_double, ih]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)

theorem factor_exists (n : Nat) (hn : 0 < n) :
    ∃ u : Nat, u % 2 = 1 ∧ n = 2 ^ v2 n * u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · obtain ⟨u,hu,eq⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨u, hu, ?_⟩
      have hv : v2 n = v2 (n/2) + 1 := by rw [v2, ite_eq_right (by omega), ite_eq_left he]
      rw [hv, Nat.pow_succ, Nat.mul_comm (2^_) 2, Nat.mul_assoc, ← eq]
      omega
    · exact ⟨n, by omega, by simp [v2_odd (show n % 2 = 1 by omega)]⟩

theorem factor {n : Nat} (hn : 0 < n) :
    part n % 2 = 1 ∧ n = 2 ^ v2 n * part n := by
  obtain ⟨u,hu,he⟩ := factor_exists n hn
  have hp : part n = u := by
    unfold part
    exact (congrArg (fun t => t / 2 ^ v2 n) he).trans
      (Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)))
  rw [hp]
  exact ⟨hu, he⟩

theorem pow_dvd_iff {n a : Nat} (hn : 0 < n) :
    2^a ∣ n ↔ a ≤ v2 n := by
  obtain ⟨u, hu, he⟩ := factor_exists n hn
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro ha
    have hd := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show v2 n + 1 ≤ a by omega)) h
    obtain ⟨m,hm⟩ := hd
    rw [Nat.pow_succ, Nat.mul_assoc] at hm
    have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) (he.symm.trans hm)
    omega
  · intro ha
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 ha) ⟨u, he⟩

/-- 原始 Collatz 映射、除二指数及下一奇数。 -/
def T (n : Nat) := if n % 2 = 0 then n / 2 else 3*n+1
def s (n : Nat) := v2 (3*n+1)
def S (n : Nat) := part (3*n+1)
def k (n : Nat) := v2 (n+1)
def u (n : Nat) := part (n+1)
def g (n : Nat) := v2 (u n - 1)
def d (n : Nat) : Int := (k n : Int) - (g n : Int)

def A (n : Nat) : Prop := 1 < n ∧ n % 2 = 1 ∧ g n < k n
def D (n : Nat) : Prop := 1 < n ∧ n % 2 = 1 ∧ k n ≤ g n
def Stop (n : Nat) : Prop := n = 1 ∨ A n

instance (n : Nat) : Decidable (A n) := by unfold A; infer_instance
instance (n : Nat) : Decidable (D n) := by unfold D; infer_instance
instance (n : Nat) : Decidable (Stop n) := by unfold Stop; infer_instance

theorem S_odd (n : Nat) : S n % 2 = 1 := (factor (n := 3*n+1) (by omega)).1
theorem S_eq (n : Nat) : 3*n+1 = 2 ^ s n * S n := (factor (n := 3*n+1) (by omega)).2
theorem u_odd (n : Nat) : u n % 2 = 1 := (factor (n := n+1) (by omega)).1
theorem decomp (n : Nat) : n+1 = 2 ^ k n * u n := (factor (n := n+1) (by omega)).2

theorem k_pos {n : Nat} (ho : n % 2 = 1) : 0 < k n :=
  (pow_dvd_iff (a := 1) (n := n+1) (by omega)).mp (by simp; omega)

theorem not_stop {n : Nat} (h : D n) : ¬ Stop n := by
  unfold D at h
  unfold Stop A
  omega

theorem stop_or_D {n : Nat} (ho : n % 2 = 1) : Stop n ∨ D n := by
  unfold Stop A D
  omega

/-- 按时间先后迭代 f，零步返回输入。 -/
def run (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | t+1, n => run f t (f n)

@[simp] theorem run_zero (f : Nat → Nat) (n : Nat) : run f 0 n = n := rfl
theorem run_succ (f : Nat → Nat) (t n : Nat) :
    run f (t+1) n = run f t (f n) := rfl

theorem run_add (f : Nat → Nat) (a b n : Nat) :
    run f (a+b) n = run f b (run f a n) := by
  induction a generalizing n with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, run_succ, ih, run_succ f a]

theorem run_last (f : Nat → Nat) (a n : Nat) :
    run f (a+1) n = f (run f a n) := run_add f a 1 n

theorem T_halves (a n : Nat) : run T a (2^a*n) = n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [run_succ, Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc]
    have h : ∀ x, T (2*x) = x := by intro x; unfold T; split <;> omega
    rw [h, ih]

theorem S_via_T {n : Nat} (ho : n % 2 = 1) : run T (s n+1) n = S n := by
  rw [run_succ, show T n = 3*n+1 by simp [T,ho], S_eq n, T_halves]

end Collatz
