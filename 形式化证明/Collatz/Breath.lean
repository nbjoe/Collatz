import Collatz.Growth

/-! 呼吸端点和部分返回映射。S、T 的步数均精确计数。 -/
namespace Collatz

/-- 吸收版端点。合法输入为 A 或 1，先到 1 时返回 1。 -/
def Bhat (n : Nat) := endpoint (splitPoint n)

/-- 只对 A 上的完整呼吸返回 some。输入不合法或先到 1 时返回 none。 -/
def B (n : Nat) : Option Nat :=
  if A n ∧ A (Bhat n) then some (Bhat n) else none

theorem a_eq {n t : Nat} (h : A n) (f : First A n t) : a n = t :=
  (first_A h).1.unique f

theorem split_after_one {n : Nat} (h : A n) (hd : D (S n)) :
    a n = 1 ∧ splitPoint n = S n := by
  have he := a_eq h ((First.zero (fun ha => not_stop hd (.inr ha))).cons h)
  exact ⟨he, by rw [splitPoint, he]; rfl⟩

theorem endpoint_stop {x : Nat} (h : Stop x) : endpoint x = x := by
  rw [endpoint, b_eq (.stop h), run_zero]

theorem endpoint_high {x : Nat} (h : D x) (hk : 3 ≤ k x) :
    b x = 1 ∧ c x = 1 ∧ endpoint x = S x := by
  have he := b_eq (.high h hk)
  have hs := s_one (n := x) (by omega)
  exact ⟨he, by simp [c, he, cost, hs], by rw [endpoint, he]; rfl⟩

theorem endpoint_one {x : Nat} (h : D x) (hk : k x = 1) :
    b x = b (S x)+1 ∧ c x = s x + c (S x) ∧ endpoint x = endpoint (S x) := by
  have he := b_eq (.one h hk (path_b (S_odd _)))
  exact ⟨he, by rw [c,he,cost]; rfl, by rw [endpoint,he]; rfl⟩

theorem endpoint_two {x : Nat} (h : D x) (hk : k x = 2) :
    b x = b (S (S x))+2 ∧ endpoint x = endpoint (S (S x)) := by
  have he := b_eq (.two h hk (path_b (S_odd _)))
  exact ⟨he, by rw [endpoint,he]; rfl⟩

@[simp] theorem Bhat_one : Bhat 1 = 1 := by
  have hk : k 1 = 1 := k_one.mpr (by decide)
  have ha : a 1 = 0 := by simp [a, hk, seek]
  simpa [Bhat,splitPoint,ha] using endpoint_stop (x := 1) (.inl rfl)

theorem breath_stop {n : Nat} (h : A n) : Stop (Bhat n) :=
  (first_D (first_A h).2.1).2.1

theorem breath_result {n : Nat} (h : A n) :
    (Bhat n = 1 ∧ B n = none) ∨ (A (Bhat n) ∧ B n = some (Bhat n)) := by
  rcases breath_stop h with he | ha
  · exact .inl ⟨he, by simp [B, he, A]⟩
  · exact .inr ⟨ha, by simp [B, h, ha]⟩

theorem as_S (n : Nat) : run S (a n + b (splitPoint n)) n = Bhat n := by
  rw [run_add]
  rfl

theorem first_gt {n t : Nat} (h : A n) (ht : t ≤ a n) (hp : 0 < t) :
    n < run S t n := by
  induction t with
  | zero => omega
  | succ t ih =>
    have hg := up_gt (A_k ((first_A h).1.during t (by omega)))
    rw [run_last]
    cases t with
    | zero => exact hg
    | succ t => exact Nat.lt_trans (ih (by omega) (by omega)) hg

theorem split_gt {n : Nat} (h : A n) : n < splitPoint n :=
  first_gt h (Nat.le_refl _) (first_A h).2.2.1

theorem high_return {n : Nat} (h : A n) (hr : 3 ≤ R n) :
    A (Bhat n) ∧ B n = some (Bhat n) ∧ n < Bhat n ∧
    k (Bhat n) = R n - 1 ∧ g (Bhat n) = 1 := by
  have hd := (first_A h).2.1
  have he : Bhat n = S (splitPoint n) := (endpoint_high hd hr).2.2
  have ha : A (Bhat n) := he.symm ▸ D_high hd hr
  have hk : 2 ≤ k (splitPoint n) := Nat.le_trans (by decide : 2 ≤ 3) hr
  have ⟨ht,hg,_⟩ := D_step hd hk
  refine ⟨ha, by simp [B,h,ha], ?_⟩
  rw [he]
  exact ⟨Nat.lt_trans (split_gt h) (up_gt hk), ht, hg⟩

theorem cost_add (x t r : Nat) :
    cost (t+r) x = cost t x + cost r (run S t x) := by
  induction t generalizing x with
  | zero => simp [cost]
  | succ t ih => rw [Nat.succ_add, cost, ih, cost, run_succ, Nat.add_assoc]

theorem cost_A {x t : Nat} (f : First A x t) : cost t x = t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have ha : A x := f.during 0 (by omega)
    have ft : First A (S x) t := ⟨fun i hi => f.during (i+1) (by omega), f.finish⟩
    rw [cost, s_one (A_k ha), ih ft, Nat.add_comm]

theorem iter_S_via_T {n : Nat} (ho : n%2 = 1) (t : Nat) :
    run T (t + cost t n) n = run S t n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [cost, show t+1+(s n+cost t (S n)) = s n+1+(t+cost t (S n)) by omega,
      run_add, S_via_T ho, ih (S_odd _), run_succ]

theorem as_T {n : Nat} (h : A n) :
    run T (2*a n + b (splitPoint n) + c (splitPoint n)) n = Bhat n := by
  have he := iter_S_via_T h.2.1 (a n + b (splitPoint n))
  rw [as_S, cost_add, cost_A (first_A h).1] at he
  rw [← he]
  unfold c splitPoint
  congr 1
  omega

end Collatz
