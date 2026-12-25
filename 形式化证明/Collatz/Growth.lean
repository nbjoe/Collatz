import Collatz.Bound

/-! 用一次归纳同时追踪末步上升的两种例外与其余路径的上界。 -/
namespace Collatz

structure Estimates (x t r z : Nat) : Prop where
  cap : 2*z ≤ 3*x+1
  instant : t = 1 ∧ r = 1 → 2*z = 3*x+1
  delayed : t = 2 ∧ r = 3 → 8*z = 9*x+7
  other : ¬(t = 1 ∧ r = 1) → 8*z ≤ 9*x+7
  growth : x < z ↔ (t = 1 ∧ r = 1) ∨ (t = 2 ∧ r = 3)

theorem DPath.estimates {x t : Nat} (p : DPath x t) :
    Estimates x t (cost t x) (run S t x) := by
  induction p with
  | stop h =>
    rw [run_zero, cost]
    constructor <;> omega
  | @high x h hk =>
    have hk' : 2 ≤ k x := by omega
    have := up_eq hk'
    rw [run_succ,run_zero,cost,cost,s_one hk']
    constructor <;> omega
  | @one x t h hk tail ih =>
    obtain ⟨hs,he,_⟩ := D_one h hk
    have hc := tail.cost_bound
    have hn := h.1
    have hcap := ih.cap
    have hi := ih.instant
    have ho := ih.other
    rw [run_succ, cost]
    by_cases h2 : s x = 2
    · have h8 := (s_two_iff hk).mp h2
      have h4 := S_eq x
      rw [h2] at h4
      change 3*x+1 = 4*S x at h4
      by_cases hf : t = 1 ∧ cost t (S x) = 1
      · have := hi hf
        constructor <;> omega
      · have := ho hf
        constructor <;> omega
    · have h8 : 8*S x ≤ 3*x+1 := S_le_of_s (j := 3) (by omega)
      constructor <;> omega
  | @two x t h hk _ ih =>
    obtain ⟨_,hs,hs',he,_,hx⟩ := D_two h hk
    have := ih.cap
    rw [run_succ,run_succ,cost,cost]
    constructor <;> omega

/-- 只比较可拆段终点和可拆点，不能用此判据判断整次呼吸。 -/
theorem split_growth_iff {x : Nat} (h : D x) :
    x < endpoint x ↔ (b x = 1 ∧ c x = 1) ∨ (b x = 2 ∧ c x = 3) :=
  (path_b h.2.1).estimates.growth

theorem split_ne {x : Nat} (h : D x) : endpoint x ≠ x := by
  have hs := (first_D h).2.1
  intro he
  rw [he] at hs
  exact not_stop h hs

theorem split_drop_iff {x : Nat} (h : D x) :
    endpoint x < x ↔ ¬ ((b x = 1 ∧ c x = 1) ∨ (b x = 2 ∧ c x = 3)) := by
  rw [← split_growth_iff h]
  have := split_ne h
  omega

end Collatz
