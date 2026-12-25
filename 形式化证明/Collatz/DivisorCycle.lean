import Collatz.Alternatives

/-! 固定正系数下的除数序列。对任意状态选择规则给出必要条件。 -/
namespace Collatz.DivisorCycle

def Path (K B : Nat) : List Nat → Nat → Nat → Prop
  | [], x, y => x=y
  | d::ds, x, y => ∃ z, K*x+B=d*z ∧ Path K B ds z y

def bias (K : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => K^ds.length + d*bias K ds

theorem affine {K B x y : Nat} {ds : List Nat} (h : Path K B ds x y) :
    ds.prod*y = K^ds.length*x + B*bias K ds := by
  induction ds generalizing x with
  | nil => simp [bias,show x=y from h]
  | cons d ds ih =>
    obtain ⟨z,hz,ht⟩ := h
    rw [List.prod_cons,Nat.mul_assoc,ih ht,Nat.mul_add,Nat.mul_left_comm d (K^ds.length),
      ← hz,Nat.mul_add (K^ds.length),List.length_cons,Nat.pow_succ,bias,
      Nat.mul_add B,Nat.mul_comm B (K^ds.length),Nat.mul_left_comm B d,
      Nat.mul_assoc (K^ds.length),Nat.add_assoc]

theorem cycle {K B x : Nat} {ds : List Nat} (hk : 0<K) (hb : 0<B)
    (hne : ds ≠ []) (h : Path K B ds x x) :
    K^ds.length < ds.prod ∧ (ds.prod - K^ds.length)*x = B*bias K ds := by
  have hc : 0 < bias K ds := by
    cases ds with
    | nil => contradiction
    | cons d ds => exact Nat.add_pos_left (Nat.pow_pos hk) _
  have he := affine h
  have hp := Nat.mul_pos hb hc
  exact ⟨Nat.lt_of_mul_lt_mul_right (by omega : K^ds.length*x < ds.prod*x),
    by rw [Nat.sub_mul]; omega⟩

/-- 由实际函数选择的商，保留每一步真实除数。 -/
def divisors (K B : Nat) (f : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | t+1, x => ((K*x+B)/f x) :: divisors K B f t (f x)

theorem actual {K B : Nat} {f : Nat → Nat} {P : Nat → Prop}
    (step : ∀ x, P x → P (f x) ∧ f x ∣ K*x+B) (t x : Nat) (hx : P x) :
    Path K B (divisors K B f t x) x (run f t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    obtain ⟨hp,hd⟩ := step x hx
    exact ⟨f x,by rw [Nat.mul_comm _ (f x),Nat.mul_div_cancel' hd],ih _ hp⟩

theorem S_path {x : Nat} (ho : x%2=1) (t : Nat) :
    Path 3 1 ((word t x).map (fun j => 2^j)) x (run S t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact ⟨S x,S_eq x,ih (S_odd _)⟩

end Collatz.DivisorCycle
