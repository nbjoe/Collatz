import Collatz.FalsePath

-- References [tao2022] in references/references.bib
-- Uses the affine identity. Coverage of a window differs from endpoint congruence.

/-! 奇模数与指数词。输入可以任选奇模剩余类，覆盖结论用有限表核验。 -/
namespace Collatz.OddMod

theorem cancel_two {m z : Nat} (hm : m%2 = 1) (h : m ∣ 2*z) : m ∣ z := by
  obtain ⟨k,hk⟩ := h
  have he : k%2 = 0 := by
    have e := congrArg (fun x => x%2) hk
    change (2*z)%2 = (m*k)%2 at e
    rw [Nat.mul_mod m k,hm,Nat.one_mul,Nat.mod_mod] at e
    omega
  obtain ⟨l,hl⟩ := Nat.dvd_of_mod_eq_zero he
  rw [hl, Nat.mul_left_comm m 2] at hk
  exact ⟨l, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hk⟩

theorem cancel_pow {m z : Nat} (hm : m%2 = 1) (q : Nat) :
    m ∣ 2^q*z ↔ m ∣ z := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^q) 2, Nat.mul_assoc]
    exact ⟨fun h => ih.mp (cancel_two hm h), fun h => Nat.dvd_mul_left_of_dvd (ih.mpr h) _⟩

/-- 固定低位后，可以用周期平移命中任意奇模剩余类。 -/
theorem lift {m : Nat} (hm : m%2 = 1) (a b j : Nat) :
    ∃ t, (a + 2^j*t)%m = b%m := by
  induction j with
  | zero =>
    have he : m*a = a + (m-1)*a := by
      rw [Nat.sub_mul, Nat.one_mul]
      have := Nat.le_mul_of_pos_left a (show 0 < m by omega)
      omega
    refine ⟨(m-1)*a+b,?_⟩
    rw [Nat.pow_zero,Nat.one_mul,← Nat.add_assoc,← he,Nat.add_comm,Nat.add_mul_mod_self_left]
  | succ j ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨u,hu,he⟩ : ∃ u, u%2=0 ∧ (a+2^j*u)%m=b%m := by
      by_cases h : t%2 = 0
      · exact ⟨t,h,ht⟩
      · refine ⟨t+m,by omega,?_⟩
        rw [Nat.mul_add,← Nat.add_assoc,Nat.add_mul_mod_self_right,ht]
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero hu
    exact ⟨v,by rw [Nat.pow_succ,Nat.mul_assoc,← hv,he]⟩

theorem free_input {m : Nat} (hm : m%2=1) (u : List Nat)
    (hp : ∀ d ∈ u, 0 < d) (r : Nat) : ∃ x, Follows u x ∧ x%m=r%m := by
  obtain ⟨x,hx⟩ := word_exists u hp
  obtain ⟨t,ht⟩ := lift hm x r (u.sum+1)
  exact ⟨_,(follows_iff_mod hx _).mpr (Nat.add_mul_mod_self_left _ _ _),ht⟩

/-- 指数词固定后，轨道第 j 项被 m 整除的充要条件。 -/
theorem hit_iff {m x r j : Nat} {u : List Nat}
    (hm : m%2=1) (hx : Follows u x) (hr : x%m = r%m) (hj : j ≤ u.length) :
    m ∣ run S j x ↔ (3^j*r + offset (u.take j))%m = 0 := by
  have he : 2^(cost j x)*run S j x = 3^j*x + offset (u.take j) := by
    rw [actual_affine hx.odd,← hx.eq_word,word_take hj]
  have ht : (3^j*x)%m = (3^j*r)%m := by rw [Nat.mul_mod,hr,← Nat.mul_mod]
  rw [← cancel_pow hm (cost j x),he,Nat.dvd_iff_mod_eq_zero,
    Nat.add_mod_eq_add_mod_right _ ht]

def covers (m : Nat) (u : List Nat) (js : List Nat) : Bool :=
  (List.range m).all fun r => js.any fun j =>
    decide (j ≤ u.length ∧ (3^j*r + offset (u.take j))%m = 0)

theorem coverage_iff {m : Nat} {u js : List Nat} (hm : m%2=1)
    (hp : ∀ d ∈ u, 0 < d) :
    covers m u js = true ↔
      ∀ x, Follows u x → ∃ j ∈ js, j ≤ u.length ∧ m ∣ run S j x := by
  simp only [covers,List.all_eq_true,List.mem_range,List.any_eq_true,decide_eq_true_eq]
  constructor
  · intro h x hx
    obtain ⟨j,hj,hl,he⟩ := h (x%m) (Nat.mod_lt _ (by omega))
    exact ⟨j,hj,hl,(hit_iff hm hx (Nat.mod_mod _ _).symm hl).mpr he⟩
  · intro h r _
    obtain ⟨x,hx,hr⟩ := free_input hm u hp r
    obtain ⟨j,hj,hl,he⟩ := h x hx
    exact ⟨j,hj,hl,(hit_iff hm hx hr hl).mp he⟩

open FalsePath

theorem W2_five : ∀ x, Follows (W 2) x →
    ∃ j ∈ [0,1,3,5,9], j ≤ (W 2).length ∧ 5 ∣ run S j x :=
  (coverage_iff (by decide : 5%2=1) (pos 2)).mp (by decide +kernel)

theorem W3_seven : ∀ x, Follows (W 3) x →
    ∃ j ∈ [0,2,1,15,8,4,10], j ≤ (W 3).length ∧ 7 ∣ run S j x :=
  (coverage_iff (by decide : 7%2=1) (pos 3)).mp (by decide +kernel)

theorem W3_eleven : ∀ x, Follows (W 3) x →
    ∃ j ∈ [0,7,3,10,15,6,13,1,2,4,12], j ≤ (W 3).length ∧ 11 ∣ run S j x :=
  (coverage_iff (by decide : 11%2=1) (pos 3)).mp (by decide +kernel)

theorem sharp_windows :
    covers 5 (W 2) (List.range 9) = false ∧
    covers 7 (W 3) (List.range 15) = false ∧
    covers 11 (W 3) (List.range 15) = false := by decide +kernel

/-- 任意固定模数的因数均可同时避开任意长的增长段。 -/
theorem avoid {m : Nat} (hm : 0 < m) (t : Nat) :
    ∃ x, x%2=1 ∧ (∀ i, i < t → run S i x < run S (i+1) x) ∧
      ∀ i, i ≤ t → m ∣ run S i x + 1 := by
  have aux (n : Nat) : ∀ x, x%2=1 → 2^(n+1)*m ∣ x+1 →
      (∀ i, i < n → run S i x < run S (i+1) x) ∧
      ∀ i, i ≤ n → m ∣ run S i x + 1 := by
    induction n with
    | zero =>
      intro x _ hx
      exact ⟨by omega,fun i hi => by
        rw [show i=0 by omega]
        exact Nat.dvd_trans (Nat.dvd_mul_left _ _) hx⟩
    | succ n ih =>
      intro x _ hx
      have h4 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ n+1+1 by omega))
        (Nat.dvd_trans (Nat.dvd_mul_right _ _) hx)
      have he := up_eq (n := x) ((pow_dvd_iff (a:=2) (by omega)).mp h4)
      have hd : 2^(n+1)*m ∣ S x+1 := by
        apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (2^(n+1)),← Nat.pow_succ,
          show 2*(S x+1) = 3*(x+1) by omega]
        exact Nat.dvd_mul_left_of_dvd hx _
      obtain ⟨hr,hd'⟩ := ih (S x) (S_odd _) hd
      constructor
      · intro i hi
        cases i with
        | zero => change x < S x; omega
        | succ i => exact hr i (by omega)
      · intro i hi
        cases i with
        | zero => exact Nat.dvd_trans (Nat.dvd_mul_left _ _) hx
        | succ i => exact hd' i (by omega)
  have h : 2 ∣ 2^(t+1)*m := Nat.dvd_mul_right_of_dvd
    (Nat.pow_dvd_pow 2 (show 1 ≤ t+1 by omega)) _
  have hp := Nat.mul_pos (Nat.pow_pos (n:=t+1) (by decide : 0 < 2)) hm
  exact ⟨2^(t+1)*m-1, by omega, aux t _ (by omega) (by rw [Nat.sub_add_cancel hp]; exact Nat.dvd_refl _)⟩

end Collatz.OddMod
