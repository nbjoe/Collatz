import Collatz.Signature

/-! 反向检验。对照模型与本项目的 S 分开定义。
    control 5 1、control 3 5 为仿射对照，F 为只改一处的对照。 -/
namespace Collatz.Controls

def control (q r n : Nat) := part (q*n+r)

theorem five_cycle :
    D 13 ∧ D 33 ∧ D 83 ∧ control 5 1 13 = 33 ∧ control 5 1 33 = 83 ∧
    control 5 1 83 = 13 := by decide +kernel

theorem three_five_cycle :
    D 19 ∧ A 31 ∧ D 49 ∧ control 3 5 19 = 31 ∧ control 3 5 31 = 49 ∧
    control 3 5 49 = 19 ∧ control 3 5 1 = 1 := by decide +kernel

theorem three_five_copy (n : Nat) :
    v2 (3*(5*n)+5) = s n ∧ control 3 5 (5*n) = 5*S n := by
  have he : 3*(5*n)+5 = 2^s n * (5*S n) := by
    rw [Nat.mul_left_comm (2^s n) 5,← S_eq n]
    omega
  have ho : 5*S n % 2 = 1 := by have := S_odd n; omega
  rw [control,he,v2_pow_mul _ ho,part_pow _ ho]
  exact ⟨rfl,rfl⟩

def base (j : Nat) := 16*2^j-5
def site (j : Nat) := 24*2^j-7
def numerator (j x : Nat) := if x = site j then 4 * base j else 3*x+1
def F (j x : Nat) := part (numerator j x)

variable {j : Nat}

theorem geometry (hj : 3 ≤ j) :
    A (base j) ∧ D (site j) ∧ S (base j) = site j ∧
    S (site j) = 18*2^j-5 ∧ A (S (site j)) ∧ s (site j) = 2 ∧
    base j < S (site j) ∧ base j < site j := by
  have hp : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hd : 8 ∣ 2^j := Nat.pow_dvd_pow 2 hj
  have ha : Low (base j) := low_iff.mpr (by unfold base; omega)
  have he : S (base j) = site j := by
    have ht := up_eq (A_k ha.in_A)
    unfold base site at *
    omega
  obtain ⟨_,_,hD,_,hs,_,_⟩ := ha.step
  rw [he] at hD hs
  have hq := S_eq (site j)
  rw [hs] at hq
  have ho : S (site j) = 18*2^j-5 := by unfold site at *; omega
  have hL : Low (S (site j)) := low_iff.mpr (by omega)
  exact ⟨ha.in_A,hD,he,ho,hL.in_A,hs,by unfold base; omega,by unfold base site; omega⟩

theorem unchanged {x : Nat} (hne : x ≠ site j) : F j x = S x := by
  simp [F,numerator,hne,S]

theorem edited (hj : 3 ≤ j) : F j (site j) = base j := by
  have ho := (geometry hj).1.2.1
  rw [F,numerator,ite_eq_left rfl]
  exact part_pow 2 ho

/-- 任意固定低位精度均可保留。此处比较奇支分子。 -/
theorem preserves (hj : 3 ≤ j) (x : Nat) :
    numerator j x % 2^(j+3) = (3*x+1) % 2^(j+3) ∧
    v2 (numerator j x) = s x := by
  by_cases he : x = site j
  · subst x
    obtain ⟨ha,_,_,_,_,hs,_⟩ := geometry hj
    rw [numerator,ite_eq_left rfl,hs]
    have hp : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have hh : 3*site j+1 = 4*base j+2^(j+3)*1 := by
      rw [Nat.pow_add]
      unfold site base
      omega
    rw [hh,Nat.add_mul_mod_self_left]
    exact ⟨rfl,v2_pow_mul 2 ha.2.1⟩
  · simp [numerator,he,s]

theorem creates_cycle (hj : 3 ≤ j) :
    F j (base j) = site j ∧ F j (site j) = base j ∧
    ∀ t, run (F j) t (base j) ≠ 1 := by
  obtain ⟨ha,hd,he,_,_,_,_,hlt⟩ := geometry hj
  have hf := (unchanged (j := j) (Nat.ne_of_lt hlt)).trans he
  refine ⟨hf,edited hj,?_⟩
  intro t
  have hh : run (F j) t (base j) = base j ∨ run (F j) t (base j) = site j := by
    induction t with
    | zero => exact .inl rfl
    | succ t ih =>
      rw [run_last]
      rcases ih with h | h <;> simp [h,hf,edited hj]
  have := ha.1
  omega

theorem preserves_A {n : Nat} (hj : 3 ≤ j) (ha : A n) (i : Nat) (hi : i ≤ a n) :
    run (F j) i n = run S i n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := (first_A ha).1.during i hi
    have hn : run S i n ≠ site j := by
      intro he
      rw [he] at h
      exact not_stop (geometry hj).2.1 (.inr h)
    rw [run_last,run_last,ih (by omega),unchanged hn]

theorem preserves_D_prefix {x : Nat} (hj : 3 ≤ j) (hd : D x)
    (i : Nat) (hi : i < b x) : run (F j) i x = run S i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := (first_D hd).1.during (i+1) hi
    have hn : run S i x ≠ site j := by
      intro he
      rw [run_last,he] at h
      exact not_stop h (.inr (geometry hj).2.2.2.2.1)
    rw [run_last,run_last,ih (by omega),unchanged hn]

/-- 可拆段的首次退出时间、除二指数序列和严格增长判据均保留。 -/
theorem preserves_D {x : Nat} (hj : 3 ≤ j) (hd : D x) :
    (∀ i, i < b x → D (run (F j) i x) ∧ v2 (numerator j (run (F j) i x)) = s (run S i x)) ∧
    Stop (run (F j) (b x) x) ∧
    (x < run (F j) (b x) x ↔ (b x = 1 ∧ c x = 1) ∨ (b x = 2 ∧ c x = 3)) := by
  obtain ⟨hfirst,hstop,hb,_⟩ := first_D hd
  constructor
  · intro i hi
    rw [preserves_D_prefix hj hd i hi]
    exact ⟨hfirst.during i hi,(preserves hj _).2⟩
  rw [← split_growth_iff hd]
  have hs : b x-1+1=b x := by omega
  have he : run (F j) (b x) x = F j (run S (b x-1) x) := by
    calc
      _ = run (F j) (b x-1+1) x := by rw [hs]
      _ = _ := by rw [run_last,preserves_D_prefix hj hd _ (by omega)]
  have he' : endpoint x = S (run S (b x-1) x) := by rw [← run_last S _ x,hs]; rfl
  by_cases hm : run S (b x-1) x = site j
  · rw [he,hm,edited hj]
    rw [hm] at he'
    obtain ⟨ha,_,_,hval,_,_,hlt,_⟩ := geometry hj
    have hng : ¬ x < endpoint x := by
      intro h
      have est : Estimates x (b x) (c x) (endpoint x) := (path_b hd.2.1).estimates
      have hp : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
      rcases (split_growth_iff hd).mp h with hh | hh
      · have := est.instant hh; omega
      · have := est.delayed hh; omega
    exact ⟨.inr ha,by omega⟩
  · rw [he,unchanged hm,← he']
    exact ⟨hstop,Iff.rfl⟩

end Collatz.Controls
