import Collatz.InfinitePath

-- References [rozier2018] in references/references.bib
-- Background only. The explicit recursive word is a project construction with priority unassessed.

/-! 不最终周期、每个有限前缀都能实现、每个正长度前缀都扩张，
    却没有同一个普通正奇数起点的明确例子。 -/
namespace Collatz.FalsePath

def W : Nat → List Nat
  | 0 => [1,2]
  | n+1 => (W n ++ W n) ++ [1,1]

theorem nested (i j : Nat) (h : i ≤ j) : ∃ tail, W j = W i ++ tail := by
  induction j with
  | zero => exact ⟨[],by simp [show i = 0 by omega]⟩
  | succ j ih =>
    by_cases hh : i = j+1
    · exact ⟨[],by simp [hh]⟩
    obtain ⟨tail,he⟩ := ih (by omega)
    rw [W,he]
    exact ⟨tail ++ ((W i ++ tail) ++ [1,1]),by simp [List.append_assoc]⟩

theorem pos (n : Nat) : ∀ d ∈ W n, 0 < d := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    intro d hd
    simp [W] at hd
    rcases hd with h | h | h | h <;> first | exact ih _ h | omega

theorem stats (n : Nat) : n+2 ≤ (W n).length ∧ (W n).sum = (W n).length + 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [W,List.sum_append,List.length_append,Nat.pow_succ]
    change n+1+2 ≤ (W n).length + (W n).length + 2 ∧
      (W n).sum + (W n).sum + 2 = (W n).length+(W n).length+2+2^n*2
    omega

def family : Tower where
  seq := W
  pos := pos
  nested := nested
  grows := by
    intro i
    have hl := (stats i).1
    rw [(stats i).2]
    exact Nat.le_trans (by omega : i ≤ (W i).length) (Nat.le_add_right _ _)

/-- 每个非空前缀都满足严格幂比较，包括截断在一对指数中间的情况。 -/
def Expands (ds : List Nat) : Prop :=
  ∀ j, 0 < j → j ≤ ds.length → 2^(ds.take j).sum < 3^j

theorem Expands.full {u : List Nat} (h : Expands u) (hp : 0 < u.length) :
    2^u.sum < 3^u.length := by simpa using h _ hp (Nat.le_refl _)

theorem Expands.append {u v : List Nat} (hu : Expands u) (hv : Expands v) :
    Expands (u++v) := by
  intro j hj hl
  rw [List.length_append] at hl
  by_cases h : j ≤ u.length
  · rw [List.take_append_of_le_length h]
    exact hu j hj h
  rw [List.take_append,List.take_of_length_le (Nat.le_of_not_ge h),List.sum_append,Nat.pow_add]
  have hu' : 2^u.sum ≤ 3^u.length := by
    cases u with
    | nil => decide
    | cons => exact Nat.le_of_lt (hu.full (by simp))
  have hv' := hv (j-u.length) (by omega) (by omega)
  calc
    _ ≤ 3^u.length * 2^(List.take (j-u.length) v).sum := Nat.mul_le_mul_right _ hu'
    _ < 3^u.length * 3^(j-u.length) := Nat.mul_lt_mul_of_pos_left hv' (Nat.pow_pos (by decide))
    _ = _ := by rw [← Nat.pow_add,show u.length+(j-u.length) = j by omega]

theorem expands (i : Nat) : Expands (W i) := by
  induction i with
  | zero =>
    intro j hj hl
    change j ≤ 2 at hl
    rcases show j = 1 ∨ j = 2 by omega with rfl | rfl <;> decide
  | succ i ih =>
    rw [W]
    apply (ih.append ih).append
    intro j hj hl
    change j ≤ 2 at hl
    rcases show j = 1 ∨ j = 2 by omega with rfl | rfl <;> decide

theorem every_prefix_grows {n x : Nat} (h : Follows (W n) x) (j : Nat)
    (hj : 0 < j) (hl : j ≤ (W n).length) : x < run S j x := by
  have he := expands n j hj hl
  rw [← h.eq_word,word_take hl,word_sum] at he
  have hp := h.odd
  have hm := Nat.mul_lt_mul_of_pos_right he (show 0 < x by omega)
  exact Nat.lt_of_mul_lt_mul_left (by rw [actual_affine hp j]; omega)

theorem minimum_grows {n x : Nat} (h : Follows (W (n+1)) x) :
    2^(2^n+1) ≤ x := by
  rw [W] at h
  have hl := (stats n).1
  have hb := repeat_obstruction (follows_prefix h) ((expands n).full (by omega))
  rw [(stats n).2,Nat.add_assoc,Nat.pow_add] at hb
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans hb (Nat.mul_le_mul_right x (Nat.sub_le _ _))) (Nat.pow_pos (by decide))

theorem no_single_start : ¬ ∃ x, family.RealizedBy x := by
  rintro ⟨x,h⟩
  have he := minimum_grows (n := x) (x := x) (h (x+1))
  have hh := Nat.lt_two_pow_self (n := x)
  have := Nat.lt_two_pow_self (n := 2^x+1)
  omega

theorem unbounded : ¬ ∃ M, ∀ i, family.rep i ≤ M :=
  fun h => no_single_start (family.bounded_iff.mp h)

/-- 只在两下标都属于当前层时比较。嵌套且长度无界，等价于极限词最终周期。 -/
def EventuallyPeriodic : Prop :=
  ∃ N p : Nat, 0 < p ∧ ∀ n i, N ≤ i → i+p < (W n).length →
    (W n)[i]? = (W n)[i+p]?

theorem not_periodic : ¬ EventuallyPeriodic := by
  rintro ⟨N,p,hp,h⟩
  let n := N+p+1
  let u := W n
  let k := u.length
  have hl : N+p+1+2 ≤ k := (stats n).1
  have h1 : u[1]? = some 2 := by
    obtain ⟨tail,ht⟩ := nested 0 n (by omega)
    unfold u
    rw [ht,List.getElem?_append_left (by decide : 1 < (W 0).length)]
    rfl
  -- 第一份和第二份的末尾相同，后接的第二个符号分别为 2 与 1。
  by_cases hp1 : p = 1
  · have h' := h (n+1) k (by omega) (by simp [W]; change k+p < k + (k + 2); omega)
    have h0 : u[0]? = some 1 := by
      obtain ⟨tail,ht⟩ := nested 0 n (by omega)
      unfold u
      rw [ht,List.getElem?_append_left (by decide : 0 < (W 0).length)]
      rfl
    change ((u++u)++[1,1])[k]? = ((u++u)++[1,1])[k+p]? at h'
    rw [List.getElem?_append_left (by rw [List.length_append]; change k < k+k; omega),
        List.getElem?_append_left (i := k+p) (by rw [List.length_append]; change k+p < k+k; omega),
        List.getElem?_append_right (Nat.le_refl k),List.getElem?_append_right (show k ≤ k+p by omega),
        show k-k=0 by omega,show k+p-k=1 by omega,h0,h1] at h'
    contradiction
  let i := k+1-p
  have hi : i < k := by unfold i; omega
  have hi' : i+p=k+1 := by unfold i; omega
  have bound : (W (n+1)).length = k+k+2 := by rw [W,List.length_append,List.length_append]; rfl
  have e := h (n+1) i (by unfold i; omega) (by omega)
  have f := h (n+1) (k+i) (by omega) (by omega)
  rw [hi'] at e
  rw [show k+i+p=k+k+1 by omega] at f
  change ((u++u)++[1,1])[i]? = ((u++u)++[1,1])[k+1]? at e
  change ((u++u)++[1,1])[k+i]? = ((u++u)++[1,1])[k+k+1]? at f
  have len : (u++u).length = k+k := List.length_append
  rw [List.getElem?_append_left (by rw [len]; omega : i < (u++u).length),
      List.getElem?_append_left hi,
      List.getElem?_append_left (by rw [len]; omega : k+1 < (u++u).length),
      List.getElem?_append_right (show k ≤ k+1 by omega),show k+1-k=1 by omega,h1] at e
  rw [List.getElem?_append_left (by rw [len]; omega : k+i < (u++u).length),
      List.getElem?_append_right (show k ≤ k+i by omega),show k+i-k=i by omega,
      List.getElem?_append_right (show (u++u).length ≤ k+k+1 by omega),
      len,show k+k+1-(k+k)=1 by omega,e] at f
  contradiction

end Collatz.FalsePath
