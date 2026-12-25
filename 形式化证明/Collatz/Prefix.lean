import Collatz.Certificate

-- References [terras1976 everett1977] in references/references.bib
-- Stopping-time background. Coefficient crossing and actual descent have distinct definitions.

/-! 下降时刻与指数和。大起点的短前缀可用斜率精确判断首次下降。
    更长的前缀仍可使用含常数项的必要条件。 -/
namespace Collatz

theorem power_of_drop {x t : Nat} (ho : x%2 = 1) (hd : run S t x < x) :
    3^t < 2^cost t x := by
  have he := actual_affine ho t
  have hh := Nat.mul_lt_mul_of_pos_left hd (Nat.pow_pos (n := cost t x) (by decide : 0 < 2))
  rw [he] at hh
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hh)

/-- 只有前面各点均不低于起点时，才能用此式单独判断本步。 -/
theorem short_first_iff {x t : Nat} (hx : 1000001 ≤ x) (ho : x%2 = 1)
    (ht : t < 2966) (hn : ∀ i, i < t → x ≤ run S i x) :
    run S t x < x ↔ 3^t < 2^cost t x := by
  refine ⟨power_of_drop ho,?_⟩
  intro hs
  have hp : 0 < t := by
    cases t with
    | zero => simp [cost] at hs
    | succ => omega
  apply Nat.lt_of_not_ge
  intro he
  have h := product_bound (M := 1000001) (t := t) (x := x)
    (fun i hi => Nat.le_trans hx (hn i hi))
  have h' := Nat.le_trans (Nat.mul_le_mul_left _ he) h
  have hb := Nat.le_of_mul_le_mul_right h' (show 0 < x by omega)
  rw [Nat.mul_comm] at hb
  exact Nat.not_lt_of_le (fraction_bound (ratio_lower hp hs lower_power)
    (ratio_upper hp hb upper_power)) ht

/-- 在前 L 步中曾经下降，当且仅当至少一个前缀的除二指数和越过阈值。 -/
theorem short_window_iff {x L : Nat} (hx : 1000001 ≤ x) (ho : x%2 = 1)
    (hl : L < 2966) :
    (∃ j, j ≤ L ∧ run S j x < x) ↔ ∃ j, j ≤ L ∧ 3^j < 2^cost j x := by
  constructor
  · rintro ⟨j,hj,hd⟩
    exact ⟨j,hj,power_of_drop ho hd⟩
  · rintro ⟨j,hj,hs⟩
    apply Classical.byContradiction
    intro h
    have hn : ∀ i, i < j → x ≤ run S i x :=
      fun i hi => Nat.le_of_not_lt (fun hd => h ⟨i,by omega,hd⟩)
    exact h ⟨j,hj,(short_first_iff hx ho (by omega) hn).mpr hs⟩

def PrefixOK (M : Nat) (ds : List Nat) : Prop :=
  ∀ L H, ds = L ++ H → gap L * M ≤ offset L

theorem follows_prefix {L H : List Nat} {x : Nat} (h : Follows (L++H) x) : Follows L x := by
  induction L generalizing x with
  | nil => exact h.odd
  | cons d L ih =>
    obtain ⟨ho,hs,ht⟩ := h
    exact ⟨ho,hs,ih ht⟩

theorem prefix_ok {ds : List Nat} {x M : Nat} (hm : M ≤ x) (hw : Follows ds x)
    (hn : ∀ j, x ≤ run S j x) : PrefixOK M ds := by
  rintro L H rfl
  have ha := (follows_prefix hw).affine
  have hle := Nat.mul_le_mul_left (2^L.sum) (hn L.length)
  rw [ha] at hle
  apply Nat.le_trans (Nat.mul_le_mul_left (gap L) hm)
  rw [gap,Nat.sub_mul]
  omega

/-- 在非空自然数集合中取最小元。 -/
private theorem get_min {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ y, P y → n ≤ y := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hs : ∃ y, y < n ∧ P y
    · obtain ⟨y,hy,hy'⟩ := hs
      exact ih y hy hy'
    exact ⟨n,hn,fun y hy => Nat.le_of_not_lt (fun hl => hs ⟨y,hl,hy⟩)⟩

/-- 取周期上的最小奇数为起点，前缀筛选不会漏掉任何非平凡周期。 -/
theorem odd_cycle_iff_filtered :
    HasOddCycle ↔ ∃ ds : List Nat, 2966 ≤ ds.length ∧
      (∀ d ∈ ds, 0 < d) ∧ Candidate ds ∧ PrefixOK 1000001 ds := by
  constructor
  · rintro ⟨x,hx,ho,p,hp,he⟩
    obtain ⟨y,⟨i,hi⟩,hmin⟩ :=
      get_min (P := fun y => ∃ i, run S i x = y) ⟨x,0,rfl⟩
    have hm : 1000001 ≤ y := by
      rw [← hi]
      exact cycle_floor (fun n hn hl => hits_million n hn (by omega)) hx ho hp he i
    have hy : y%2 = 1 := by rw [← hi]; exact run_odd ho i
    have hc : run S p y = y := by rw [← hi, ← run_add, Nat.add_comm, run_add, he]
    have hl := (nontrivial_S_period (by omega : 1 < y) hy hp hc).1
    have hw := word_actual hy p
    have hpos := word_pos hy p
    have hne := List.ne_nil_of_length_pos (by simpa using hp : 0 < (word p y).length)
    refine ⟨word p y,by simpa using hl,hpos,?_,prefix_ok hm hw ?_⟩
    · exact (candidate_iff hne hpos).mpr ⟨y,by omega,hw,by simpa using hc⟩
    · intro j
      exact hmin _ ⟨i+j,by rw [run_add,hi]⟩
  · rintro ⟨ds,hl,hp,hc,_⟩
    exact odd_cycle_iff_word.mpr ⟨ds,List.ne_nil_of_length_pos (by omega),hp,hc⟩

/-- 经过短前缀筛选后仍需研究的奇数。取 j=0 时不等式自动成立。 -/
def Survives (L x : Nat) : Prop := ∀ j, j ≤ L → 2^cost j x ≤ 3^j

theorem survives_iff {L x : Nat} (hx : 1000001 ≤ x) (ho : x%2 = 1) (hl : L < 2966) :
    Survives L x ↔ ∀ j, j ≤ L → x ≤ run S j x := by
  constructor
  · intro hs j hj
    apply Nat.le_of_not_lt
    intro hd
    exact Nat.not_lt_of_le (hs j hj) (power_of_drop ho hd)
  · intro hn j hj
    apply Nat.le_of_not_lt
    intro hh
    obtain ⟨i,hi,hd⟩ := (short_window_iff hx ho hl).mpr ⟨j,hj,hh⟩
    exact Nat.not_lt_of_le (hn i hi) hd

/-- 若猜想为假，最小的奇数反例同时通过有限指数和筛选及任意长度的仿射前缀筛选。 -/
theorem least_counterexample (h : ¬Conjecture) :
    ∃ x, 1000001 ≤ x ∧ x%2 = 1 ∧ ¬Hits S x ∧
      (∀ j, x ≤ run S j x) ∧ Survives 2965 x ∧
      ∀ t, PrefixOK 1000001 (word t x) := by
  have he : ∃ x, x%2 = 1 ∧ ¬Hits S x := by
    apply Classical.byContradiction
    intro hn
    apply h
    apply conjecture_iff_odd.mpr
    intro x ho
    exact Classical.byContradiction (fun hx => hn ⟨x,ho,hx⟩)
  obtain ⟨x,⟨ho,hn⟩,hmin⟩ := get_min he
  have hx : 1000001 ≤ x := by
    apply Nat.le_of_not_lt
    intro hl
    obtain ⟨t,ht⟩ := hits_million x (by omega) (by omega)
    have hh := hits_T_to_S (n := x) (by omega) ht
    rw [part_odd ho] at hh
    exact hn hh
  have hall (j : Nat) : x ≤ run S j x := by
    apply hmin
    refine ⟨run_odd ho j,?_⟩
    rintro ⟨t,ht⟩
    exact hn ⟨j+t,by rw [run_add,ht]⟩
  exact ⟨x,hx,ho,hn,hall,(survives_iff hx ho (by decide)).mpr (fun j _ => hall j),
    fun t => prefix_ok hx (word_actual ho t) hall⟩

/-- 将待证命题缩小到筛选留下的起点。只需证明这些点最终取得一次严格下降。 -/
theorem conjecture_iff_survivors : Conjecture ↔
    ∀ x, 1000001 ≤ x → x%2 = 1 → Survives 2965 x → ∃ t, x > run S t x := by
  constructor
  · intro h x hx ho _
    obtain ⟨t,ht⟩ := conjecture_iff_odd.mp h x ho
    exact ⟨t,by omega⟩
  · intro hs
    apply Classical.byContradiction
    intro h
    obtain ⟨x,hx,ho,_,hall,hp,_⟩ := least_counterexample h
    obtain ⟨t,ht⟩ := hs x hx ho hp
    exact Nat.not_lt_of_le (hall t) ht

end Collatz
