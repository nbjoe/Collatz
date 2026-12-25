import Collatz.Prefix

/-! 有限前缀筛选的组成。一个合格指数词在共同模数下占多少个奇剩余类。 -/
namespace Collatz

def height (j : Nat) := (3^j : Nat).log2

theorem height_iff {q j : Nat} : q ≤ height j ↔ 2^q ≤ 3^j :=
  Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide)))

def Admissible (ds : List Nat) : Prop :=
  (∀ d ∈ ds, 0 < d) ∧ ∀ j, j ≤ ds.length → (ds.take j).sum ≤ height j

theorem admissible_append {ds : List Nat} {d : Nat} :
    Admissible (ds++[d]) ↔
      Admissible ds ∧ 0 < d ∧ ds.sum+d ≤ height (ds.length+1) := by
  constructor
  · rintro ⟨hp,hq⟩
    have hlast := hq _ (Nat.le_refl _)
    rw [List.take_length] at hlast
    refine ⟨⟨fun e he => hp e (by simp [he]),?_⟩,hp d (by simp),by simpa using hlast⟩
    intro j hj
    have := hq j (by simp; omega)
    rwa [List.take_append_of_le_length hj] at this
  · rintro ⟨⟨hp,hq⟩,hd,hl⟩
    constructor
    · intro e he
      rcases List.mem_append.mp he with hm | hm
      · exact hp e hm
      · have : e = d := by simpa using hm
        omega
    · intro j hj
      by_cases h : j ≤ ds.length
      · rw [List.take_append_of_le_length h]
        exact hq j h
      · have he : j = (ds++[d]).length := by simp at hj ⊢; omega
        rw [he,List.take_length]
        simpa using hl

theorem word_take {j t x : Nat} (hj : j ≤ t) : (word t x).take j = word j x := by
  induction j generalizing x t with
  | zero => simp [word]
  | succ j ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [word,List.take_succ_cons,ih (by omega),word]

theorem Follows.eq_word {ds : List Nat} {x : Nat} (h : Follows ds x) :
    word ds.length x = ds := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨_,he,ht⟩ := h
    rw [List.length_cons,word,he,ih ht]

theorem admissible_word {x : Nat} (ho : x%2 = 1) (L : Nat) :
    Admissible (word L x) ↔ Survives L x := by
  constructor
  · rintro ⟨_,hb⟩ j hj
    have hh := hb j (by simpa using hj)
    rwa [word_take hj,word_sum,height_iff] at hh
  · intro h
    refine ⟨word_pos ho L,?_⟩
    intro j hj
    rw [word_length] at hj
    rw [word_take hj,word_sum,height_iff]
    exact h j hj

/-- 同一长度的合格序列对应互不重叠的起点类。 -/
theorem disjoint_words {ds es : List Nat} {x : Nat} (hd : Follows ds x)
    (he : Follows es x) (hl : ds.length = es.length) : ds = es := by
  have hh := hd.eq_word
  rw [hl,he.eq_word] at hh
  exact hh.symm

theorem admissible_sum {ds : List Nat} (ha : Admissible ds) :
    ds.sum ≤ height ds.length := by simpa using ha.2 ds.length (Nat.le_refl _)

/-- 周期内，指定合格序列的所有起点恰可用 i=0,...,2^(H-Q)-1 参数化。 -/
theorem residue_lifts {ds : List Nat} (ha : Admissible ds) :
    ∃ r, r < 2^(ds.sum+1) ∧ r%2 = 1 ∧
      ∀ x, (x < 2^(height ds.length+1) ∧ Follows ds x) ↔
        ∃ i, i < 2^(height ds.length-ds.sum) ∧ x = r + 2^(ds.sum+1)*i := by
  obtain ⟨r,hr,ho,hclass⟩ := word_class ds ha.1
  have hs := admissible_sum ha
  have he : 2^(height ds.length+1) = 2^(height ds.length-ds.sum)*2^(ds.sum+1) := by
    rw [← Nat.pow_add, show height ds.length-ds.sum+(ds.sum+1) = height ds.length+1 by omega]
  refine ⟨r,hr,ho,?_⟩
  intro x
  rw [he,hclass,← Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
  constructor
  · rintro ⟨hl,hm⟩
    exact ⟨_,hl,by rw [← hm,Nat.mod_add_div]⟩
  · rintro ⟨i,hi,rfl⟩
    rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hr,
      Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    exact ⟨hi,rfl⟩

theorem survives_mod {x y L : Nat} (ho : x%2 = 1) (hs : Survives L x)
    (he : x % 2^(height L+1) = y % 2^(height L+1)) : y%2 = 1 ∧ Survives L y := by
  have ha := (admissible_word ho L).mpr hs
  have hl := admissible_sum ha
  rw [word_length] at hl
  have hd := Nat.pow_dvd_pow 2 (Nat.add_le_add_right hl 1)
  have hf := (follows_iff_mod (word_actual ho L) y).mpr (mod_shrink he.symm hd)
  have hw := hf.eq_word
  rw [word_length] at hw
  exact ⟨hf.odd,(admissible_word hf.odd L).mp (by rw [hw]; exact ha)⟩

/-- 共同模数是 2^4700，奇剩余类共 2^4699 个。 -/
theorem height_2965 : height 2965 = 4699 := by
  unfold height
  apply (Nat.log2_eq_iff (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3)))).mpr
  decide +kernel

/-- 全 1 起点给出任意长的无下降前缀，保证筛选后仍有起点。 -/
theorem survives_ones {x L : Nat} (hk : L < k x) : Survives L x := by
  have hc (i : Nat) (hi : i ≤ L) : cost i x = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have ht := (ascent (n := x) (j := i) (by omega)).1
      have hs := s_one (n := run S i x) (by omega)
      rw [cost_add,ih (by omega),cost,hs,cost]
  intro i hi
  rw [hc i hi]
  exact Nat.pow_le_pow_left (by decide) _

set_option exponentiation.threshold 5000 in
theorem survives_example :
    ∃ x, 1000001 ≤ x ∧ x%2 = 1 ∧ Survives 2965 x := by
  let x := 2^2966-1
  have hm : 1000001 ≤ x := by unfold x; decide +kernel
  have ho : x%2 = 1 := by unfold x; decide +kernel
  have he : x+1 = 2^2966*1 := by unfold x; decide +kernel
  have hk : k x = 2966 := by rw [k,he,v2_pow_mul _ (by decide)]
  exact ⟨x,hm,ho,survives_ones (by omega)⟩

end Collatz
