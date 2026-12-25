import Collatz.Affine

/-! 周期的代数判据。允许重复绕行，周期长度未必最小。 -/
namespace Collatz

def gap (ds : List Nat) := 2^ds.sum - 3^ds.length

theorem offset_odd {ds : List Nat} (hne : ds ≠ []) (hp : ∀ d ∈ ds, 0 < d) :
    offset ds % 2 = 1 := by
  cases ds with
  | nil => contradiction
  | cons d ds =>
    have hd : 2 ∣ 2^d := Nat.pow_dvd_pow 2 (hp d (by simp))
    have hh := Nat.dvd_mul_right_of_dvd hd (offset ds)
    have h3 : 3^ds.length % 2 = 1 := by
      rw [Nat.pow_mod,show 3%2=1 by decide,Nat.one_pow]
    rw [offset]
    omega

theorem gap_pos {ds : List Nat} {x : Nat} (hne : ds ≠ []) (hp : ∀ d ∈ ds, 0 < d)
    (he : gap ds*x = offset ds) : 0 < gap ds := by
  have ho := offset_odd hne hp
  by_cases h : gap ds = 0
  · rw [h,Nat.zero_mul] at he
    omega
  omega

/-- 正向由展开轨道得到。反向由奇偶性与唯一剩余类还原全部指数。 -/
theorem cycle_iff {ds : List Nat} {x : Nat} (hne : ds ≠ []) (hp : ∀ d ∈ ds, 0 < d) :
    Follows ds x ∧ run S ds.length x = x ↔ gap ds*x = offset ds := by
  constructor
  · intro h
    have he := (affine_iff hp h.1.odd).mpr h
    rw [gap, Nat.sub_mul, he, Nat.add_sub_cancel_left]
  · intro he
    have ho := offset_odd hne hp
    have hx : x%2 = 1 := by
      rw [← he, Nat.mul_mod] at ho
      by_cases hm : x%2 = 0
      · simp [hm] at ho
      omega
    have hl : 3^ds.length < 2^ds.sum := Nat.lt_of_sub_pos (gap_pos hne hp he)
    have hh : gap ds + 3^ds.length = 2^ds.sum := Nat.sub_add_cancel (Nat.le_of_lt hl)
    apply (affine_iff hp hx).mp
    rw [← hh,Nat.add_mul,he,Nat.add_comm]

theorem cycle_unique {ds : List Nat} {x y : Nat} (hne : ds ≠ []) (hp : ∀ d ∈ ds, 0 < d)
    (hx : Follows ds x ∧ run S ds.length x = x)
    (hy : Follows ds y ∧ run S ds.length y = y) : x = y := by
  have hex := (cycle_iff hne hp).mp hx
  have hey := (cycle_iff hne hp).mp hy
  exact Nat.eq_of_mul_eq_mul_left (gap_pos hne hp hex) (hex.trans hey.symm)

/-- 纯整数检验，排除固定点 1。gap 在自然数上截断，故显式要求正。 -/
def Candidate (ds : List Nat) : Prop :=
  0 < gap ds ∧ gap ds ∣ offset ds ∧ gap ds < offset ds

instance (ds : List Nat) : Decidable (Candidate ds) := by unfold Candidate; infer_instance

theorem candidate_iff {ds : List Nat} (hne : ds ≠ []) (hp : ∀ d ∈ ds, 0 < d) :
    Candidate ds ↔ ∃ x, 1 < x ∧ Follows ds x ∧ run S ds.length x = x := by
  constructor
  · rintro ⟨hg,⟨x,he⟩,hl⟩
    have hx : 1 < x := Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_one,← he]; exact hl)
    exact ⟨x,hx,(cycle_iff hne hp).mpr he.symm⟩
  · rintro ⟨x,hx,hh⟩
    have he := (cycle_iff hne hp).mp hh
    have hg := gap_pos hne hp he
    have hl := Nat.mul_lt_mul_of_pos_left hx hg
    rw [Nat.mul_one,he] at hl
    exact ⟨hg,⟨x,he.symm⟩,hl⟩

def HasOddCycle : Prop := ∃ x, 1 < x ∧ x%2 = 1 ∧ ∃ t, 0 < t ∧ run S t x = x

theorem odd_cycle_iff_word :
    HasOddCycle ↔ ∃ ds : List Nat, ds ≠ [] ∧ (∀ d ∈ ds, 0 < d) ∧ Candidate ds := by
  constructor
  · rintro ⟨x,hx,ho,t,ht,he⟩
    have hn : word t x ≠ [] := List.ne_nil_of_length_pos (by simpa using ht)
    have hp := word_pos ho t
    exact ⟨_,hn,hp,(candidate_iff hn hp).mpr ⟨x,hx,word_actual ho t,by simpa using he⟩⟩
  · rintro ⟨ds,hn,hp,hc⟩
    obtain ⟨x,hx,hw,he⟩ := (candidate_iff hn hp).mp hc
    exact ⟨x,hx,hw.odd,ds.length,by cases ds <;> simp_all,he⟩

end Collatz
