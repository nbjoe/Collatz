import Collatz.History

/-! 第一次 R=3 时的第二次增长判据，以及对历史长度的必要条件。 -/
namespace Collatz

theorem endpoint_not_high {z : Nat} (ho : z%2 = 1) (hn : ¬(D z ∧ 3 ≤ k z)) :
    8*endpoint z ≤ 9*z+7 := by
  apply (path_b ho).estimates.other
  rintro ⟨hb,hc⟩
  rcases stop_or_D ho with hs | hd
  · have := b_eq (.stop hs)
    omega
  have hp := k_pos ho
  have hl : k z < 3 := Nat.lt_of_not_ge (fun h => hn ⟨hd,h⟩)
  by_cases h : k z = 1
  · have h2 := s_two_le h
    rw [hb,cost] at hc
    omega
  have := (endpoint_two hd (by omega)).1
  omega

/-- v 是 R=3 可拆点的奇系数。y 为它的下一点，Y 是从 y 再走两步的点。 -/
private theorem low_return {v y Y : Nat} (hu : v%8 = 1) (hv : v ≠ 1)
    (hy : y+1 = 12*v) (hY : 2*Y+1 = 27*v) (hout : Bhat y = endpoint Y) :
    y < Bhat y ↔ s Y = 2 ∧ D (S Y) ∧ 3 ≤ k (S Y) := by
  have hk : k Y = 1 := k_one.mpr (by omega)
  have hd : D Y := k_one_D (by omega) hk
  rw [hout,(endpoint_one hd hk).2.2]
  have hs := s_two_le hk
  have hc := endpoint_cap _ (S_odd Y)
  by_cases he : s Y = 2
  · have hz := S_eq Y
    rw [he] at hz
    by_cases hh : D (S Y) ∧ 3 ≤ k (S Y)
    · rw [(endpoint_high hh.1 hh.2).2.2]
      have ht := up_eq (n := S Y) (by have := hh.2; omega)
      exact iff_of_true (by omega) ⟨he,hh⟩
    have hm := endpoint_not_high (S_odd Y) hh
    exact iff_of_false (by omega) (fun h => hh h.2)
  · have hm : 8*S Y ≤ 3*Y+1 := S_le_of_s (j := 3) (by omega)
    exact iff_of_false (by omega) (fun h => he h.1)

theorem second_three_iff {x : Nat} (h : D x) (hr : k x = 3) :
    S x < Bhat (S x) ↔ s (S (S (S x))) = 2 ∧
      D (S (S (S (S x)))) ∧ 3 ≤ k (S (S (S (S x)))) := by
  have hu : u x%8 = 1 := D_residue (r := 3) h (by omega)
  have hv := ((split_iff h.1 h.2.1).mp h).1
  have hd := decomp x
  rw [hr] at hd
  have he := up_eq (n := x) (by omega)
  have hl : Low (S x) := low_iff.mpr (by omega)
  obtain ⟨_,_,_,_,_,hy,hout⟩ := hl.step
  exact low_return hu hv (by omega) (by omega) hout

theorem second_three_residue {x : Nat} (h : D x) (hr : k x = 3)
    (hg : S x < Bhat (S x)) : u x%32 = 9 ∧ u x ≠ 9 := by
  obtain ⟨hs,_,hk⟩ := (second_three_iff h hr).mp hg
  have hu : u x%8 = 1 := D_residue (r := 3) h (by omega)
  have hd := decomp x
  rw [hr] at hd
  have he := up_eq (n := x) (by omega)
  have hl : Low (S x) := low_iff.mpr (by omega)
  have hy := hl.step.2.2.2.2.2.1
  have hz := S_eq (S (S (S x)))
  rw [hs] at hz
  have hm := two_le_k (n := S (S (S (S x)))) |>.mp (by omega)
  have hm' := k_two (w := S (S (S (S x))))
  omega

theorem second_three_history {n : Nat} (h : A n) (hr : R n = 3)
    (hg : Bhat n < Bhat (Bhat n)) : a n = 1 := by
  obtain ⟨hf,hd,hp,hb⟩ := first_A h
  have he : Bhat n = S (splitPoint n) := (endpoint_high hd (Nat.le_of_eq hr.symm)).2.2
  rw [he] at hg
  obtain ⟨hres,hne⟩ := second_three_residue hd hr hg
  by_cases h1 : a n = 1
  · exact h1
  let i := a n-2
  have hi : i+2 = a n := by unfold i; omega
  have ha := hf.during i (by omega)
  have hrun : run S 2 (run S i n) = splitPoint n := by
    rw [← run_add,hi,splitPoint]
  have ht := (ascent (n := n) (j := i) (by omega)).1
  have hh : k (run S i n) = 5 := by have := (split_formula h).1; omega
  obtain ⟨_,hu⟩ := ascent (n := run S i n) (j := 2) (by omega)
  rw [hrun] at hu
  have hd' : D (run S i n) := by
    rw [split_iff ha.1 ha.2.1,hh]
    change _ ∧ 32 ∣ u (run S i n)-1
    omega
  exact False.elim (not_stop hd' (.inr ha))

end Collatz
