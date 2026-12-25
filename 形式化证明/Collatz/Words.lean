import Collatz.Congruence

-- References [bernstein1996 rozier2018] in references/references.bib
-- Background on parity coding. Here positive valuation words fix an odd residue class.

/-! 正指数词的存在性及其唯一的奇剩余类。 -/
namespace Collatz

private theorem mod3_power (j : Nat) : 2^j % 3 ≠ 0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

/-- 在同一剩余类内平移零、一或两个周期即可满足模 3 条件。 -/
private theorem mod3_choice (u v : Nat) (hv : v%3 ≠ 0) :
    ∃ i, (u+i*v)%3 = 1 := by
  by_cases h : u%3 = 1
  · exact ⟨0, by simp [h]⟩
  by_cases h' : (u+v)%3 = 1
  · exact ⟨1, by simpa using h'⟩
  exact ⟨2,by omega⟩

private theorem lift_word {d y : Nat} (hd : 0 < d) (ho : y%2 = 1)
    (he : 2^d*y % 3 = 1) : ∃ x, x%2 = 1 ∧ s x = d ∧ S x = y := by
  let x := 2^d*y / 3
  have hx : 3*x+1 = 2^d*y := by unfold x; omega
  have h2 : 2 ∣ 2^d := Nat.pow_dvd_pow 2 (show 1 ≤ d from hd)
  have hdvd := Nat.dvd_mul_right_of_dvd h2 y
  exact ⟨x, by omega, by rw [s, hx, v2_pow_mul _ ho], by rw [S,hx,part_pow _ ho]⟩

theorem word_exists (ds : List Nat) (hp : ∀ d ∈ ds, 0 < d) :
    ∃ x, Follows ds x := by
  induction ds with
  | nil => exact ⟨1,rfl⟩
  | cons d ds ih =>
    have hd := hp d (by simp)
    obtain ⟨y,hy⟩ := ih (fun e he => hp e (by simp [he]))
    let p := 2^(ds.sum+1)
    have hv : (2^d*p)%3 ≠ 0 := by unfold p; rw [← Nat.pow_add]; exact mod3_power _
    obtain ⟨i,hi⟩ := mod3_choice (2^d*y) (2^d*p) hv
    let y' := y+i*p
    have hy' : Follows ds y' := (follows_iff_mod hy _).mpr (Nat.add_mul_mod_self_right _ _ _)
    have he : (2^d*y')%3 = 1 := by
      unfold y'
      rw [Nat.mul_add, Nat.mul_left_comm (2^d) i]
      exact hi
    obtain ⟨x,ho,hs,hx⟩ := lift_word hd hy'.odd he
    exact ⟨x,ho,hs,by rw [hx]; exact hy'⟩

/-- 指数全正的每个有限词精确指定模 2^(sum+1) 的一个奇类。 -/
theorem word_class (ds : List Nat) (hp : ∀ d ∈ ds, 0 < d) :
    ∃ r, r < 2^(ds.sum+1) ∧ r%2 = 1 ∧
      ∀ n, Follows ds n ↔ n % 2^(ds.sum+1) = r := by
  obtain ⟨x,hx⟩ := word_exists ds hp
  have h2 : 2 ∣ 2^(ds.sum+1) := Nat.pow_dvd_pow 2 (show 1 ≤ ds.sum+1 by omega)
  exact ⟨_,Nat.mod_lt x (Nat.pow_pos (by decide)),(Nat.mod_mod_of_dvd x h2).trans hx.odd,
    follows_iff_mod hx⟩

theorem word_unique {ds : List Nat} {x y : Nat} (hx : Follows ds x) (hy : Follows ds y)
    (lx : x < 2^(ds.sum+1)) (ly : y < 2^(ds.sum+1)) : x = y := by
  have he := (follows_iff_mod hy x).mp hx
  rwa [Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly] at he

end Collatz
