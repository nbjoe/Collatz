import Collatz.Congruence

/-! 首次可拆尾长对第二次呼吸方向的逐点限制。 -/
namespace Collatz

theorem a_le_of_D {y j : Nat} (h : A y) (hj : D (run S j y)) : a y ≤ j := by
  apply Nat.le_of_not_lt
  intro hlt
  exact not_stop hj (.inr ((first_A h).1.during j hlt))

theorem D_residue {x r : Nat} (h : D x) (hr : r ≤ k x) : u x % 2^r = 1 % 2^r := by
  have hu := u_odd x
  have hd := (split_iff h.1 h.2.1).mp h
  exact ((mod_iff_sub (show 1 ≤ u x by omega)).mpr
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 hr) hd.2)).symm

/-- 在同一上升段内，若尾长仍至少为 3 时有一次可拆，则下一次呼吸增长。 -/
theorem second_high {x j r : Nat} (h : D x) (hj : 0 < j) (hr : 3 ≤ r)
    (he : k x = j+r) (hc : 3^j % 2^r = 1 % 2^r) : S x < Bhat (S x) := by
  have hk : 3 ≤ k x := by omega
  have ha := D_high h hk
  have hu := D_residue (r := r) h (by omega)
  have hlow : (3^j*u x) % 2^r = 1 % 2^r := by
    rw [Nat.mul_mod,hc,hu,← Nat.mul_mod,Nat.mul_one]
  have hu1 := ((split_iff h.1 h.2.1).mp h).1
  have ho := u_odd x
  have hgt := Nat.le_mul_of_pos_left (u x) (Nat.pow_pos (n := j) (by decide : 0 < 3))
  have hd : D (run S j x) := by
    have hlt : j < k x := by omega
    obtain ⟨ht,hv⟩ := ascent hlt
    have hm := two_le_k (n := run S j x) |>.mp (by omega)
    rw [split_iff (by omega) (by omega),hv,ht,show k x-j = r by omega]
    exact ⟨by omega,(mod_iff_sub (by omega)).mp hlow.symm⟩
  have he' : run S j x = run S (j-1) (S x) := by
    rw [← run_succ,show j-1+1=j by omega]
  rw [he'] at hd
  have hl := a_le_of_D ha hd
  have hy := (split_formula ha).1
  have hstep := k_step (n := x) (by omega)
  exact (high_return ha (by omega)).2.2.1

theorem pow_residue_one {d p : Nat} (hd : 3^d%p = 1%p) (m : Nat) :
    3^(d*m)%p = 1%p := by
  rw [Nat.pow_mul,Nat.pow_mod,hd,← Nat.pow_mod,Nat.one_pow]

theorem second_rise {n : Nat} (h : A n)
    (hr : (5 ≤ R n ∧ R n%2 = 1) ∨ (8 ≤ R n ∧ R n%4 = 0)) :
    Bhat n < Bhat (Bhat n) := by
  have hd := (first_A h).2.1
  unfold R at hr
  have hk : 3 ≤ k (splitPoint n) := by omega
  have he : Bhat n = S (splitPoint n) := (endpoint_high hd hk).2.2
  rw [he]
  rcases hr with hodd | hfour
  · let m := (k (splitPoint n)-3)/2
    exact second_high (j := 2*m) (r := 3) hd (by unfold m; omega) (by decide)
      (by unfold m; omega) (pow_residue_one (d := 2) (by decide) m)
  · let m := (k (splitPoint n)-4)/4
    exact second_high (j := 4*m) (r := 4) hd (by unfold m; omega) (by decide)
      (by unfold m; omega) (pow_residue_one (d := 4) (by decide) m)

theorem k_two {w : Nat} : k w = 2 ↔ w%8 = 3 := by
  constructor
  · intro h
    have hu := u_odd w
    have he := decomp w
    rw [h] at he
    omega
  · intro h
    have he : w+1 = 2^2*((w+1)/4) := by omega
    unfold k
    rw [he,v2_pow_mul _ (by omega)]

theorem endpoint_k_two {w : Nat} (hk : k w = 2) : endpoint w ≤ w := by
  have hm := k_two.mp hk
  rcases stop_or_D (n := w) (by omega) with hs | hd
  · simp [endpoint_stop hs]
  · have ⟨_,hs,hs',_⟩ := D_two hd hk
    have hb := (endpoint_two hd hk).1
    have hc : 4 ≤ c w := by rw [c,hb,cost,cost]; omega
    have := split_growth_iff hd
    omega

theorem endpoint_cap (x : Nat) (ho : x%2 = 1) : 2*endpoint x ≤ 3*x+1 :=
  (path_b ho).estimates.cap

theorem second_drop_four {x : Nat} (h : D x) (hr : k x = 4) :
    Bhat (S x) < S x := by
  have hu : u x%16 = 1 := D_residue (r := 4) h (by omega)
  have hd := decomp x
  rw [hr] at hd
  have ha := D_high h (by omega)
  obtain ⟨hk,hg,_⟩ := D_step h (by omega)
  have hk' := k_step (n := S x) (by omega)
  have hg' := (g_step (n := S x) (by omega)).1 hg
  have he := up_eq (n := x) (by omega)
  have he' := up_eq (n := S x) (by omega)
  have hb : D (S (S x)) := ⟨by omega,S_odd _,by omega⟩
  have h2 : k (S (S x)) = 2 := by omega
  have hz : Bhat (S x) = endpoint (S (S (S (S x)))) := by
    rw [Bhat,(split_after_one ha hb).2,(endpoint_two hb h2).2]
  have h64 : 64 ∣ 9*S (S x)+5 := by omega
  have h6 := (pow_dvd_iff (n := 9*S (S x)+5) (a := 6) (by omega)).mp h64
  obtain ⟨hf,hv⟩ := D_two_exact h2
  rw [hv] at h6
  have hl := Nat.mul_le_mul_right (S (S (S (S x))))
    (Nat.pow_le_pow_right (by decide : 0 < 2) h6)
  rw [← hf] at hl
  have hc := endpoint_cap _ (S_odd (S (S (S x))))
  rw [hz]
  omega

theorem skip_A {n : Nat} (h : A n) (hs : A (S n)) : Bhat n = Bhat (S n) := by
  have he := a_eq h ((first_A hs).1.cons h)
  rw [Bhat,splitPoint,he,run_succ]
  rfl

private theorem six_tail {w x y v : Nat} (hv : v%64 = 1)
    (hy : y+1 = 96*v) (hw : w+1 = 324*v) (h : D w) (hk : k w = 2)
    (hz : x = endpoint w) : x < y := by
  have he : 9*w+5 = 2^5 * ((9*w+5)/32) := by omega
  have ho : (9*w+5)/32 % 2 = 1 := by omega
  obtain ⟨hf,hc⟩ := D_two_exact hk
  have he' : v2 (9*w+5) = 5 := by rw [he,v2_pow_mul _ ho]
  rw [← hc,he'] at hf
  have hs := k_two (w := S (S w)) |>.mpr (by omega)
  have hh := endpoint_k_two hs
  rw [hz,(endpoint_two h hk).2]
  omega

theorem second_drop_six {x : Nat} (h : D x) (hr : k x = 6) :
    Bhat (S x) < S x := by
  have hu : u x%64 = 1 := D_residue (r := 6) h (by omega)
  have hd := decomp x
  rw [hr] at hd
  have ha1 := D_high h (by omega)
  obtain ⟨hk1,hg1,_⟩ := D_step h (by omega)
  have hk2 := k_step (n := S x) (by omega)
  have hu1 := u_step (n := x) (by omega)
  have hu2 := u_step (n := S x) (by omega)
  have hmod : u (S (S x))%16 = 9 := by omega
  have hlt : g (S (S x)) < 4 := by
    have hh := pow_dvd_iff (n := u (S (S x))-1) (a := 4) (by omega)
    change 16 ∣ u (S (S x))-1 ↔ 4 ≤ g (S (S x)) at hh
    omega
  have he1 := up_eq (n := x) (by omega)
  have he2 := up_eq (n := S x) (by omega)
  have ha2 : A (S (S x)) := ⟨by omega,S_odd _,by omega⟩
  have hk3 := k_step (n := S (S x)) (by omega)
  have hg2 := (g_step (n := S x) (by omega)).1 hg1
  have hg3 := (g_step (n := S (S x)) (by omega)).2 (by omega)
  have he3 := up_eq (n := S (S x)) (by omega)
  have ha3 : A (S (S (S x))) := ⟨by omega,S_odd _,by omega⟩
  have hk4 := k_step (n := S (S (S x))) (by omega)
  have hg4 := (g_step (n := S (S (S x))) (by omega)).1 hg3
  have he4 := up_eq (n := S (S (S x))) (by omega)
  have hd4 : D (S (S (S (S x)))) := ⟨by omega,S_odd _,by omega⟩
  rw [skip_A ha1 ha2,skip_A ha2 ha3,Bhat,(split_after_one ha3 hd4).2]
  exact six_tail hu (by omega) (by omega) hd4 (by omega) rfl

theorem second_drop {n : Nat} (h : A n) (hr : R n = 4 ∨ R n = 6) :
    Bhat (Bhat n) < Bhat n := by
  have hd := (first_A h).2.1
  unfold R at hr
  have hk : 3 ≤ k (splitPoint n) := by omega
  have he : Bhat n = S (splitPoint n) := (endpoint_high hd hk).2.2
  rw [he]
  rcases hr with h4 | h6
  · exact second_drop_four hd h4
  · exact second_drop_six hd h6

end Collatz
