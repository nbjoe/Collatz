import Collatz.LongGrowth
import Collatz.LowBits

-- References [fu2026] in references/references.bib
-- Context for phase decompositions only. The claim is deterministic for the observations specified here.

/-! 任意长的共同呼吸记录与任意多位的共同低位仍允许下一方向相反。
    下标从 0 起，共同的 m 次完整呼吸之后再比较第 m+1 次。 -/
namespace Collatz.History

private theorem odd_lift {a : Nat} (ha : a%2 = 1) (hgt : 1 < a) (r : Nat) :
    ∃ h l, h%2 = 1 ∧ 0 < l ∧ a*h = 1 + 2^r*l := by
  induction r with
  | zero => exact ⟨1,a-1,by decide,by omega,by simp; omega⟩
  | succ r ih =>
    obtain ⟨h,l,ho,hl,he⟩ := ih
    -- 每次从奇数 a*h 的平方多取得一位。初始 h=1，之后一直保持奇数。
    have hod : a*h%2=1 := by rw [Nat.mul_mod,ha,ho]
    have hp : 0 < (1+a*h)/2 := by omega
    refine ⟨h*(a*h),l*((1+a*h)/2),by rw [Nat.mul_mod h (a*h),ho,hod],
      Nat.mul_pos hl hp,?_⟩
    rw [← Nat.mul_assoc,Nat.pow_succ,Nat.mul_right_comm (2^r) 2,
        show 2^r * (l*((1+a*h)/2)) = (2^r*l)*((1+a*h)/2) by ac_rfl,
        Nat.mul_assoc (2^r*l),Nat.mul_comm _ 2,show 2*((1+a*h)/2)=1+a*h by omega]
    rw [he]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

private theorem current_formula {m q : Nat} (h : 0 < q) :
    27 * run Bhat m (seed m q) + 55 + 80 = 16 * (27 * 9^m * q) := by
  have he := seed_formula (m := m) (i := m) h (by omega)
  rw [Nat.sub_self] at he
  rw [show 9^m * 2^(3*0+4) * q = 16*(9^m*q) by change 9^m*16*q = _; ac_rfl] at he
  rw [Nat.mul_assoc 27]; omega

/-- 设 a=27·9^m，q=h(5+2^(j+1)d)，则 W+1=2^j(d+2^j l (5+2^(j+1)d))。 -/
private theorem crossing {m j h l : Nat} (ha : 27*9^m*h = 1+2^(2*j+1)*l)
    (hh : 0 < h) (d : Nat) :
    27 * run Bhat m (seed m (h*(5+2^(j+1)*d))) + 55 =
      32 * (2^j * (d + 2^j * (l*(5+2^(j+1)*d)))) := by
  have he := current_formula (m := m) (q := h*(5+2^(j+1)*d)) (Nat.mul_pos hh (by omega))
  rw [← Nat.mul_assoc (27*9^m) h,ha,show 2*j+1=j+(j+1) by omega,
      Nat.pow_add 2 j (j+1),Nat.pow_succ 2 j,Nat.add_mul,Nat.one_mul] at he
  rw [Nat.mul_add 16,Nat.mul_add 16 5] at he
  rw [Nat.mul_add (2^j) d,Nat.mul_add 32]
  have h1 : 16*(2^j*2*d) = 32*(2^j*d) := by
    change _ = 16*2*(2^j*d); ac_rfl
  have h2 (z : Nat) : 16*(2^j*(2^j*2)*l*z) = 32*(2^j*(2^j*(l*z))) := by
    change _ = 16*2*(2^j*(2^j*(l*z))); ac_rfl
  rw [h1,h2] at he
  rw [Nat.pow_succ 2 j]
  omega

private theorem up_branch {j t z : Nat} (hj : 3 ≤ j) (hz : 0 < z)
    (he : 27*t+55 = 32*(2^j*(1+2^j*z))) :
    B t = some (Bhat t) ∧ t < Bhat t ∧ k (Bhat t) = j-1 := by
  let w := 2^j*(1+2^j*z)-1
  have hp := Nat.pow_pos (n := j) (by decide : 0 < 2)
  have hpos := Nat.mul_pos hp hz
  have hw : w+1 = 2^j*(1+2^j*z) :=
    Nat.sub_add_cancel (Nat.mul_pos hp (by omega))
  have h2 : 2 ∣ 2^j := Nat.pow_dvd_pow 2 (show 1 ≤ j by omega)
  have := Nat.dvd_mul_right_of_dvd h2 z
  obtain ⟨hk,hu⟩ := tail_factor hw (by omega)
  have hm := two_le_k (n := w) |>.mp (by omega)
  have hd : D w := (split_iff (by omega) (by omega)).mpr
    ⟨by omega,⟨z,by rw [hk,hu]; omega⟩⟩
  rw [← hw] at he
  obtain ⟨_,_,hb,hg⟩ := via_W_up he hd (by omega)
  have he' := (via_W he hd.2.1).2.2
  rw [(endpoint_high hd (by omega)).2.2] at he'
  exact ⟨hb,hg,by rw [he',k_step (by omega),hk]⟩

private theorem down_branch {j t z : Nat} (hj : 3 ≤ j)
    (he : 27*t+55 = 32*(2^j*(3+2^j*z))) :
    B t = some (Bhat t) ∧ Bhat t < t ∧ k (Bhat t) = j := by
  let w := 2^j*(3+2^j*z)-1
  have hp := Nat.pow_pos (n := j) (by decide : 0 < 2)
  have hw : w+1 = 2^j*(3+2^j*z) :=
    Nat.sub_add_cancel (Nat.mul_pos hp (by omega))
  have h4 : 4 ∣ 2^j := Nat.pow_dvd_pow 2 (show 2 ≤ j by omega)
  have := Nat.dvd_mul_right_of_dvd h4 z
  obtain ⟨hk,hu⟩ := tail_factor hw (by omega)
  have hm := two_le_k (n := w) |>.mp (by omega)
  have hg : g w = 1 := g_one.mpr (by omega)
  have ha : A w := ⟨by omega,by omega,by omega⟩
  rw [← hw] at he
  obtain ⟨_,_,hb,hl⟩ := via_W_down he ha
  have he' := (via_W he ha.2.1).2.2
  rw [endpoint_stop (.inr ha)] at he'
  exact ⟨hb,hl,by rw [he',hk]⟩

/-- 共同的 m 段均为 (k,g,R,a,b,c)=(2,1,1,1,1,2)，各起点及当前点的
    低 j+6 位相同，下一次都完整返回，方向相反且终点尾长不同。 -/
theorem shared_history (m j : Nat) (hj : 3 ≤ j) :
    ∃ x y, Streak m x ∧ Streak m y ∧
      (∀ i, i ≤ m → run Bhat i x % 2^(j+6) = run Bhat i y % 2^(j+6)) ∧
      (let t := run Bhat m x
       B t = some (Bhat t) ∧ t < Bhat t ∧ k (Bhat t) = j-1) ∧
      (let t := run Bhat m y
       B t = some (Bhat t) ∧ Bhat t < t ∧ k (Bhat t) = j) := by
  have ho : (27 * 9^m)%2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, show 9%2 = 1 by decide, Nat.one_pow]
  have hp := Nat.pow_pos (n := m) (by decide : 0 < 9)
  obtain ⟨h,l,hh,hl,he⟩ := odd_lift ho (by omega) (2*j+1)
  have hpos : 0 < h := by omega
  let q := fun d : Nat => h*(5+2^(j+1)*d)
  have hq (d : Nat) : 0 < q d := Nat.mul_pos hpos (by omega)
  refine ⟨seed m (q 1),seed m (q 3),seed_streak _ (hq 1),seed_streak _ (hq 3),?_,
          up_branch hj (Nat.mul_pos hl (by omega)) (crossing he hpos 1),
          down_branch hj (crossing he hpos 3)⟩
  intro i hi
  have hd : q 3 = q 1 + 2^(j+2)*h := by
    unfold q
    rw [show 5+2^(j+1)*3=5+2^(j+1)*1+2^(j+1)*2 by omega,Nat.mul_add h _ (2^(j+1)*2),
      Nat.pow_succ 2 (j+1), Nat.mul_comm h (2^(j+1)*2)]
  have hmul : 2^(j+6) ∣ 9^i * 2^(3*(m-i)+4) * (2^(j+2)*h) := by
    refine ⟨9^i * 2^(3*(m-i)) * h,?_⟩
    rw [Nat.pow_add 2 (3*(m-i)),show j+6=4+(j+2) by omega,Nat.pow_add 2 4]
    ac_rfl
  have hk : (run Bhat i (seed m (q 1))+5)%2^(j+6) =
      (run Bhat i (seed m (q 3))+5)%2^(j+6) := by
    rw [seed_formula (hq 1) hi,seed_formula (hq 3) hi,hd,Nat.mul_add]
    obtain ⟨z,hz⟩ := hmul
    rw [hz,Nat.add_mul_mod_self_left]
  obtain ⟨u,v,hv⟩ := Nat.mod_eq_mod_iff.mp hk
  exact Nat.mod_eq_mod_iff.mpr ⟨u,v,by omega⟩

theorem observed {m x i : Nat} (h : Streak m x) (hi : i ≤ m) :
    let z := run Bhat i x
    k z = 2 ∧ g z = 1 ∧ R z = 1 ∧ a z = 1 ∧
      (i < m → b (splitPoint z) = 1 ∧ c (splitPoint z) = 2 ∧ B z = some (Bhat z)) := by
  have ht := h.suffix hi
  have hl := ht.low
  obtain ⟨ha,hs,_,hk,_⟩ := hl.step
  refine ⟨hl.1,hl.2,by rw [R,hs,hk],ha,?_⟩
  intro hj
  rw [show m-i = (m-i-1)+1 by omega] at ht
  exact ⟨ht.2.2.1,ht.2.2.2.1,ht.step.1⟩

end Collatz.History
