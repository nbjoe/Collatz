import Collatz.Signature

/-! 任意多位相同的低位都不足以逐点判断呼吸方向。构造的两个呼吸都完整。 -/
namespace Collatz

theorem tail_factor {w j v : Nat} (he : w+1 = 2^j*v) (ho : v%2 = 1) :
    k w = j ∧ u w = v := by
  have hk : k w = j := by rw [k,he,v2_pow_mul _ ho]
  have hd := decomp w
  rw [hk] at hd
  exact ⟨hk, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) (hd.symm.trans he)⟩

/-- 当 W 为奇数且 27t+55=32(W+1) 时，t→S(t)→Y→W。
    前两次可拆转移的除二次数都是 2。 -/
theorem via_W {t w : Nat} (he : 27*t+55 = 32*(w+1)) (ho : w%2 = 1) :
    Low t ∧ R t = 1 ∧ Bhat t = endpoint w := by
  have hl : Low t := low_iff.mpr (by omega)
  obtain ⟨_,hx,_,hk,_,hy,hout⟩ := hl.step
  have h4 : 3*S (S t)+1 = 2^2*w := by omega
  have hk' : k (S (S t)) = 1 := k_one.mpr (by omega)
  have hd := k_one_D (n := S (S t)) (by omega) hk'
  have hw : S (S (S t)) = w := by rw [S,h4,part_pow _ ho]
  exact ⟨hl, by rw [R,hx,hk], by rw [hout,(endpoint_one hd hk').2.2,hw]⟩

theorem via_W_down {t w : Nat} (he : 27*t+55 = 32*(w+1)) (h : A w) :
    Low t ∧ R t = 1 ∧ B t = some (Bhat t) ∧ Bhat t < t := by
  obtain ⟨hl,hr,hout⟩ := via_W he h.2.1
  rw [endpoint_stop (.inr h)] at hout
  have := low_iff.mp hl
  exact ⟨hl,hr,by simp [B,hl.in_A,hout,h],by omega⟩

theorem via_W_up {t w : Nat} (he : 27*t+55 = 32*(w+1)) (h : D w) (hk : 3 ≤ k w) :
    Low t ∧ R t = 1 ∧ B t = some (Bhat t) ∧ t < Bhat t := by
  obtain ⟨hl,hr,hout⟩ := via_W he h.2.1
  rw [(endpoint_high h hk).2.2] at hout
  have := up_eq (n := w) (by omega)
  exact ⟨hl,hr,by simp [B,hl.in_A,hout,D_high h hk],by omega⟩

private theorem down_W {j w : Nat} (hj : 3 ≤ j) (he : w+1 = 2^j*55) : A w := by
  obtain ⟨hk,hu⟩ := tail_factor he (by decide)
  have hg : g w = 1 := g_one.mpr (by rw [hu])
  have hm := two_le_k (n := w) |>.mp (by omega)
  exact ⟨by omega,by omega,by omega⟩

private theorem up_W {j w : Nat} (hj : 3 ≤ j) (he : w+1 = 2^j * (1+27*2^j)) :
    D w ∧ 3 ≤ k w := by
  have h2 : 2 ∣ 2^j := Nat.pow_dvd_pow 2 (show 1 ≤ j by omega)
  have hp := Nat.pow_pos (n := j) (by decide : 0 < 2)
  obtain ⟨hk,hu⟩ := tail_factor he (by omega)
  have hm := two_le_k (n := w) |>.mp (by omega)
  have hv : 2^j ∣ u w - 1 := ⟨27, by rw [hu, Nat.mul_comm (2^j)]; omega⟩
  exact ⟨(split_iff (by omega) (by omega)).mpr ⟨by omega, by rw [hk]; exact hv⟩, by omega⟩

/-- 选 j=18m+13，则 32·2^j ≡ 1 (mod 27)。 -/
private theorem period27 (m : Nat) : 32*2^(18*m+13) % 27 = 1 := by
  have he : 32*2^(18*m+13) = (2^18)^(m+1) := by
    change 2^5 * _ = _
    rw [← Nat.pow_add, ← Nat.pow_mul, show 5+(18*m+13) = 18*(m+1) by omega]
  rw [he, Nat.pow_mod, show 2^18%27 = 1 by decide, Nat.one_pow]

private theorem pair_arithmetic {P r : Nat} (hp : 8 ≤ P) (hr : 32*P = 27*r+1) :
    27*(55*r + 32*P*(P-2)) + 55 = 32*(P * (1+27*P)) := by
  have hh : 32*P*(P-2) + 32*P*2 = 32*P*P := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  rw [Nat.mul_add P 1, Nat.mul_one, Nat.mul_add 32 P]
  have hmul : 32*(P*(27*P)) = 27*(32*P*P) := by ac_rfl
  rw [hmul]
  omega

/-- 让 t 的低 m+3 位一致，等价于 (t-3)/8 的低 m 位一致。 -/
theorem same_bits_opposite (m : Nat) :
    ∃ x y, Low x ∧ Low y ∧ R x = 1 ∧ R y = 1 ∧ x % 2^(m+3) = y % 2^(m+3) ∧
      B x = some (Bhat x) ∧ B y = some (Bhat y) ∧ Bhat x < x ∧ y < Bhat y := by
  let j := 18*m+13
  let P := 2^j
  have hj : 3 ≤ j := by unfold j; omega
  have hp : 8 ≤ P := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  let r := 32*P / 27
  have hr : 32*P = 27*r+1 := by
    have hh : 32*P%27 = 1 := period27 m
    unfold r
    omega
  let x := 55*r
  let y := 55*r + 32*P*(P-2)
  let w := P*55-1
  let w' := P*(1+27*P)-1
  have hw : w+1 = P*55 := Nat.sub_add_cancel (by omega)
  have hw' : w'+1 = P*(1+27*P) :=
    Nat.sub_add_cancel (Nat.le_trans (by omega : 1 ≤ P) (Nat.le_mul_of_pos_right _ (by omega)))
  have he : 27*x+55 = 32*(w+1) := by unfold x; omega
  have he' : 27*y+55 = 32*(w'+1) := by rw [hw']; exact pair_arithmetic hp hr
  obtain ⟨hl,hR,hb,hd⟩ := via_W_down he (down_W hj hw)
  obtain ⟨hd',hk'⟩ := up_W hj hw'
  obtain ⟨hl',hR',hb',hu⟩ := via_W_up he' hd' hk'
  have hdvd : 2^(m+3) ∣ P := Nat.pow_dvd_pow 2 (by unfold j; omega)
  have hmod : y % P = x % P := by
    unfold y x
    rw [Nat.mul_comm 32 P, Nat.mul_assoc P, Nat.add_mul_mod_self_left]
  have heq := congrArg (fun z => z % 2^(m+3)) hmod.symm
  simp only [Nat.mod_mod_of_dvd _ hdvd] at heq
  exact ⟨x,y,hl,hl',hR,hR',heq,hb,hb',hd,hu⟩

/-- 任意判定规则即使还知道 k、g 和 R，也不能仅凭固定长度的低位逐点判准。 -/
theorem no_fixed_bits_rule (m : Nat) :
    ¬ ∃ f : Nat → Nat → Nat → Nat → Prop,
      ∀ n, A n → B n = some (Bhat n) →
        (f (n % 2^m) (k n) (g n) (R n) ↔ n < Bhat n) := by
  rintro ⟨f,h⟩
  obtain ⟨x,y,hx,hy,rx,ry,he,hbx,hby,hd,hu⟩ := same_bits_opposite m
  have hdvd : 2^m ∣ 2^(m+3) := Nat.pow_dvd_pow 2 (by omega)
  have hm := congrArg (fun z => z % 2^m) he
  simp only [Nat.mod_mod_of_dvd _ hdvd] at hm
  have hf := (h y hy.in_A hby).mpr hu
  have hfx := h x hx.in_A hbx
  rw [hx.1,hx.2,rx,hm] at hfx
  rw [hy.1,hy.2,ry] at hf
  have := hfx.mp hf
  omega

end Collatz
