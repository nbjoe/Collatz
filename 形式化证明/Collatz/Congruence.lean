import Collatz.Signature

/-! 保留有限个二进制低位时，奇数迭代如何消耗精度。 -/
namespace Collatz

theorem mod_iff_sub {x y d : Nat} (hxy : x ≤ y) :
    x % d = y % d ↔ d ∣ y-x := by
  constructor
  · intro h
    obtain ⟨a,b,he⟩ := Nat.mod_eq_mod_iff.mp h
    have := Nat.dvd_sub (Nat.dvd_mul_left d a) (Nat.dvd_mul_left d b)
    rwa [show a*d-b*d = y-x by omega] at this
  · rintro ⟨q,hq⟩
    have he : y = x + d*q := by omega
    rw [he, Nat.add_mul_mod_self_left]

theorem mod_shrink {x y p q : Nat} (h : x % p = y % p) (hd : q ∣ p) :
    x % q = y % q := by
  rw [← Nat.mod_mod_of_dvd x hd, h, Nat.mod_mod_of_dvd _ hd]

private theorem affine_mod_lt {x y : Nat} (h : x < y) (r : Nat) :
    (3*x+1) % 2^r = (3*y+1) % 2^r ↔ x % 2^r = y % 2^r := by
  rw [mod_iff_sub (by omega), mod_iff_sub (by omega),
      show 3*y+1-(3*x+1) = 3*(y-x) by omega, pow_dvd_iff (by omega),
      v2_mul_odd (by omega) (by decide), pow_dvd_iff (by omega)]

theorem affine_mod (x y r : Nat) :
    (3*x+1) % 2^r = (3*y+1) % 2^r ↔ x % 2^r = y % 2^r := by
  by_cases h : x < y
  · exact affine_mod_lt h r
  by_cases he : x = y
  · simp [he]
  rw [eq_comm, affine_mod_lt (show y < x by omega), eq_comm]

theorem s_of_mod {x y r : Nat} (h : x % 2^r = y % 2^r) (hs : s x < r) :
    s y = s x := by
  have he := (affine_mod x y r).mpr h
  have ha (j : Nat) (hj : j ≤ r) : j ≤ s x ↔ j ≤ s y := by
    have hh := mod_shrink he (Nat.pow_dvd_pow 2 hj)
    unfold s
    rw [← pow_dvd_iff (by omega), ← pow_dvd_iff (by omega),
        Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hh]
  have := ha (s x) (by omega)
  have := ha (s x+1) hs
  omega

/-- 已知两点第一步的除二次数相同时，余下的 r 位同余恰好等价。 -/
theorem S_mod {x y : Nat} (h : s x = s y) (r : Nat) :
    S x % 2^r = S y % 2^r ↔ x % 2^(s x+r) = y % 2^(s x+r) := by
  rw [← affine_mod x y, S_eq x, S_eq y, ← h, Nat.pow_add,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  exact ⟨congrArg (fun z => 2^s x*z),Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide))⟩

/-- 正奇数 n 恰按顺序实现指定的有限除二指数序列。 -/
def Follows : List Nat → Nat → Prop
  | [], n => n%2 = 1
  | d::ds, n => n%2 = 1 ∧ s n = d ∧ Follows ds (S n)

theorem Follows.odd {ds : List Nat} {x : Nat} (h : Follows ds x) : x%2 = 1 := by
  cases ds with
  | nil => exact h
  | cons => exact h.1

theorem follows_iff_mod {ds : List Nat} {x : Nat} (h : Follows ds x) (y : Nat) :
    Follows ds y ↔ y % 2^(ds.sum+1) = x % 2^(ds.sum+1) := by
  induction ds generalizing x y with
  | nil => simp [Follows,h.odd]
  | cons d ds ih =>
    obtain ⟨ho,hs,ht⟩ := h
    rw [List.sum_cons, Nat.add_assoc, ← hs]
    constructor
    · rintro ⟨_,hy,hty⟩
      have hem : s x = s y := hy.symm
      exact ((S_mod hem _).mp ((ih ht _).mp hty).symm).symm
    · intro he
      have hem : s x = s y := (s_of_mod he.symm (by omega)).symm
      have hd : 2 ∣ 2^(s x+(ds.sum+1)) := Nat.pow_dvd_pow 2 (show 1 ≤ _ by omega)
      exact ⟨(mod_shrink he hd).trans ho, hem.symm,
        (ih ht _).mpr ((S_mod hem _).mpr he.symm).symm⟩

end Collatz
