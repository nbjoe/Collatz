import Collatz.OddMod

-- References [tao2022 bernstein1996] in references/references.bib
-- Affine and parity background. No claim that every escaping orbit triggers this obstruction.

/-! 两个起点共享右侧指数词，同时模奇数 m 同余时，间距获得因子 m。 -/
namespace Collatz.OddMod

private theorem cancel_eq {m a b : Nat} (hm : m%2=1) (q : Nat)
    (h : (2^q*a)%m = (2^q*b)%m) : a%m=b%m := by
  rcases Nat.le_total a b with hl | hl
  · rw [mod_iff_sub hl,← cancel_pow hm q,Nat.mul_sub]
    exact (mod_iff_sub (Nat.mul_le_mul_left _ hl)).mp h
  · rw [eq_comm,mod_iff_sub hl,← cancel_pow hm q,Nat.mul_sub]
    exact (mod_iff_sub (Nat.mul_le_mul_left _ hl)).mp h.symm

/-- 与覆盖不同，模 m 恒等要求斜率为 1 且常数项为 0。 -/
theorem return_iff {m : Nat} {u : List Nat} (hm : m%2=1) (hp : ∀ d ∈ u, 0 < d) :
    (∀ x, Follows u x → (run S u.length x)%m = x%m) ↔
      3^u.length%m = 2^u.sum%m ∧ m ∣ offset u := by
  constructor
  · intro h
    have aux (r : Nat) : (3^u.length*r + offset u)%m = (2^u.sum*r)%m := by
      obtain ⟨x,hx,hr⟩ := free_input hm u hp r
      have ht : (3^u.length*r)%m=(3^u.length*x)%m := by rw [Nat.mul_mod,← hr,← Nat.mul_mod]
      rw [Nat.add_mod_eq_add_mod_right _ ht,← hx.affine,Nat.mul_mod,h x hx,hr,← Nat.mul_mod]
    have hz := aux 0
    simp only [Nat.mul_zero, Nat.zero_add, Nat.zero_mod] at hz
    have he := aux 1
    rw [Nat.mul_one,Nat.mul_one,Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod] at he
    exact ⟨he,Nat.dvd_of_mod_eq_zero hz⟩
  · rintro ⟨ha,hb⟩ x hx
    apply cancel_eq hm u.sum
    rw [hx.affine,Nat.add_mod,Nat.dvd_iff_mod_eq_zero.mp hb,Nat.add_zero,Nat.mod_mod,
        Nat.mul_mod,ha,← Nat.mul_mod]

theorem joint_spacing {m x y : Nat} {u : List Nat} (hm : m%2=1)
    (hx : Follows u x) (hy : Follows u y) (hlt : x < y) (he : y%m=x%m) :
    m*2^(u.sum+1) ≤ y-x := by
  have hl := Nat.le_of_lt hlt
  obtain ⟨k,hk⟩ := (mod_iff_sub hl).mp ((follows_iff_mod hy x).mp hx)
  have hd := (mod_iff_sub hl).mp he.symm
  rw [hk,cancel_pow hm] at hd
  apply Nat.le_of_dvd (by omega)
  rw [hk,Nat.mul_comm m]
  exact Nat.mul_dvd_mul (Nat.dvd_refl _) hd

/-- 距离下界直接代入精确仿射公式，避免用 2^t 高估扩张率。 -/
theorem precise_bound {x L : Nat} {u : List Nat} (hx : Follows u x)
    (hl : L ≤ run S u.length x - x) (hg : 2^u.sum < 3^u.length) :
    2^u.sum*L ≤ (3^u.length-2^u.sum)*x + offset u := by
  have h := Nat.mul_le_mul_left (2^u.sum) hl
  have ht := Nat.mul_le_mul_right x (Nat.le_of_lt hg)
  rw [Nat.mul_sub,hx.affine] at h
  rw [Nat.sub_mul]
  omega

theorem repeated {m x : Nat} {u : List Nat} (hm : m%2=1)
    (h : Follows (u++u) x) (hg : 2^u.sum < 3^u.length)
    (ha : 3^u.length%m = 2^u.sum%m) (hb : m ∣ offset u) :
    2^u.sum*(m*2^(u.sum+1)) ≤ (3^u.length-2^u.sum)*x + offset u := by
  have hx := follows_prefix h
  have hy := follows_suffix h
  have ho := hx.odd
  have hh := Nat.mul_lt_mul_of_pos_right hg (show 0 < x by omega)
  have hl : x < run S u.length x :=
    Nat.lt_of_mul_lt_mul_left (by rw [hx.affine]; omega)
  have hp : ∀ d ∈ u, 0 < d := by
    have e := word_pos ho u.length
    rwa [hx.eq_word] at e
  have he := (return_iff hm hp).mpr ⟨ha,hb⟩ _ hx
  exact precise_bound hx (joint_spacing hm hx hy hl he) hg

open FalsePath

private theorem concat {u v : List Nat} {x : Nat}
    (h : Follows u x) (g : Follows v (run S u.length x)) : Follows (u++v) x := by
  induction u generalizing x with
  | nil => exact g
  | cons d u ih => exact ⟨h.1,h.2.1,ih h.2.2 g⟩

theorem return_five (n : Nat) (hn : 2 ≤ n) {x : Nat} (hx : Follows (W n) x) :
    run S (W n).length x % 5 = x%5 := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases h : n=1
    · subst n
      exact (return_iff (by decide : 5%2=1) (pos 2)).mpr (by decide +kernel) _ hx
    have hh : 2 ≤ n := by omega
    rw [W] at hx ⊢
    have h12 := follows_prefix hx
    have h1 := ih hh (follows_prefix h12)
    have h2 := ih hh (follows_suffix h12)
    have h3 := (return_iff (by decide : 5%2=1)
      (show ∀ d ∈ [1,1], 0 < d by decide)).mpr (by decide) _ (follows_suffix hx)
    rw [List.length_append,run_add,h3,List.length_append,run_add,h2,h1]

/-- W(n+1) 的两份 W(n) 后面都有一个 1，右侧多共享一位。 -/
theorem W_gap {n x : Nat} (hn : 2 ≤ n) (h : Follows (W (n+1)) x) :
    10*2^((W n).sum+1) ≤ run S (W n).length x - x := by
  rw [W] at h
  have h12 := follows_prefix h
  have hx := follows_prefix h12
  have hy := follows_suffix h12
  have htail := follows_suffix h
  rw [List.length_append,run_add] at htail
  have hfirst : Follows [1] (run S (W n).length x) := by
    obtain ⟨v,hv⟩ := nested 0 n (by omega)
    have he : W n = [1] ++ (2::v) := hv
    generalize run S (W n).length x = y at hy ⊢
    rw [he] at hy
    exact follows_prefix hy
  have hlast : Follows [1] (run S (W n).length (run S (W n).length x)) :=
    follows_prefix (H := [1]) htail
  have hl := (stats n).1
  have ht := every_prefix_grows hx (W n).length (by omega) (Nat.le_refl _)
  have hs := joint_spacing (by decide : 5%2=1) (concat hx hfirst) (concat hy hlast)
    ht (return_five n hn hx)
  rw [List.sum_append,show ([1] : List Nat).sum = 1 by decide,Nat.pow_succ] at hs
  omega

theorem W_precise {n x : Nat} (hn : 2 ≤ n) (h : Follows (W (n+1)) x) :
    2^(W n).sum * (10*2^((W n).sum+1)) ≤
      (3^(W n).length-2^(W n).sum)*x + offset (W n) := by
  have hs := W_gap hn h
  rw [W] at h
  exact precise_bound (follows_prefix (follows_prefix h)) hs
    ((expands n).full (by have := (stats n).1; omega))

theorem W_minimum {n x : Nat} (hn : 2 ≤ n) (h : Follows (W (n+1)) x) :
    10*2^(2^n+1) ≤ x := by
  have hs := W_gap hn h
  have ht := orbit_double_bound h.odd (W n).length
  rw [(stats n).2,Nat.add_assoc,Nat.pow_add,Nat.mul_left_comm] at hs
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hs
    (Nat.le_trans (Nat.sub_le _ _) ht)) (Nat.pow_pos (by decide))

/-- 加一后，单步上界是 3/2。 -/
theorem orbit_bound {x : Nat} (ho : x%2=1) (t : Nat) :
    2^t*(run S t x+1) ≤ 3^t*(x+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hr := run_odd ho t
    have hs : 1 ≤ s (run S t x) :=
      (pow_dvd_iff (n:=3*run S t x+1) (a:=1) (by omega)).mp (by simp; omega)
    have he : 2*S (run S t x) ≤ 3*run S t x+1 := S_le_of_s hs
    rw [Nat.pow_succ,Nat.pow_succ,run_last,Nat.mul_assoc,Nat.mul_comm (3^t),Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left (2^t)
      (show 2*(S (run S t x)+1) ≤ 3*(run S t x+1) by omega))
      (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ ih)

/-- 两段可以交叠，也无需扩张。在时刻 i < j 命中同一指数词，若两个
状态不同，则给出全轨道起点的下界。m=1 时不需要任何奇模假设。 -/
theorem separated {x i j m : Nat} {u : List Nat} (ho : x%2=1)
    (hij : i < j) (hi : Follows u (run S i x)) (hj : Follows u (run S j x))
    (hne : run S i x ≠ run S j x) (hm : m%2=1) (he : run S i x%m=run S j x%m) :
    2^j*(m*2^(u.sum+1)) < 3^j*(x+1) := by
  have bound (r : Nat) (hr : r ≤ j) : 2^j*(run S r x+1) ≤ 3^j*(x+1) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm (2^r),Nat.mul_comm (3^r),
      Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) d) (orbit_bound ho r)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hs := joint_spacing hm hi hj h he.symm
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega)
      (Nat.pow_pos (by decide))) (bound j (by omega))
  · have hs := joint_spacing hm hj hi h he
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega)
      (Nat.pow_pos (by decide))) (bound i (by omega))

/-- 小算例对照。第一个数来自间距，第二个数使用完整指数词求精确最小值。 -/
theorem W3_bound {x : Nat} (h : Follows (W 3) x) : 304011 ≤ x := by
  have hh := W_precise (n:=2) (by decide) h
  change 1374389534720 ≤ 4520825*x + 9946205 at hh
  omega

theorem W3_least : Follows (W 3) 113898163451 ∧
    ∀ x, Follows (W 3) x → 113898163451 ≤ x := by
  have ht := (affine_iff (x:=113898163451) (y:=85312865182931)
    (pos 3) (by decide)).mp (by decide +kernel)
  refine ⟨ht.1,fun x hx => ?_⟩
  have he := (follows_iff_mod ht.1 x).mp hx
  have hl : 113898163451 < 2^((W 3).sum+1) := by decide +kernel
  rw [Nat.mod_eq_of_lt hl] at he
  exact he ▸ Nat.mod_le x (2^((W 3).sum+1))

end Collatz.OddMod
