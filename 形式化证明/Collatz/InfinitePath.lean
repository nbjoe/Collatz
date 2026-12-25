import Collatz.Residues

-- References [bernstein1996 rozier2018] in references/references.bib
-- Compatible residues encode a 2-adic path. This file asks for an ordinary positive integer start.

/-! 有限指数词的相容族。用二次幂的剩余类直接描述其二进极限。
    不需要选取实数或调用拓扑库。 -/
namespace Collatz

structure Tower where
  seq : Nat → List Nat
  pos : ∀ n, ∀ d ∈ seq n, 0 < d
  nested : ∀ i j, i ≤ j → ∃ tail, seq j = seq i ++ tail
  grows : ∀ i, i ≤ (seq i).sum

namespace Tower
variable (w : Tower)

def size (i : Nat) := 2^((w.seq i).sum+1)

noncomputable def rep (i : Nat) : Nat := Classical.choose (word_class _ (w.pos i))

theorem spec (i : Nat) :
    w.rep i < w.size i ∧ w.rep i % 2 = 1 ∧
    ∀ n, Follows (w.seq i) n ↔ n % w.size i = w.rep i :=
  Classical.choose_spec (word_class _ (w.pos i))

theorem rep_follows (i : Nat) : Follows (w.seq i) (w.rep i) :=
  ((w.spec i).2.2 _).mpr (Nat.mod_eq_of_lt (w.spec i).1)

theorem size_gt (i : Nat) : i < w.size i :=
  Nat.lt_of_le_of_lt (Nat.le_succ_of_le (w.grows i)) Nat.lt_two_pow_self

/-- 二进相容性。各层的最小非负代表可向下投影。 -/
theorem compatible {i j : Nat} (h : i ≤ j) : w.rep j % w.size i = w.rep i := by
  obtain ⟨tail,he⟩ := w.nested i j h
  have hj := w.rep_follows j
  rw [he] at hj
  exact ((w.spec i).2.2 _).mp (follows_prefix hj)

theorem mono {i j : Nat} (h : i ≤ j) : w.rep i ≤ w.rep j := by
  rw [← w.compatible h]
  exact Nat.mod_le _ _

def RealizedBy (x : Nat) : Prop := ∀ i, Follows (w.seq i) x

/-- 给定普通整数 x，能实现所有层当且仅当代表元从某层起恒为 x。 -/
theorem realized_iff (x : Nat) :
    w.RealizedBy x ↔ ∃ N, ∀ j, N ≤ j → w.rep j = x := by
  constructor
  · intro h
    refine ⟨x,fun j hj => ?_⟩
    exact (((w.spec j).2.2 _).mp (h j)).symm.trans
      (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hj (w.size_gt j)))
  · rintro ⟨N,h⟩ i
    obtain ⟨tail,he⟩ := w.nested i (max i N) (Nat.le_max_left _ _)
    have hh := w.rep_follows (max i N)
    rw [he,h _ (Nat.le_max_right _ _)] at hh
    exact follows_prefix hh

/-- 全部前缀都有有限起点。要由同一个自然数实现，最小代表还必须一致有界。 -/
theorem bounded_iff :
    (∃ M, ∀ i, w.rep i ≤ M) ↔ ∃ x, w.RealizedBy x := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨w.rep M,(w.realized_iff _).mpr ⟨M,?_⟩⟩
    intro j hj
    have hs := Nat.lt_of_le_of_lt (h j) (w.size_gt M)
    exact (Nat.mod_eq_of_lt hs).symm.trans (w.compatible hj)
  · rintro ⟨x,h⟩
    exact ⟨x,fun i => (((w.spec i).2.2 _).mp (h i)) ▸ Nat.mod_le x (w.size i)⟩

theorem unique {x y : Nat} (hx : w.RealizedBy x) (hy : w.RealizedBy y) : x = y := by
  obtain ⟨i,hi⟩ := (w.realized_iff x).mp hx
  obtain ⟨j,hj⟩ := (w.realized_iff y).mp hy
  exact (hi (max i j) (Nat.le_max_left _ _)).symm.trans (hj _ (Nat.le_max_right _ _))

end Tower

theorem follows_suffix {u v : List Nat} {x : Nat} (h : Follows (u++v) x) :
    Follows v (run S u.length x) := by
  induction u generalizing x with
  | nil => exact h
  | cons d ds ih => exact ih h.2.2

theorem S_double_bound {x : Nat} (ho : x%2=1) : S x ≤ 2*x := by
  have hs : 1 ≤ s x :=
    (pow_dvd_iff (n := 3*x+1) (a := 1) (by omega)).mp (by simp; omega)
  have hh : 2*S x ≤ 3*x+1 := S_le_of_s hs
  omega

theorem orbit_double_bound {x : Nat} (ho : x%2=1) (t : Nat) :
    run S t x ≤ 2^t*x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [run_last, Nat.pow_succ,Nat.mul_comm (2^t) 2,Nat.mul_assoc]
    exact Nat.le_trans (S_double_bound (run_odd ho t)) (Nat.mul_le_mul_left _ ih)

/-- 同一指数词从两个不同起点出发，起点间距至少为对应的模数。 -/
theorem word_spacing {u : List Nat} {x y : Nat}
    (hx : Follows u x) (hy : Follows u y) (hlt : x < y) :
    2^(u.sum+1) ≤ y-x := by
  have he := (follows_iff_mod hy x).mp hx
  exact Nat.le_of_dvd (by omega) ((mod_iff_sub (Nat.le_of_lt hlt)).mp he)

/-- 两次连续重复同一扩张词 u 时，低位相同迫使原起点足够大。 -/
theorem repeat_obstruction {u : List Nat} {x : Nat}
    (h : Follows (u++u) x) (hg : 2^u.sum < 3^u.length) :
    2^(u.sum+1) ≤ (2^u.length-1)*x := by
  have hx := follows_prefix h
  have hy := follows_suffix h
  have hp := hx.odd
  have hh := Nat.mul_lt_mul_of_pos_right hg (show 0 < x by omega)
  have hl : x < run S u.length x :=
    Nat.lt_of_mul_lt_mul_left (by rw [hx.affine]; omega)
  have hs := word_spacing hx hy hl
  have ht := orbit_double_bound hp u.length
  rw [Nat.sub_mul,Nat.one_mul]
  omega

end Collatz
