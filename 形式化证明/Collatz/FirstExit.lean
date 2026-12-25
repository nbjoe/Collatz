import Collatz.Ascent

/-! 最短性是定义的一部分。有限搜索只有在证明上界之后才用于定义实际步数。 -/
namespace Collatz

/-- 轨道恰在第 t 步首次离开 P。 -/
structure First (P : Nat → Prop) (x t : Nat) : Prop where
  during : ∀ i, i < t → P (run S i x)
  finish : ¬ P (run S t x)

namespace First
variable {P : Nat → Prop} {x t r : Nat}

theorem zero (h : ¬ P x) : First P x 0 :=
  ⟨by intro i hi; omega, h⟩

theorem cons (h : P x) (f : First P (S x) t) : First P x (t+1) := by
  refine ⟨?_, f.finish⟩
  intro i hi
  cases i with
  | zero => exact h
  | succ i => exact f.during i (by omega)

theorem pos (h : P x) (f : First P x t) : 0 < t := by
  cases t with
  | zero => exact False.elim (f.finish h)
  | succ => omega

theorem unique (f : First P x t) (f' : First P x r) : t = r := by
  have h : ¬ t < r := fun h => f.finish (f'.during t h)
  have h' : ¬ r < t := fun h => f'.finish (f.during r h)
  omega

end First

/-- 供执行的有界搜索。上界不足时仅返回已观测步数。 -/
def seek (P : Nat → Prop) [DecidablePred P] : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, x => if P x then seek P fuel (S x) + 1 else 0

theorem seek_eq {P : Nat → Prop} [DecidablePred P] {t x fuel : Nat}
    (h : First P x t) (hb : t ≤ fuel) : seek P fuel x = t := by
  induction fuel generalizing t x with
  | zero => simp [seek, show t = 0 by omega]
  | succ f ih =>
    cases t with
    | zero =>
      have hx : ¬ P x := h.finish
      simp [seek,hx]
    | succ t =>
      have hx : P x := h.during 0 (by omega)
      have h' : First P (S x) t :=
        ⟨fun i hi => h.during (i+1) (by omega), h.finish⟩
      rw [seek, ite_eq_left hx, ih h' (by omega)]

theorem first_A_exists (n : Nat) (h : A n) :
    ∃ t, First A n t ∧ D (run S t n) ∧ t < k n := by
  have hk := A_k h
  have hstep := k_step hk
  have hn := up_gt hk
  have ho := S_odd n
  by_cases hy : A (S n)
  · obtain ⟨t,f,hd,ht⟩ := first_A_exists (S n) hy
    exact ⟨t+1, f.cons h, hd, by omega⟩
  · have hd : D (S n) := by have := h.1; unfold A at hy; unfold D; omega
    exact ⟨1, (First.zero hy).cons h, hd, hk⟩
termination_by k n
decreasing_by omega

def a (n : Nat) := seek A (k n - 1) n
def splitPoint (n : Nat) := run S (a n) n
def R (n : Nat) := k (splitPoint n)

theorem first_A {n : Nat} (h : A n) :
    First A n (a n) ∧ D (splitPoint n) ∧ 1 ≤ a n ∧ a n ≤ k n - 1 := by
  obtain ⟨t,f,hd,ht⟩ := first_A_exists n h
  have he : a n = t := seek_eq f (by omega)
  unfold splitPoint
  rw [he]
  exact ⟨f, hd, f.pos h, by omega⟩

theorem split_formula {n : Nat} (h : A n) :
    R n = k n - a n ∧
    splitPoint n + 1 = 2^(k n-a n) * (3^a n * u n) := by
  have ⟨_,_,h1,h2⟩ := first_A h
  have ha : a n < k n := by omega
  exact ⟨(ascent ha).1, ascent_closed ha⟩

/-- 第 j 步的精确同余判据。j=0 的全 1 例外由不等式排除。 -/
theorem ascent_split_iff {n j : Nat} (h : A n) (hj : j < k n) :
    D (run S j n) ↔ 3^j * u n ≠ 1 ∧ 2^(k n-j) ∣ (3^j*u n-1) := by
  have hvalid : 1 < run S j n ∧ run S j n % 2 = 1 := by
    induction j with
    | zero => exact ⟨h.1,h.2.1⟩
    | succ j ih =>
      have h' := (ascent (n := n) (j := j) (by omega)).1
      have hlt := up_gt (n := run S j n) (by omega)
      rw [run_last]
      exact ⟨Nat.lt_trans (ih (by omega)).1 hlt, S_odd _⟩
  rw [split_iff hvalid.1 hvalid.2, (ascent hj).1, (ascent hj).2]

end Collatz
