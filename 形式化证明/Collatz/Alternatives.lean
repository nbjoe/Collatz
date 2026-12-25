import Collatz.Cycles

/-! 周期与逃逸。这里逃逸是最终超过每个固定上界，不要求逐步单调。 -/
namespace Collatz

def Escapes (f : Nat → Nat) (n : Nat) : Prop :=
  ∀ M, ∃ j, ∀ t, j ≤ t → M < run f t n

def HasBreathCycle : Prop := ∃ n, A n ∧ ∃ p, 0 < p ∧ run Bhat p n = n
def HasEscape : Prop := ∃ n, A n ∧ Escapes Bhat n

theorem escapes_of_no_repeat {f : Nat → Nat} {n : Nat}
    (h : ∀ i j, i < j → run f i n ≠ run f j n) : Escapes f n := by
  have cut (x : Nat) : ∃ i, ∀ j, i ≤ j → run f j n ≠ x := by
    by_cases hx : ∃ i, run f i n = x
    · obtain ⟨i,rfl⟩ := hx
      exact ⟨i+1,fun j hj => (h i j hj).symm⟩
    · exact ⟨0,fun j _ he => hx ⟨j,he⟩⟩
  intro M
  induction M with
  | zero =>
    obtain ⟨i,hi⟩ := cut 0
    exact ⟨i,fun j hj => Nat.pos_of_ne_zero (hi j hj)⟩
  | succ M ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := cut (M+1)
    refine ⟨max i j,?_⟩
    intro t ht
    have := hi t (by omega)
    have := hj t (by omega)
    omega

theorem periodic_multiples {f : Nat → Nat} {p n : Nat} (h : run f p n = n) (q : Nat) :
    run f (p*q) n = n := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ,run_add,ih,h]

theorem periodic_bound {f : Nat → Nat} {p n : Nat} (hp : 0 < p) (h : run f p n = n) :
    ∃ M, ∀ i, run f i n ≤ M := by
  have finite (k : Nat) : ∃ M, ∀ i, i ≤ k → run f i n ≤ M := by
    induction k with
    | zero => exact ⟨n,fun i hi => by simp [show i = 0 by omega]⟩
    | succ k ih =>
      obtain ⟨M,hM⟩ := ih
      refine ⟨max M (run f (k+1) n),?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with rfl | hl
      · exact Nat.le_max_right _ _
      · exact Nat.le_trans (hM i (by omega)) (Nat.le_max_left _ _)
  obtain ⟨M,hM⟩ := finite p
  refine ⟨M,fun i => ?_⟩
  have he : run f i n = run f (i%p) n := by
    calc
      _ = run f (p*(i/p)+i%p) n := by rw [Nat.div_add_mod]
      _ = _ := by rw [run_add,periodic_multiples h]
  rw [he]
  exact hM _ (Nat.le_of_lt (Nat.mod_lt _ hp))

theorem cycle_not_hit {x p : Nat} (hx : 1 < x) (hp : 0 < p) (he : run S p x = x) :
    ¬ Hits S x := by
  rintro ⟨t,ht⟩
  have hh := S_absorbs ht (Nat.le_mul_of_pos_left t hp)
  rw [periodic_multiples he] at hh
  omega

theorem escapes_of_no_breath_cycle {n : Nat} (ha : A n) (hn : ¬ Hits Bhat n)
    (hc : ¬ HasBreathCycle) : Escapes Bhat n := by
  apply escapes_of_no_repeat
  intro i j hlt he
  have hs := (Bhat_cofinal (.inr ha) i).1
  rcases hs with h1 | ha'
  · exact hn ⟨i,h1⟩
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
  rw [ht,run_add] at he
  exact hc ⟨_,ha',t,by omega,he.symm⟩

/-- 每个非平凡奇数周期都会经过 A，且会产生完整呼吸的周期。 -/
theorem odd_cycle_iff_breath : HasOddCycle ↔ HasBreathCycle := by
  constructor
  · rintro ⟨x,hx,ho,p,hp,he⟩
    have hh := cycle_not_hit hx hp he
    have ha : A (endpoint x) := by
      rcases (path_b ho).first.2 with h1 | ha
      · exact False.elim (hh ⟨b x,h1⟩)
      · exact ha
    have hn : ¬ Hits Bhat (endpoint x) := by
      intro h
      obtain ⟨t,ht⟩ := (hits_iff_breath (.inr ha)).mpr h
      exact hh ⟨b x+t,by rw [run_add]; exact ht⟩
    apply Classical.byContradiction
    intro hc
    obtain ⟨M,hM⟩ := periodic_bound hp he
    obtain ⟨j,hj⟩ := escapes_of_no_breath_cycle ha hn hc M
    obtain ⟨_,q,_,hq⟩ := Bhat_cofinal (.inr ha) j
    have hle := hM (b x+q)
    rw [run_add] at hle
    exact Nat.not_lt_of_le hle (hq.symm ▸ hj j (Nat.le_refl _))
  · rintro ⟨n,ha,p,hp,he⟩
    obtain ⟨_,q,hq,he'⟩ := Bhat_cofinal (.inr ha) p
    exact ⟨n,ha.1,ha.2.1,q,by omega,he'.trans he⟩

theorem conjecture_iff_no_cycle_no_escape :
    Conjecture ↔ ¬HasOddCycle ∧ ¬HasEscape := by
  constructor
  · intro h
    constructor
    · rintro ⟨x,hx,ho,p,hp,he⟩
      exact cycle_not_hit hx hp he (conjecture_iff_odd.mp h x ho)
    · rintro ⟨n,ha,hes⟩
      obtain ⟨t,ht⟩ := conjecture_iff_breath.mp h n ha
      obtain ⟨j,hj⟩ := hes 1
      have hh := hj (t+j) (by omega)
      have hx : run Bhat j 1 = 1 := by
        clear hh hj
        induction j with
        | zero => rfl
        | succ j ih => rw [run_succ,Bhat_one,ih]
      rw [run_add,ht,hx] at hh
      omega
  · rintro ⟨hc,he⟩
    apply conjecture_iff_breath.mpr
    intro n ha
    apply Classical.byContradiction
    intro hn
    exact he ⟨n,ha,escapes_of_no_breath_cycle ha hn (fun h => hc (odd_cycle_iff_breath.mpr h))⟩

end Collatz
