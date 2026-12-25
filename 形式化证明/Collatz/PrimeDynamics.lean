import Collatz.PrimeFactors
import Collatz.DivisorCycle

-- References [palcoux2017] in references/references.bib
-- Related question for B=1. The proof here assumes K divides B and allows any deterministic prime divisor choice.

namespace Collatz.PrimeDynamics

theorem G_path {K B x : Nat} (hk : 0<K) (hx : 2≤x) (t : Nat) :
    DivisorCycle.Path K B (DivisorCycle.divisors K B (G K B) t x) x (run (G K B) t x) :=
  DivisorCycle.actual (P:=fun z => 2≤z) (fun _ h => G_step hk h) t x hx

/-- 适用于任意确定性选择质因数的规则，不使用最大性。 -/
theorem trapped {K b x : Nat} {f : Nat → Nat} (hk : 0<K) (hb : 0<b) (hx : 2≤x)
    (hf : ∀ z, 2≤z → Nat.Prime (f z) ∧ f z ∣ K*z+K*b) :
    (∀ i, V b x ≤ i → run f i x ≤ bound K b) ∧
    ∃ i j, i < j ∧ run f i x = run f j x := by
  have aux (i : Nat) : 2 ≤ run f i x ∧
      (V b (run f i x) ≤ bound K b ∨ V b (run f i x)+i ≤ V b x) := by
    induction i with
    | zero => exact ⟨hx,.inr (Nat.le_refl _)⟩
    | succ i ih =>
      rw [run_last]
      obtain ⟨hp,hd⟩ := hf _ ih.1
      have := potential hk hb ih.1 hp hd
      exact ⟨hp.two_le,by omega⟩
  have hs : ∀ i, V b x ≤ i → run f i x ≤ bound K b := by
    intro i hi
    have := aux i
    have hl : run f i x ≤ V b (run f i x) := Nat.le_add_right _ _
    omega
  refine ⟨hs,?_⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨j,hj⟩ := escapes_of_no_repeat (f:=f) (n:=x)
    (fun i k hik he => h ⟨i,k,hik,he⟩) (bound K b)
  have := hj (j+V b x) (by omega)
  have := hs (j+V b x) (by omega)
  omega

theorem enters_cycle {K b x : Nat} (hk : 0<K) (hb : 0<b) (hx : 2≤x) :
    (∀ i, V b x ≤ i → run (G K (K*b)) i x ≤ bound K b) ∧
    ∃ i j, i < j ∧ run (G K (K*b)) i x = run (G K (K*b)) j x := by
  apply trapped hk hb hx
  intro z hz
  have ht := Nat.le_mul_of_pos_left z hk
  have h := P_spec (show 2 ≤ K*z+K*b by omega)
  exact ⟨h.1,h.2.1⟩

def nextN (K B n : Nat) := K * P n + B

theorem project (K B n t : Nat) :
    P (run (nextN K B) t n) = run (G K B) t (P n) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run_last,run_last,← ih]; rfl

theorem original_cycle {K b n : Nat} (hk : 0<K) (hb : 0<b) (hn : 2≤n) :
    ∃ i j, i < j ∧ run (nextN K (K*b)) i n = run (nextN K (K*b)) j n := by
  obtain ⟨i,j,hij,he⟩ := (enters_cycle hk hb (P_spec hn).1.two_le).2
  refine ⟨i+1,j+1,by omega,?_⟩
  rw [run_last,run_last,nextN,nextN,project,project,he]

/-- 质因数证书，只需 p 为质数，另外两个正因数均不超过 p。 -/
theorem verify {n p : Nat} (a b : Nat) (he : n = p*(a*b)) (hp : Nat.Prime p)
    (ha : 0<a ∧ a≤p) (hb : 0<b ∧ b≤p) : P n = p := by
  have hn := Nat.le_mul_of_pos_right p (Nat.mul_pos ha.1 hb.1)
  have h := P_spec (show 2 ≤ n by have := hp.two_le; omega)
  have hl := h.2.2 p hp ⟨a*b,he⟩
  have hd : P n ∣ p*(a*b) := by rw [← he]; exact h.2.1
  rw [h.1.dvd_mul,h.1.dvd_mul] at hd
  rcases hd with ht | ht | ht
  · exact Nat.le_antisymm (Nat.le_of_dvd hp.pos ht) hl
  · exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_dvd ha.1 ht) ha.2) hl
  · exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_dvd hb.1 ht) hb.2) hl

def links (K B : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | x, y::ys => G K B x = y ∧ links K B y ys

private theorem certify {n p : Nat} (a b : Nat)
    (h : n = p*(a*b) ∧ (2 ≤ p ∧ Nat.minFac p = p) ∧ (0<a ∧ a≤p) ∧ (0<b ∧ b≤p)) :
    P n = p :=
  verify a b h.1 (Nat.prime_def_minFac.mpr h.2.1) h.2.2.1 h.2.2.2

theorem cycles47 :
    links 4 7 7 [7] ∧
    links 4 7 3 [19,83,113,17,5,3] ∧
    links 4 7 43 [179,241,971,1297,1039,181,43] := by
  simp only [links, G, and_true]
  refine ⟨?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · exact certify 5 1 (by decide +kernel)
  · exact certify 1 1 (by decide +kernel)
  · exact certify 1 1 (by decide +kernel)
  · exact certify 3 1 (by decide +kernel)
  · exact certify 3 9 (by decide +kernel)
  · exact certify 3 5 (by decide +kernel)
  · exact certify 3 3 (by decide +kernel)
  · exact certify 1 1 (by decide +kernel)
  · exact certify 3 1 (by decide +kernel)
  · exact certify 1 1 (by decide +kernel)
  · exact certify 3 1 (by decide +kernel)
  · exact certify 5 1 (by decide +kernel)
  · exact certify 23 1 (by decide +kernel)
  · exact certify 17 1 (by decide +kernel)

end Collatz.PrimeDynamics
