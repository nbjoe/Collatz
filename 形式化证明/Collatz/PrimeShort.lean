import Collatz.PrimeDynamics

-- References [palcoux2017] in references/references.bib
-- Context only. The 4p+7 cutoff is proved here. The remaining enumeration is external.

/-! 对 4p+7 给出可证明的截断，余下有限范围由外部程序单独枚举。 -/
namespace Collatz.PrimeDynamics

open DivisorCycle

private theorem len (K B t x : Nat) (f : Nat → Nat) :
    (divisors K B f t x).length = t := by
  induction t generalizing x <;> simp_all [divisors]

theorem product_bound {M K B t x : Nat} (hk : 0<K) (hx : 2≤x)
    (hm : ∀ i, i < t → M ≤ run (G K B) i x) :
    (M^t*(divisors K B (G K B) t x).prod)*run (G K B) t x ≤ (K*M+B)^t*x := by
  induction t generalizing x with
  | zero => simp [divisors]
  | succ t ih =>
    have h0 : M ≤ x := hm 0 (by omega)
    obtain ⟨hp,hd⟩ := G_step (B:=B) hk hx
    have hh := ih hp (fun i hi => hm (i+1) (by omega))
    let d := (K*x+B)/G K B x
    have he : d*G K B x = K*x+B := by
      unfold d
      rw [Nat.mul_comm _ (G K B x),Nat.mul_div_cancel' hd]
    have hstep : M*(d*G K B x) ≤ (K*M+B)*x := by
      rw [he,Nat.mul_add,Nat.add_mul,show M*(K*x)=K*M*x by ac_rfl,Nat.mul_comm M B]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h0) _
    rw [divisors,List.prod_cons,run_succ,Nat.pow_succ M,Nat.pow_succ (K*M+B)]
    calc
      _ = (M*d)*(M^t*(divisors K B (G K B) t (G K B x)).prod*run (G K B) t (G K B x)) := by
        unfold d
        ac_rfl
      _ ≤ (M*d)*((K*M+B)^t * G K B x) := Nat.mul_le_mul_left _ hh
      _ = (K*M+B)^t*(M*(d*G K B x)) := by ac_rfl
      _ ≤ (K*M+B)^t*((K*M+B)*x) := Nat.mul_le_mul_left _ hstep
      _ = _ := by rw [Nat.mul_assoc]

private theorem powers : ∀ t : Fin 10, 0 < t.val →
    (4*600000+7)^t.val < (4^t.val+7)*600000^t.val := by decide +kernel

theorem short47 {x t : Nat} (hx : Nat.Prime x) (ht : 0<t) (hl : t≤9)
    (he : run (G 4 7) t x = x) : ∃ i, i<t ∧ run (G 4 7) i x < 600000 := by
  apply Classical.byContradiction
  intro hn
  have hm : ∀ i, i<t → 600000 ≤ run (G 4 7) i x :=
    fun i hi => Nat.le_of_not_gt (fun h => hn ⟨i,hi,h⟩)
  have h0 : 600000 ≤ x := hm 0 ht
  let ds := divisors 4 7 (G 4 7) t x
  have hnz : ds ≠ [] := List.ne_nil_of_length_pos (by unfold ds; rw [len]; exact ht)
  have hp : Path 4 7 ds x x := by
    have h := G_path (B:=7) (by decide : 0<4) hx.two_le t
    rw [he] at h
    exact h
  obtain ⟨ha,hb⟩ := cycle (by decide) (by decide) hnz hp
  have hh : ds.length=t := len _ _ _ _ _
  rw [hh] at ha hb
  have hd : 7 ∣ ds.prod - 4^t := by
    have h7 : Nat.Prime 7 := by decide
    rcases h7.dvd_mul.mp (show 7 ∣ (ds.prod-4^t)*x from ⟨_,hb⟩) with h | h
    · exact h
    · have := hx.eq_one_or_self_of_dvd 7 h
      omega
  have hgap := Nat.le_of_dvd (by omega : 0 < ds.prod-4^t) hd
  have hprod := product_bound (by decide : 0<4) hx.two_le hm
  rw [he] at hprod
  have hu : 600000^t * ds.prod ≤ (4*600000+7)^t :=
    Nat.le_of_mul_le_mul_right hprod hx.pos
  have hv := powers ⟨t,by omega⟩ ht
  change (4*600000+7)^t < (4^t+7)*600000^t at hv
  rw [Nat.mul_comm] at hu
  exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 4^t+7 ≤ ds.prod)) hu) hv

end Collatz.PrimeDynamics
