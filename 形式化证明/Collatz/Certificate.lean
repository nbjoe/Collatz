import Collatz.Million
import Collatz.OriginalSteps

/-! 把小起点证书和周期不等式合并。所有周期均指正步数的回归，允许非最小周期。 -/
namespace Collatz

theorem nontrivial_S_period {x t : Nat} (hx : 1 < x) (ho : x%2 = 1)
    (ht : 0 < t) (he : run S t x = x) :
    2966 ≤ t ∧ 4701 ≤ cost t x := by
  have hh : ∀ n, 0 < n → n < 1000001 → Hits T n :=
    fun n hn hl => hits_million n hn (by omega)
  exact large_cycle_steps hx ho ht he (fun i _ => cycle_floor hh hx ho ht he i)

theorem nontrivial_T_period {n p : Nat} (hn : 0 < n) (h : ¬Trivial n)
    (hp : 0 < p) (he : run T p n = n) : 7667 ≤ p := by
  obtain ⟨hx,ho,hc⟩ := odd_point_of_cycle hn h hp he
  obtain ⟨t,ht,hj⟩ := T_to_odd_steps (p := p) ho (by rw [hc]; exact ho)
  have ht' : 0 < t := by
    cases t with
    | zero => rw [cost] at ht; omega
    | succ => omega
  have := nontrivial_S_period hx ho ht' (hj.symm.trans hc)
  omega

theorem no_short_candidate {ds : List Nat} (hne : ds ≠ []) (hp : ∀ d ∈ ds, 0 < d)
    (hl : ds.length < 2966) : ¬Candidate ds := by
  intro h
  obtain ⟨x,hx,hw,he⟩ := (candidate_iff hne hp).mp h
  have ht : 0 < ds.length := by cases ds <;> simp_all
  exact Nat.not_lt_of_le (nontrivial_S_period hx hw.odd ht he).1 hl

end Collatz
