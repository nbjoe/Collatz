import Collatz.Breath

/-! 等价变换没有假定全局收敛。最终尚需证明的是 BreathDescent。 -/
namespace Collatz

def Hits (f : Nat → Nat) (n : Nat) : Prop := ∃ t, run f t n = 1
def Conjecture : Prop := ∀ n, 0 < n → Hits T n
def OddConjecture : Prop := ∀ n, n%2 = 1 → Hits S n
def BreathConjecture : Prop := ∀ n, A n → Hits Bhat n
def BreathDescent : Prop := ∀ n, A n → ∃ t, 0 < t ∧ run Bhat t n < n

theorem part_odd {n : Nat} (h : n%2 = 1) : part n = n := by simp [part,v2_odd h]

theorem part_pow {n : Nat} (j : Nat) (h : n%2 = 1) : part (2^j*n) = n := by
  rw [part, v2_pow_mul j h, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

@[simp] theorem S_one : S 1 = 1 := part_pow (n := 1) 2 (by decide)

theorem hits_T_to_S {t n : Nat} (hn : 0 < n) (ht : run T t n = 1) :
    Hits S (part n) := by
  induction t generalizing n with
  | zero =>
    change n = 1 at ht
    exact ⟨0, by rw [ht, run_zero, part_odd (by decide : 1%2 = 1)]⟩
  | succ t ih =>
    rw [run_succ, T] at ht
    split at ht
    · have he : part n = part (n/2) := by
        have h2 : 0 < n/2 := by omega
        have hh : 2*(n/2) = n := by omega
        have hv : v2 n = v2 (n/2)+1 := by simpa only [hh] using v2_double h2
        rw [part, part, hv, Nat.pow_succ, Nat.mul_comm (2^_) 2, ← Nat.div_div_eq_div_mul]
      rw [he]
      exact ih (by omega) ht
    · obtain ⟨r,hr⟩ := ih (by omega) ht
      rw [part_odd (by omega)]
      exact ⟨r+1, hr⟩

theorem conjecture_iff_odd : Conjecture ↔ OddConjecture := by
  constructor
  · intro h n ho
    obtain ⟨t,ht⟩ := h n (by omega)
    have hs := hits_T_to_S (n := n) (by omega) ht
    rwa [part_odd ho] at hs
  · intro h n hn
    have ⟨ho,he⟩ := factor hn
    obtain ⟨t,ht⟩ := h (part n) ho
    have hh : run T (v2 n) n = part n :=
      (congrArg (run T (v2 n)) he).trans (T_halves _ _)
    exact ⟨v2 n + (t+cost t (part n)), by rw [run_add, hh, iter_S_via_T ho, ht]⟩

theorem S_absorbs {n t q : Nat} (h : run S t n = 1) (hq : t ≤ q) : run S q n = 1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [run_add,h]
  clear h hq
  induction r with
  | zero => rfl
  | succ r ih => rw [run_succ, S_one, ih]

theorem Bhat_step {n : Nat} (h : Stop n) :
    Stop (Bhat n) ∧ ∃ j, 0 < j ∧ run S j n = Bhat n := by
  rcases h with rfl | ha
  · rw [Bhat_one]
    exact ⟨.inl rfl, 1, by decide, S_one⟩
  · have hp := (first_A ha).2.2.1
    exact ⟨breath_stop ha, a n + b (splitPoint n), by omega, as_S n⟩

/-- 对应的 S 时刻至少为 t。到 1 后可按 S(1)=1 补步。 -/
theorem Bhat_cofinal {n : Nat} (h : Stop n) (t : Nat) :
    Stop (run Bhat t n) ∧ ∃ q, t ≤ q ∧ run S q n = run Bhat t n := by
  induction t with
  | zero => exact ⟨h, 0, by decide, rfl⟩
  | succ t ih =>
    obtain ⟨hs,q,hq,he⟩ := ih
    obtain ⟨hs',j,hj,hj'⟩ := Bhat_step hs
    rw [run_last]
    exact ⟨hs', q+j, by omega, by rw [run_add, he, hj']⟩

theorem hits_iff_breath {n : Nat} (h : Stop n) : Hits S n ↔ Hits Bhat n := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨_,q,hq,he⟩ := Bhat_cofinal h t
    exact ⟨t, he.symm.trans (S_absorbs ht hq)⟩
  · rintro ⟨t,ht⟩
    obtain ⟨_,q,_,he⟩ := Bhat_cofinal h t
    exact ⟨q, he.trans ht⟩

theorem conjecture_iff_breath : Conjecture ↔ BreathConjecture := by
  rw [conjecture_iff_odd]
  constructor
  · intro h n ha
    exact (hits_iff_breath (.inr ha)).mp (h n ha.2.1)
  · intro h n ho
    have hs : Stop (endpoint n) := (path_b ho).first.2
    have hh : Hits Bhat (endpoint n) := by
      rcases hs with he | ha
      · exact ⟨0, he⟩
      · exact h _ ha
    obtain ⟨t,ht⟩ := (hits_iff_breath hs).mpr hh
    exact ⟨b n+t, by rw [run_add]; exact ht⟩

/-- 对所有 A 起点各找一次严格下降即可。下降所需次数可依赖起点。 -/
theorem conjecture_iff_descent : Conjecture ↔ BreathDescent := by
  rw [conjecture_iff_breath]
  constructor
  · intro h n ha
    obtain ⟨t,ht⟩ := h n ha
    have hn := ha.1
    refine ⟨t, ?_, by omega⟩
    cases t with
    | zero => rw [run_zero] at ht; omega
    | succ => omega
  · intro h n ha
    induction n using Nat.strongRecOn with
    | ind n ih =>
      obtain ⟨t,_,hlt⟩ := h n ha
      rcases (Bhat_cofinal (.inr ha) t).1 with he | ha'
      · exact ⟨t,he⟩
      obtain ⟨j,hj⟩ := ih _ hlt ha'
      exact ⟨t+j, by rw [run_add, hj]⟩

end Collatz
