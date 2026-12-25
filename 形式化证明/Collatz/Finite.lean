import Collatz.Alternatives

/-! 有限下降证书。只需枚举 4i-1，其余正整数可直接降到更小值。 -/
namespace Collatz

def allFirst (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => P (k+1) && allFirst P k

theorem allFirst_sound {P : Nat → Bool} {K : Nat} (h : allFirst P K = true)
    (i : Nat) (hi : 0 < i) (hle : i ≤ K) : P i = true := by
  induction K with
  | zero => omega
  | succ k ih =>
    rw [allFirst,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hle with rfl | hl
    · exact h.1
    · exact ih h.2 (by omega)

/-- 核验开闭区间 (start, start + size * count]。分块限制内核归约深度。 -/
def batches (P : Nat → Bool) (start size : Nat) : Nat → Bool
  | 0 => true
  | k+1 => allFirst (fun i => P (start+size*k+i)) size && batches P start size k

theorem batches_sound {P : Nat → Bool} {start size count : Nat}
    (h : batches P start size count = true) (i : Nat) (hi : start < i)
    (hle : i ≤ start + size*count) : P i = true := by
  induction count with
  | zero => simp at hle; omega
  | succ k ih =>
    rw [batches,Bool.and_eq_true] at h
    rw [Nat.mul_succ] at hle
    by_cases hm : i ≤ start+size*k
    · exact ih h.2 hm
    have he := allFirst_sound h.1 (i-(start+size*k)) (by omega) (by omega)
    simpa only [Nat.add_sub_cancel' (by omega : start+size*k ≤ i)] using he

/-- 偶数走一步 T，奇数走两步 T。 -/
def U (x : Nat) := if (x%2).beq 0 then x/2 else (3*x+1)/2

theorem U_as_T {x : Nat} (hx : 0 < x) :
    0 < U x ∧ ∃ j, j ≤ 2 ∧ run T j x = U x := by
  unfold U
  simp only [Nat.beq_eq]
  split
  · rename_i h
    exact ⟨by omega,1,by decide,by rw [run_succ,run_zero,T,ite_eq_left h]⟩
  · rename_i h
    exact ⟨by omega,2,by decide,by simp only [run_succ,run_zero,T]; repeat' first | omega | split⟩

def dips (n : Nat) : Nat → Nat → Bool
  | 0, x => x.blt n
  | f+1, x => x.blt n || dips n f (U x)

theorem dips_sound {n f x : Nat} (hx : 0 < x) (h : dips n f x = true) :
    ∃ j, j ≤ 2*f ∧ 0 < run T j x ∧ run T j x < n := by
  induction f generalizing x with
  | zero =>
    rw [dips,Nat.blt_eq] at h
    exact ⟨0,by decide,hx,h⟩
  | succ f ih =>
    rw [dips,Bool.or_eq_true,Nat.blt_eq] at h
    rcases h with hl | hh
    · exact ⟨0,by omega,hx,hl⟩
    obtain ⟨hp,i,hi,he⟩ := U_as_T hx
    obtain ⟨j,hj,hh,hl⟩ := ih hp hh
    exact ⟨i+j,by omega,by rw [run_add,he]; exact ⟨hh,hl⟩⟩

def drops (fuel i : Nat) := dips (4*i-1) fuel (9*i-1)

theorem four_steps {i : Nat} (hi : 0 < i) : run T 4 (4*i-1) = 9*i-1 := by
  simp only [run_succ,run_zero,T]
  repeat' first | omega | split

theorem checked_hits {fuel K : Nat} (h : ∀ i, 0 < i → i ≤ K → drops fuel i = true)
    (n : Nat) (hn : 0 < n) (hl : n < 4*K+3) : Hits T n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨0,h1⟩
    by_cases he : n%2 = 0
    · obtain ⟨t,ht⟩ := ih (n/2) (by omega) (by omega) (by omega)
      exact ⟨t+1,by rw [run_succ,T,ite_eq_left he,ht]⟩
    by_cases h4 : n%4 = 1
    · have hh : run T 3 n = (3*n+1)/4 := by
        simp only [run_succ,run_zero,T]
        repeat' first | omega | split
      obtain ⟨t,ht⟩ := ih ((3*n+1)/4) (by omega) (by omega) (by omega)
      exact ⟨3+t,by rw [run_add,hh,ht]⟩
    let i := (n+1)/4
    have hi : 0 < i := by unfold i; omega
    have hni : n = 4*i-1 := by unfold i; omega
    have hc := h i hi (by omega)
    rw [drops,← hni] at hc
    obtain ⟨j,_,hp,hj⟩ := dips_sound (by omega) hc
    obtain ⟨t,ht⟩ := ih _ hj hp (by omega)
    exact ⟨4+(j+t),by rw [run_add, hni, four_steps hi,run_add,ht]⟩

theorem cycle_floor {M n p : Nat} (h : ∀ x, 0 < x → x < M → Hits T x)
    (hn : 1 < n) (ho : n%2 = 1) (hp : 0 < p) (he : run S p n = n) (i : Nat) :
    M ≤ run S i n := by
  apply Nat.le_of_not_lt
  intro hl
  have hy := run_odd ho i
  obtain ⟨j,hj⟩ := h _ (by omega) hl
  have hs := hits_T_to_S (n := run S i n) (by omega) hj
  rw [part_odd hy] at hs
  obtain ⟨t,ht⟩ := hs
  exact cycle_not_hit hn hp he ⟨i+t,by rw [run_add,ht]⟩

end Collatz
