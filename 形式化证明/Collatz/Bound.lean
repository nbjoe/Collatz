import Collatz.Blocks

/-! 用整数比较证明 Python 中 split_bound 的充分性。 -/
namespace Collatz

/-- 当前点仍大于 1 时，已经完成的下降步数满足的必要条件。 -/
def Fits (x m : Nat) : Prop := 4^m ≤ 3^m * (x-1)

theorem Fits.zero {x : Nat} (h : 1 < x) : Fits x 0 := by
  simp only [Fits, Nat.pow_zero, Nat.one_mul]
  omega

theorem Fits.prepend {w x m j : Nat} (h : Fits w m)
    (step : 4^j * (w-1) ≤ 3^j * (x-1)) : Fits x (m+j) := by
  unfold Fits at *
  rw [Nat.pow_add, Nat.pow_add]
  calc
    _ ≤ 3^m * (w-1) * 4^j := Nat.mul_le_mul_right _ h
    _ = 3^m * (4^j * (w-1)) := by rw [Nat.mul_right_comm, Nat.mul_assoc]
    _ ≤ 3^m * (3^j * (x-1)) := Nat.mul_le_mul_left _ step
    _ = _ := by rw [Nat.mul_assoc]

/-- 去掉最后一个块后，余下的 m 步全部来自下降块，且其终点大于 1。 -/
theorem DPath.before_last {x t : Nat} (p : DPath x t) (ht : 0 < t) :
    ∃ m, m < t ∧ t ≤ m+2 ∧ Fits x m := by
  induction p with
  | stop => omega
  | high h _ => exact ⟨0, by decide, by decide, Fits.zero h.1⟩
  | @one x t h hk _ ih =>
    by_cases hp : t = 0
    · exact ⟨0, by omega, by omega, Fits.zero h.1⟩
    obtain ⟨m,hm,hm',hf⟩ := ih (by omega)
    have he := (D_one h hk).2.1
    refine ⟨m+1, by omega, by omega, hf.prepend ?_⟩
    change 4 * (S x - 1) ≤ 3 * (x - 1)
    omega
  | @two x t h hk _ ih =>
    by_cases hp : t = 0
    · exact ⟨0, by omega, by omega, Fits.zero h.1⟩
    obtain ⟨m,hm,hm',hf⟩ := ih (by omega)
    have he := (D_two h hk).2.2.2.1
    refine ⟨m+2, by omega, by omega, hf.prepend ?_⟩
    change 16 * (S (S x) - 1) ≤ 9 * (x - 1)
    omega

/-- 整个上界只需要 2·3³ ≤ 4³，不涉及浮点数或实数对数。 -/
theorem powers_compare {L m : Nat} (h : 3*L ≤ m) : 3^m * 2^L ≤ 4^m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_right_comm, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) L) (Nat.pow_le_pow_left (by decide) j)

theorem Fits.lt {x m : Nat} (hf : Fits x m) : m < 3*((x-1).log2+1) := by
  apply Nat.lt_of_not_ge
  intro h
  have hlt : 3^m * (x-1) < 3^m * 2^((x-1).log2+1) :=
    Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.pow_pos (by decide))
  exact Nat.not_lt_of_le hf (Nat.lt_of_lt_of_le hlt (powers_compare h))

def splitBound (x : Nat) := 3 * ((x - 1).log2 + 1) + 1

theorem DPath.bound {x t : Nat} (p : DPath x t) : t ≤ splitBound x := by
  by_cases ht : t = 0
  · omega
  obtain ⟨m,_,hm,hf⟩ := p.before_last (by omega)
  have := hf.lt
  unfold splitBound
  omega

/-- b、c、endpoint 的自变量是可拆点 x，不是原不可拆起点 n。 -/
def b (x : Nat) := seek D (splitBound x) x
def c (x : Nat) := cost (b x) x
def endpoint (x : Nat) := run S (b x) x

theorem path_b {x : Nat} (ho : x%2 = 1) : DPath x (b x) := by
  obtain ⟨t,p⟩ := path_exists x ho
  have he : b x = t := seek_eq p.first.1 p.bound
  rw [he]
  exact p

theorem first_D {x : Nat} (h : D x) :
    First D x (b x) ∧ Stop (endpoint x) ∧ 1 ≤ b x ∧ b x ≤ splitBound x ∧
    2*b x - 1 ≤ c x := by
  have p := path_b h.2.1
  have hc := p.cost_bound
  exact ⟨p.first.1, p.first.2, p.first.1.pos h, p.bound, by unfold c; omega⟩

theorem b_eq {x t : Nat} (h : DPath x t) : b x = t :=
  seek_eq h.first.1 h.bound

end Collatz
