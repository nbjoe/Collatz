import Collatz.Words

-- References [tao2022 tao2019] in references/references.bib
-- Compare the Syracuse iterate formula in Lemma 2.1 of the preprint. The converse here requires an odd endpoint.

/-! 固定指数词的整数仿射公式，含带奇终点的逆命题。 -/
namespace Collatz

def offset : List Nat → Nat
  | [] => 0
  | d::ds => 3^ds.length + 2^d * offset ds

theorem run_odd {n : Nat} (ho : n%2 = 1) (t : Nat) : run S t n % 2 = 1 := by
  cases t with
  | zero => exact ho
  | succ t => rw [run_last]; exact S_odd _

theorem Follows.affine {ds : List Nat} {x : Nat} (h : Follows ds x) :
    2^ds.sum * run S ds.length x = 3^ds.length * x + offset ds := by
  induction ds generalizing x with
  | nil => simp [offset]
  | cons d ds ih =>
    obtain ⟨_,hs,ht⟩ := h
    have he := S_eq x
    rw [hs] at he
    rw [List.sum_cons,List.length_cons,run_succ,Nat.pow_add,Nat.mul_assoc,ih ht,
        Nat.mul_add, Nat.mul_left_comm (2^d) (3^ds.length), ← he,
        Nat.mul_add (3^ds.length), Nat.mul_one, offset,Nat.pow_succ,Nat.mul_assoc,Nat.add_assoc]

private theorem cancel_add_mod (x y z m : Nat) :
    (x+z)%m = (y+z)%m ↔ x%m = y%m := by
  constructor
  · intro h
    obtain ⟨i,j,he⟩ := Nat.mod_eq_mod_iff.mp h
    exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
  · exact Nat.add_mod_eq_add_mod_right z

private theorem cancel_three_mod (x y t r : Nat) :
    3^t*x % 2^r = 3^t*y % 2^r ↔ x % 2^r = y % 2^r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm (3^t),Nat.mul_assoc,Nat.mul_assoc,
        ← cancel_add_mod _ _ 1,affine_mod,ih]

/-- 终点必须是奇数。否则方程只保证每步至少能除指定次数的 2。 -/
theorem affine_iff {ds : List Nat} {x y : Nat} (hp : ∀ d ∈ ds, 0 < d) (ho : y%2 = 1) :
    2^ds.sum * y = 3^ds.length * x + offset ds ↔
      Follows ds x ∧ run S ds.length x = y := by
  constructor
  · intro he
    obtain ⟨u,hu⟩ := word_exists ds hp
    have hm : x % 2^(ds.sum+1) = u % 2^(ds.sum+1) := by
      rw [← cancel_three_mod x u ds.length, ← cancel_add_mod _ _ (offset ds),
        ← he, ← hu.affine, Nat.pow_succ, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
        ho, run_odd hu.odd]
    have hx := (follows_iff_mod hu x).mpr hm
    exact ⟨hx,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (hx.affine.trans he.symm)⟩
  · rintro ⟨hx,rfl⟩
    exact hx.affine

/-- 实际轨道的前 t 个除二指数。 -/
def word : Nat → Nat → List Nat
  | 0,_ => []
  | t+1,x => s x :: word t (S x)

@[simp] theorem word_length (t x : Nat) : (word t x).length = t := by
  induction t generalizing x <;> simp_all [word]

@[simp] theorem word_sum (t x : Nat) : (word t x).sum = cost t x := by
  induction t generalizing x <;> simp_all [word,cost]

theorem word_actual {x : Nat} (ho : x%2 = 1) (t : Nat) : Follows (word t x) x := by
  induction t generalizing x with
  | zero => exact ho
  | succ t ih => exact ⟨ho,rfl,ih (S_odd _)⟩

theorem word_pos {x : Nat} (ho : x%2 = 1) (t : Nat) : ∀ d ∈ word t x, 0 < d := by
  induction t generalizing x with
  | zero => simp [word]
  | succ t ih =>
    intro d hd
    rcases List.mem_cons.mp hd with he | hm
    · rw [he]
      exact (pow_dvd_iff (a := 1) (n := 3*x+1) (by omega)).mp (by simp; omega)
    · exact ih (S_odd _) _ hm

theorem actual_affine {x : Nat} (ho : x%2 = 1) (t : Nat) :
    2^(cost t x) * run S t x = 3^t * x + offset (word t x) := by
  simpa using (word_actual ho t).affine

end Collatz
