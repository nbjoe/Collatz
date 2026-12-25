module
public import Mathlib.Data.Nat.Prime.Defs
@[expose] public section

/-! 最大质因数迭代。K | B 时，任意选择质因数的确定映射都有统一吸引界。 -/
namespace Collatz.PrimeDynamics

/-- 在 [1,r] 中取最大质因数，不存在时约定为 0。 -/
def search (n : Nat) : Nat → Nat
  | 0 => 0
  | a+1 => if Nat.Prime (a+1) ∧ a+1 ∣ n then a+1 else search n a

def P (n : Nat) := search n n
def G (K B x : Nat) := P (K*x+B)

private theorem search_spec {n p r : Nat} (hp : Nat.Prime p) (hd : p ∣ n) (hl : p ≤ r) :
    Nat.Prime (search n r) ∧ search n r ∣ n ∧ p ≤ search n r := by
  induction r with
  | zero => have := hp.two_le; omega
  | succ r ih =>
    rw [search]
    split
    · next h => exact ⟨h.1,h.2,hl⟩
    · next h => exact ih (by
        have hn : p ≠ r+1 := fun e => h (e ▸ (show Nat.Prime p ∧ p ∣ n from ⟨hp,hd⟩))
        omega)

theorem P_spec {n : Nat} (hn : 2 ≤ n) :
    Nat.Prime (P n) ∧ P n ∣ n ∧ ∀ p, Nat.Prime p → p ∣ n → p ≤ P n := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (n:=n) (by omega)
  have h := search_spec hq hd (Nat.le_of_dvd (by omega : 0<n) hd)
  exact ⟨h.1,h.2.1,fun p hp he =>
    (search_spec hp he (Nat.le_of_dvd (by omega : 0<n) he)).2.2⟩

theorem G_step {K B x : Nat} (hk : 0<K) (hx : 2≤x) :
    2 ≤ G K B x ∧ G K B x ∣ K*x+B := by
  have ht := Nat.le_mul_of_pos_left x hk
  have h := P_spec (show 2 ≤ K*x+B by omega)
  exact ⟨h.1.two_le,h.2.1⟩

def V (b x : Nat) := x+(b+1)*((x-1)%(b+1))
def bound (K b : Nat) := K+b+2*((b+1)*b)

theorem V_le (b x : Nat) : V b x ≤ x+(b+1)*b :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ
    (Nat.mod_lt _ (Nat.succ_pos b)))) _

/-- 若 x+b 为质数，余数 (x-1) % (b+1) 不会回绕。 -/
theorem prime_rise {x b : Nat} (hx : 2≤x) (hb : 0<b) (hp : Nat.Prime (x+b)) :
    V b (x+b) + 1 = V b x := by
  have hn : (x-1)%(b+1) ≠ 0 := by
    intro he
    have hd : b+1 ∣ x+b := by
      rw [show x+b=x-1+(b+1) by omega]
      exact Nat.dvd_add (Nat.dvd_of_mod_eq_zero he) (Nat.dvd_refl _)
    have := hp.eq_one_or_self_of_dvd _ hd
    omega
  have ht : (x-2)%(b+1) < b+1 := Nat.mod_lt _ (by omega)
  have he : (x-1)%(b+1)=((x-2)%(b+1)+1)%(b+1) := by
    rw [show x-1=x-2+1 by omega,Nat.add_mod (x-2) 1,Nat.mod_eq_of_lt (show 1<b+1 by omega)]
  have hl : (x-2)%(b+1)+1 < b+1 := by
    apply Classical.byContradiction
    intro h
    rw [show (x-2)%(b+1)+1 = b+1 by omega,Nat.mod_self] at he
    contradiction
  rw [Nat.mod_eq_of_lt hl] at he
  unfold V
  rw [show x+b-1=x-2+(b+1) by omega,Nat.add_mod_right,he,Nat.mul_add,Nat.mul_one]
  omega

theorem potential {K b x y : Nat} (hk : 0<K) (hb : 0<b) (hx : 2≤x)
    (hp : Nat.Prime y) (hd : y ∣ K*x+K*b) :
    V b y ≤ bound K b ∨ V b y < V b x := by
  have hy := V_le b y
  have hv : x ≤ V b x := Nat.le_add_right _ _
  unfold bound
  rw [← Nat.mul_add] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · have := Nat.le_of_dvd hk h
    omega
  by_cases he : y=x+b
  · subst y
    have := prime_rise hx hb hp
    omega
  obtain ⟨a,ha⟩ := h
  have h2 : 2 ≤ a := by
    apply Classical.byContradiction
    intro h
    rcases show a=0 ∨ a=1 by omega with rfl | rfl <;> simp at ha <;> omega
  have ht := Nat.mul_le_mul_left y h2
  omega

end Collatz.PrimeDynamics
