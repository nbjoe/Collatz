import Collatz.Reduction

/-! 连续增长族。对保持 (k,g)=(2,1) 的 (a,b,c)=(1,1,2) 连串给出充要条件。 -/
namespace Collatz

def Low (n : Nat) : Prop := k n = 2 ∧ g n = 1

theorem low_iff {n : Nat} : Low n ↔ n % 16 = 11 := by
  constructor
  · rintro ⟨hk,hg⟩
    have he := decomp n
    rw [hk] at he
    have := g_one.mp hg
    omega
  · intro hm
    have he : n+1 = 2^2*((n+1)/4) := by omega
    have hu : (n+1)/4 % 2 = 1 := by omega
    have hk : k n = 2 := by unfold k; rw [he, v2_pow_mul _ hu]
    have hu' := decomp n
    rw [hk] at hu'
    exact ⟨hk,g_one.mpr (by omega)⟩

theorem Low.in_A {n : Nat} (h : Low n) : A n := by
  have hm := low_iff.mp h
  unfold Low at h
  exact ⟨by omega,by omega,by omega⟩

theorem Low.step {n : Nat} (h : Low n) :
    a n = 1 ∧ splitPoint n = S n ∧ D (S n) ∧ k (S n) = 1 ∧ s (S n) = 2 ∧
    8 * S (S n) = 9*n+5 ∧ Bhat n = endpoint (S (S n)) := by
  have hk := h.1
  have hk2 : 2 ≤ k n := by omega
  have he := up_eq hk2
  have hm := low_iff.mp h
  have hk' := k_step hk2
  have h1 : k (S n) = 1 := by omega
  have hd := k_one_D (n := S n) (by omega) h1
  have ⟨ha,hx⟩ := split_after_one h.in_A hd
  have hs := (s_two_iff h1).mpr (by omega)
  have hh := S_eq (S n)
  rw [hs] at hh
  exact ⟨ha,hx,hd,h1,hs,by omega,by rw [Bhat,hx,(endpoint_one hd h1).2.2]⟩

/-- m 个完整的 (1,1,2) 呼吸，起点和每个终点都要满足 (k,g)=(2,1)。 -/
def Streak : Nat → Nat → Prop
  | 0, n => Low n
  | m+1, n => Low n ∧ a n = 1 ∧ b (splitPoint n) = 1 ∧ c (splitPoint n) = 2 ∧
              Streak m (Bhat n)

theorem Streak.low {m n : Nat} (h : Streak m n) : Low n := by
  cases m with
  | zero => exact h
  | succ => exact h.1

theorem Streak.step {m n : Nat} (h : Streak (m+1) n) :
    B n = some (Bhat n) ∧ n < Bhat n ∧ 8*(Bhat n+5) = 9*(n+5) ∧ Streak m (Bhat n) := by
  obtain ⟨hl,_,hb,_,ht⟩ := h
  have ⟨_,hx,_,_,_,he,_⟩ := hl.step
  have hh : Bhat n = S (S n) := by rw [Bhat,endpoint,hb,hx]; rfl
  exact ⟨by simp [B,hl.in_A,ht.low.in_A], by omega, by omega, ht⟩

theorem v2_mul_odd {x q : Nat} (hx : 0 < x) (hq : q % 2 = 1) :
    v2 (q*x) = v2 x := by
  obtain ⟨u,hu,he⟩ := factor_exists x hx
  have hodd : q*u % 2 = 1 := by rw [Nat.mul_mod,hq,hu]
  have hh : q*x = 2^v2 x * (q*u) := by
    rw [Nat.mul_left_comm, ← he]
  rw [hh, v2_pow_mul _ hodd]

theorem v2_scale {x : Nat} (hx : 0 < x) (j : Nat) : v2 (2^j*x) = v2 x + j := by
  obtain ⟨u,hu,he⟩ := factor_exists x hx
  have hh : 2^j*x = 2^(v2 x+j)*u := by
    rw [Nat.add_comm, Nat.pow_add, Nat.mul_assoc, ← he]
  rw [hh, v2_pow_mul _ hu]

theorem shift_v2 {n y : Nat} (he : 8*(y+5) = 9*(n+5)) :
    v2 (n+5) = v2 (y+5) + 3 := by
  change 2^3*(y+5) = 9*(n+5) at he
  have := congrArg v2 he
  rw [v2_scale (by omega),v2_mul_odd (by omega) (by decide)] at this
  exact this.symm

/-- 精确判据，同时给出了原构造的逆向蕴含。 -/
theorem streak_iff {m n : Nat} : Streak m n ↔ 3*m+4 ≤ v2 (n+5) := by
  induction m generalizing n with
  | zero =>
    rw [Streak,low_iff, ← pow_dvd_iff (by omega)]
    change _ ↔ 16 ∣ n+5
    omega
  | succ m ih =>
    constructor
    · intro h
      have ⟨_,_,he,ht⟩ := h.step
      have := shift_v2 he
      have := ih.mp ht
      omega
    · intro hv
      have h7 : 128 ∣ n+5 :=
        (pow_dvd_iff (n := n+5) (a := 7) (by omega)).mpr (by omega)
      have hl := low_iff (n := n) |>.mpr (by omega)
      obtain ⟨ha,hx,hd,hk,hs,he,hout⟩ := hl.step
      have hy : Low (S (S n)) := low_iff.mpr (by omega)
      have he' := shift_v2 (n := n) (y := S (S n)) (by omega)
      have hp : DPath (S n) 1 := .one hd hk (.stop (.inr hy.in_A))
      have hb := b_eq hp
      rw [Streak, hx, hout, endpoint_stop (.inr hy.in_A)]
      exact ⟨hl, ha, hb, by simp [c,hb,cost,hs], ih.mpr (by omega)⟩

theorem streak_dvd {m n : Nat} : Streak m n ↔ 2^(3*m+4) ∣ n+5 := by
  rw [streak_iff,pow_dvd_iff (by omega)]

theorem streak_max {n : Nat} (h : Low n) (m : Nat) :
    Streak m n ↔ m ≤ (v2 (n+5) - 4)/3 := by
  have hv := (streak_iff (m := 0) (n := n)).mp h
  rw [streak_iff]
  omega

end Collatz
