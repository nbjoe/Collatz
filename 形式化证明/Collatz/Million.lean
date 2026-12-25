import Collatz.Finite

-- References [barina2025] in references/references.bib
-- Scale comparison only. The project checks its own finite certificates.

/-! 一百万以内的严格下降证书。每份核验 10,000 个 4i-1。
    每份独立交给 Lean 内核做定义归约，保证不依赖编译器求值。 -/
namespace Collatz

private def segment (j : Nat) := batches (drops 300) (10000*j) 1000 10

set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

private theorem part00 : segment 0 = true := by decide +kernel
private theorem part01 : segment 1 = true := by decide +kernel
private theorem part02 : segment 2 = true := by decide +kernel
private theorem part03 : segment 3 = true := by decide +kernel
private theorem part04 : segment 4 = true := by decide +kernel
private theorem part05 : segment 5 = true := by decide +kernel
private theorem part06 : segment 6 = true := by decide +kernel
private theorem part07 : segment 7 = true := by decide +kernel
private theorem part08 : segment 8 = true := by decide +kernel
private theorem part09 : segment 9 = true := by decide +kernel
private theorem part10 : segment 10 = true := by decide +kernel
private theorem part11 : segment 11 = true := by decide +kernel
private theorem part12 : segment 12 = true := by decide +kernel
private theorem part13 : segment 13 = true := by decide +kernel
private theorem part14 : segment 14 = true := by decide +kernel
private theorem part15 : segment 15 = true := by decide +kernel
private theorem part16 : segment 16 = true := by decide +kernel
private theorem part17 : segment 17 = true := by decide +kernel
private theorem part18 : segment 18 = true := by decide +kernel
private theorem part19 : segment 19 = true := by decide +kernel
private theorem part20 : segment 20 = true := by decide +kernel
private theorem part21 : segment 21 = true := by decide +kernel
private theorem part22 : segment 22 = true := by decide +kernel
private theorem part23 : segment 23 = true := by decide +kernel
private theorem part24 : segment 24 = true := by decide +kernel

private theorem segment_ok (j : Nat) (hj : j < 25) : segment j = true := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part00
  · exact part01
  · exact part02
  · exact part03
  · exact part04
  · exact part05
  · exact part06
  · exact part07
  · exact part08
  · exact part09
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part18
  · exact part19
  · exact part20
  · exact part21
  · exact part22
  · exact part23
  · exact part24

theorem drops_250000 (i : Nat) (hi : 0 < i) (hl : i ≤ 250000) :
    drops 300 i = true := by
  let j := (i-1)/10000
  have hj : j < 25 := by unfold j; omega
  exact batches_sound (segment_ok j hj) i (by unfold j; omega) (by unfold j; omega)

/-- 有限范围结论。中间迭代值不受一百万限制。 -/
theorem hits_million (n : Nat) (hn : 0 < n) (hl : n ≤ 1000000) : Hits T n :=
  checked_hits drops_250000 n hn (by omega)

end Collatz
