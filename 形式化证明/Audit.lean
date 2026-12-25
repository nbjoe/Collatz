import Lean
import Collatz
import Collatz.Residues
import Collatz.SmokeTest
import Collatz.Controls
import Collatz.FalsePath
import Collatz.SharedHistory
import Collatz.OddSpacing
import Collatz.PrimeShort

/-! 检查所有导入的 Collatz 模块，包括私有引理和自动生成声明。
    出现白名单以外的公理时，整个检查以错误结束。 -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut mods : Nat := 0
  let mut used : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`Collatz).isPrefixOf mod then continue
    mods := mods + 1
    for name in data.constNames do
      let deps ← collectAxioms name
      count := count + 1
      for dep in deps do
        unless allowed.contains dep do
          throwError "Unexpected axiom {dep} in {name}"
        used := used.insert dep
  if count == 0 then throwError "No Collatz declarations found"
  logInfo m!"Audited {count} declarations from {mods} modules. Axioms: {used.toList}"

open Collatz
#print axioms mathlib_smoke
#print axioms S_via_T
#print axioms k_step
#print axioms first_A
#print axioms first_D
#print axioms split_growth_iff
#print axioms as_T
#print axioms conjecture_iff_descent
#print axioms streak_max
#print axioms seed_formula
#print axioms no_uniform_descent
#print axioms no_infinite_streak
#print axioms no_fixed_bits_rule
#print axioms second_rise
#print axioms second_drop
#print axioms second_three_iff
#print axioms second_three_history
#print axioms word_class
#print axioms affine_iff
#print axioms cycle_iff
#print axioms odd_cycle_iff_word
#print axioms odd_cycle_iff_breath
#print axioms conjecture_iff_no_cycle_no_escape
#print axioms drops_250000
#print axioms hits_million
#print axioms nontrivial_S_period
#print axioms nontrivial_T_period
#print axioms no_short_candidate
#print axioms short_window_iff
#print axioms short_first_iff
#print axioms odd_cycle_iff_filtered
#print axioms least_counterexample
#print axioms conjecture_iff_survivors
#print axioms admissible_append
#print axioms residue_lifts
#print axioms survives_mod
#print axioms height_2965
#print axioms survives_example
#print axioms Tower.bounded_iff
#print axioms FalsePath.not_periodic
#print axioms FalsePath.no_single_start
#print axioms FalsePath.every_prefix_grows
#print axioms Controls.preserves_D
#print axioms Controls.creates_cycle
#print axioms History.shared_history
#print axioms History.observed
#print axioms OddMod.free_input
#print axioms OddMod.coverage_iff
#print axioms OddMod.sharp_windows
#print axioms OddMod.avoid
#print axioms OddMod.return_iff
#print axioms OddMod.repeated
#print axioms OddMod.W_precise
#print axioms OddMod.W_minimum
#print axioms OddMod.W3_least
#print axioms OddMod.separated
#print axioms DivisorCycle.cycle
#print axioms PrimeDynamics.G_path
#print axioms PrimeDynamics.trapped
#print axioms PrimeDynamics.enters_cycle
#print axioms PrimeDynamics.original_cycle
#print axioms PrimeDynamics.cycles47
#print axioms PrimeDynamics.short47
