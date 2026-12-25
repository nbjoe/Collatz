module
public import Mathlib.Data.Nat.Basic

public section
namespace Collatz

theorem mathlib_smoke (n : Nat) : n + 0 = n := Nat.add_zero n

example (n : Nat) : n + 0 = n := mathlib_smoke n

end Collatz
