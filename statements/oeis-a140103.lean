import Mathlib

/-!
# OEIS A140103

The conjectured ratio limit is `t² = 3.38297576...`, with `t` the tribonacci constant
satisfying `t³ = 1 + t + t²`.
-/

namespace OMA.S_oeis_a140103

/-- Initial terms of A140103, indexed from offset 1. -/
def a (n : ℕ) : ℕ :=
  [3, 8, 12, 17, 20, 25, 29, 34, 39, 43, 48, 51, 56, 60, 65, 69, 74, 77, 82, 86,
   91, 96, 100, 105, 108, 113, 117, 122, 125, 130, 134, 139, 144, 148, 153, 156,
   161, 165, 170, 174, 179, 182, 187, 191, 196, 201, 205, 210, 213, 218, 222, 227,
   232, 236, 241, 244].getD (n - 1) 0

theorem main : a 1 = 3 := by
  sorry

end OMA.S_oeis_a140103
