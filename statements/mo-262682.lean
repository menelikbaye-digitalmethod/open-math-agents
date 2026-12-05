import Mathlib

/-!
The question asks how Fermat's method of infinite descent fits a unified theory of obstructions
to rational points. This file states Fermat's own descent theorem: x⁴ + y⁴ = z² has no solution
in integers with x and y nonzero.

Source: https://mathoverflow.net/questions/262682
-/

namespace OMA.S_mo_262682

/-- Fermat's descent theorem: x⁴ + y⁴ = z² has no integer solution with x, y ≠ 0. -/
theorem main : ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  sorry

end OMA.S_mo_262682
