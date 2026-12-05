import Mathlib

/-!
# Pell's equation has a nontrivial solution

The question asks for the average number of classes of solutions of generalized Pell equations.
Formalized here: the classical case those classes start from: for a positive non-square `d`, the
equation `x² - d·y² = 1` has an integer solution with `y ≠ 0`.

Source: https://mathoverflow.net/questions/439145
-/

namespace OMA.S_mo_439145

theorem main : ∀ d : ℤ, 0 < d → ¬ IsSquare d → ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 1 ∧ y ≠ 0 := by
  sorry

end OMA.S_mo_439145
