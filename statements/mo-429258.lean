import Mathlib

/-!
# Factorially small integer linear forms in x times pi
Source: https://mathoverflow.net/questions/429258

The assumptions in the proposed irrationality proof can hold with the
rational value x = 1. In fact integer linear combinations of π and 1
can lie in every positive interval of the form (0, 1 / n!).
-/

namespace OMA.S_mo_429258

theorem main : ¬ (∀ x : ℝ,
    (∀ n : ℕ, ∃ a b : ℤ, 0 < (a : ℝ) * x * Real.pi + b ∧
      (a : ℝ) * x * Real.pi + b < 1 / (n.factorial : ℝ)) → Irrational x) := by
  sorry

end OMA.S_mo_429258
