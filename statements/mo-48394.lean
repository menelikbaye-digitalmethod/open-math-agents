import Mathlib

/-!
# A binary matrix with no integer norm-attaining vector

For the matrix M = [[1,1],[0,1]], the squared norm ratio is bounded above
by λ = (3 + √5)/2, and this bound is attained by a nonzero real vector.
No nonzero integer vector attains it. This gives a two-dimensional 0/1
counterexample to the exact integer-vector version posed in the question.

Source: https://mathoverflow.net/questions/48394
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_48394

theorem main :
    (∀ x y : ℝ, (x + y) ^ 2 + y ^ 2 ≤ ((3 + Real.sqrt 5) / 2) * (x ^ 2 + y ^ 2)) ∧
    (∃ x y : ℝ, 0 < x ^ 2 + y ^ 2 ∧
      (x + y) ^ 2 + y ^ 2 = ((3 + Real.sqrt 5) / 2) * (x ^ 2 + y ^ 2)) ∧
    (∀ a b : ℤ, (((a : ℝ) + b) ^ 2 + (b : ℝ) ^ 2 =
      ((3 + Real.sqrt 5) / 2) * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) → a = 0 ∧ b = 0) := by sorry

end OMA.S_mo_48394