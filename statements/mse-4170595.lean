import Mathlib

/-!
# Inequalities from the factorization m² − q = ab

Source: https://math.stackexchange.com/questions/4170595
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question takes q = p^k, a = 2^r and b = t. We isolate three
algebraic steps in the case analysis: both factors cannot exceed m,
both factors below m force q > m, and the mixed cases with q < m imply
2m < a+b+1. All three follow from the factorization over the integers.
-/

namespace OMA.S_mse_4170595

theorem main : ∀ m a b q : ℤ, 0 < m → 0 < a → 0 < b → 0 < q → m^2 - q = a*b →
    (¬ (m < a ∧ m < b)) ∧
    (a < m → b < m → m < q) ∧
    (((a < m ∧ m < b) ∨ (b < m ∧ m < a)) → q < m → 2*m < a+b+1) := by
  sorry

end OMA.S_mse_4170595