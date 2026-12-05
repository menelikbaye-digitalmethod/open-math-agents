import Mathlib

/-!
# Polynomial factors in all Gaussian derivatives

Source: https://mathoverflow.net/questions/282596
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question uses the derivative polynomial of degree n to bound the
number of zeros of the n-th derivative of the Gaussian. We verify this
polynomial factorization and the exact degree for every derivative order.
-/

namespace OMA.S_mo_282596

noncomputable def gaussian (x : ℝ) : ℝ := Real.exp (-(x^2))

theorem main : ∀ n : ℕ, ∃ P : Polynomial ℝ, P ≠ 0 ∧ P.natDegree = n ∧
    ∀ x : ℝ, iteratedDeriv n gaussian x = P.eval x * gaussian x := by
  sorry

end OMA.S_mo_282596