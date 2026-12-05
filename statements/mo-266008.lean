import Mathlib

/-!
# A finite-product bound for the prime optimization problem

For every finite set of primes and coefficients 0 ≤ f(p) < 1, the objective
product in the question is at most its constraint product. Consequently any
finite-product instance with constraint at most Y has objective at most Y.
This does not determine the optimum of the infinite-product problem.

Source: https://mathoverflow.net/questions/266008
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_266008

theorem main : ∀ (S : Finset ℕ) (f : ℕ → ℝ) (Y : ℝ),
  (∀ p ∈ S, Nat.Prime p ∧ 0 ≤ f p ∧ f p < 1) →
  (∏ p ∈ S, (1 - f p)⁻¹) ≤ Y →
  (∏ p ∈ S, (1 - f p / p)⁻¹) ≤ Y := by sorry

end OMA.S_mo_266008