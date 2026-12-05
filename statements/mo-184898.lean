import Mathlib

/-!
# Exact criterion for univariate linear Diophantine equations

For integer coefficients, ax+b=0 has an integer solution exactly when a
divides b, including the degenerate case a=0. This gives an exact test for
the k=1, degree≤1 subfamily in the question; it says nothing about failure
rates for arbitrary multivariate degrees.

Source: https://mathoverflow.net/questions/184898
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_184898

theorem main : ∀ a b : ℤ, (∃ x : ℤ, a*x+b=0) ↔ a ∣ b := by sorry

end OMA.S_mo_184898