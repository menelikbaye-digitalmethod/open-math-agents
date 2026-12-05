import Mathlib

/-!
# Completing the square in the shifted Gaussian summand

This is the exact pointwise factorization of the Gaussian summand from the
question after shifting by a/2. It isolates the factor depending only on a.
It does not formalize the infinite lattice sum or its asymptotic error term.

Source: https://mathoverflow.net/questions/16303
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_16303

theorem main : ∀ (n : ℕ) (k a : Fin n → ℝ) (T : ℝ), T ≠ 0 →
  Real.exp (-(∑ i, ((k i)^2 + (k i+a i)^2))/(2*T)) =
  Real.exp (-(∑ i, (a i)^2)/(4*T)) *
    Real.exp (-(∑ i, (k i+a i/2)^2)/T) := by sorry

end OMA.S_mo_16303