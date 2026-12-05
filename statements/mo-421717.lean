import Mathlib

/-!
# Binary monic quadratic polynomials over ℚ

For degree n = 2 in the question, there are four monic polynomials with
coefficients in {0,1}. Exactly the two with constant coefficient 1 are
irreducible over ℚ; those with constant coefficient 0 have the root 0.

Source: https://mathoverflow.net/questions/421717
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_421717

theorem main : ∀ a b : ℚ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
    (Irreducible (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℚ) ↔ b = 1) := by sorry

end OMA.S_mo_421717