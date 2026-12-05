import Mathlib

/-!
# A positive q-integer quotient with a negative coefficient

The question gives 1 - q + q² as an example: multiplying it by [2]q[3]q
produces [6]q, yet its coefficient of q is negative. We verify the
polynomial identity and coefficient, and show that the example is positive
at every real q.

Source: https://mathoverflow.net/questions/191457
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_191457

theorem main :
    ((1 - Polynomial.X + Polynomial.X ^ 2) * (1 + Polynomial.X) *
      (1 + Polynomial.X + Polynomial.X ^ 2) : Polynomial ℤ) =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 + Polynomial.X ^ 5 ∧
    ((1 - Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).coeff 1 = -1) ∧
    (∀ q : ℝ, 0 < 1 - q + q ^ 2) := by sorry

end OMA.S_mo_191457