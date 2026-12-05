import Mathlib

namespace OMA.S_mo_150708

/-- https://mathoverflow.net/questions/150708
For the Fermat quartic, the diagonal Hessian determinant is the square of the
product of the four coordinates up to 12^4. This verifies the even-divisor
calculation for the example mentioned in the question, not the existence of
other quartic surfaces.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    (∀ z : ℂ, deriv (deriv (fun w : ℂ => w ^ 4)) z = 12 * z ^ 2) ∧
    (∀ x : Fin 4 → ℂ,
      (Matrix.diagonal (fun i => 12 * (x i) ^ 2)).det =
        12 ^ 4 * (∏ i, x i) ^ 2) := by
  sorry

end OMA.S_mo_150708