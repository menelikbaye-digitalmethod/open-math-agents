import Mathlib.Data.Complex.Basic

/-!
# Bernstein bound on the number of roots of a rectangular multivariable polynomial systems

Source: https://mathoverflow.net/questions/316415 (2018).
Credit: @yhay81

The question considers, for a truss with coefficients `a_{ij}`, the overdetermined system
`∑_{j=2}^d a_{1j} x_j = 0`,
`a_{i1} x_i + ∑_{j=2}^d a_{ij} x_i y_j - ∑_{j=2}^d a_{ij} x_j y_i = 0` (`2 ≤ i ≤ d`),
`x_i² + y_i² - 1 = 0` (`2 ≤ i ≤ d`), and asks about BKK-type bounds for its number of roots.
A comment states: "For `d = 3` and generic `A`, there are no `(ℂ^*)⁴`-solutions to the entire
system. Generic means `a₁₂ a₂₃ a₃₁ - a₁₃ a₂₁ a₃₂ ≠ 0`."

That claim is stated here for `d = 3` over `ℂ`, with the sums written out exactly as in the
question: if `a₁₂ a₂₃ a₃₁ ≠ a₁₃ a₂₁ a₃₂`, every solution `(x₂, x₃, y₂, y₃)` has `x₂ = 0`; in
particular no solution has all four coordinates nonzero.

Not stated here: the question about Bernstein/BKK bounds for overdetermined systems, and the case
of general `d`.
-/

namespace OMA.S_mo_316415

/-- For `d = 3` and generic coefficients the truss system has no solution in `(ℂ^*)⁴`. -/
theorem main :
    ∀ (a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ x₂ x₃ y₂ y₃ : ℂ),
      a₁₂ * a₂₃ * a₃₁ - a₁₃ * a₂₁ * a₃₂ ≠ 0 →
      a₁₂ * x₂ + a₁₃ * x₃ = 0 →
      a₂₁ * x₂ + (a₂₂ * x₂ * y₂ + a₂₃ * x₂ * y₃) - (a₂₂ * x₂ * y₂ + a₂₃ * x₃ * y₂) = 0 →
      a₃₁ * x₃ + (a₃₂ * x₃ * y₂ + a₃₃ * x₃ * y₃) - (a₃₂ * x₂ * y₃ + a₃₃ * x₃ * y₃) = 0 →
      x₂ ^ 2 + y₂ ^ 2 - 1 = 0 →
      x₃ ^ 2 + y₃ ^ 2 - 1 = 0 →
        x₂ = 0 ∧ ¬ (x₂ ≠ 0 ∧ x₃ ≠ 0 ∧ y₂ ≠ 0 ∧ y₃ ≠ 0) := by
  sorry

end OMA.S_mo_316415
