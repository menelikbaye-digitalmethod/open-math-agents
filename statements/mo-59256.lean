import Mathlib

/-!
# A nonlinear equation from a string embedded in AdS₅

Source: https://mathoverflow.net/questions/59256

The question asks how to solve
`(1 - w(y) ∂_y) f(y) - 1/4 (1 - w(y)⁻¹ ∂_y) (∂_y f(y))² = b²`, where `y = y(x)`,
`w = x³ dy/dx`, `b` is a constant, and both `f` and `y` are unknown.

Answer. The equation contains `y` only through `w = x³ y'(x)`, and it is a quadratic equation
for `w`. Writing `p = f'(y)`, `Q = f(y) - p²/4 - b²` and `D = Q² + 2 p² f''(y)`, the equation
(at a point with `w ≠ 0`) is equivalent to `p w² - Q w - p f''(y)/2 = 0`, that is:
* if `p = 0`, to `f(y) = b²`;
* if `p ≠ 0`, to `D ≥ 0` and `w = (Q ± √D) / (2p)`.
So the system is underdetermined: the profile `f` can be prescribed freely, and `y` is then found
from the separable first-order equation `x³ y' = W_±(y)` (by quadrature,
`∫ dy / W_±(y) = -1/(2x²) + const`). Part (2) of the theorem shows that every prescribed smooth
`f` indeed gives solutions: through every point `(x₀, y₀)` with `x₀ ≠ 0`, `f'(y₀) ≠ 0` and
`D(y₀) > 0` passes a solution `y` defined near `x₀`.

The left-hand side is written at the point `x`, with `∂_y` acting on functions of the variable
`y` and the result evaluated at `y = y(x)`; `x ≠ 0` and `y'(x) ≠ 0` make `w ≠ 0`, which the
term `w⁻¹ ∂_y` needs.
-/

namespace OMA.S_mo_59256

open Set

/-- The left-hand side of the equation at the point `x`, for the unknown functions `f` and `y`:
`(1 - w ∂_y) f - 1/4 (1 - w⁻¹ ∂_y) (∂_y f)²` at `y = y(x)`, where `w = x³ y'(x)`. -/
noncomputable def lhs (f y : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (y x) - x ^ 3 * deriv y x * deriv f (y x)
    - 1 / 4 * (deriv f (y x) ^ 2
      - (x ^ 3 * deriv y x)⁻¹ * deriv (fun t => deriv f t ^ 2) (y x))

/-- The coefficient `Q = f - (f')²/4 - b²`. -/
noncomputable def qCoef (b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t - deriv f t ^ 2 / 4 - b ^ 2

/-- The discriminant `D = Q² + 2 (f')² f''` of the quadratic equation for `w`. -/
noncomputable def disc (b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  qCoef b f t ^ 2 + 2 * deriv f t ^ 2 * deriv (deriv f) t

/-- The root `W₊ = (Q + √D) / (2 f')`. -/
noncomputable def rootP (b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (qCoef b f t + Real.sqrt (disc b f t)) / (2 * deriv f t)

/-- The root `W₋ = (Q - √D) / (2 f')`. -/
noncomputable def rootM (b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (qCoef b f t - Real.sqrt (disc b f t)) / (2 * deriv f t)

/-- (1) For a `C²` profile `f`, at every point `x` with `w = x³ y'(x) ≠ 0` the equation holds
exactly when either `f'(y) = 0` and `f(y) = b²`, or `f'(y) ≠ 0`, `D(y) ≥ 0` and
`x³ y'(x) = W₊(y)` or `x³ y'(x) = W₋(y)`.
(2) For every `C³` profile `f` and every `x₀ ≠ 0`, `y₀` with `f'(y₀) ≠ 0` and `D(y₀) > 0`,
there is a solution `y` with `y(x₀) = y₀`, differentiable with `y' ≠ 0` and satisfying the
equation on an open interval around `x₀`. -/
theorem main :
    ∀ b : ℝ,
    (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → ∀ (y : ℝ → ℝ) (x : ℝ), x ≠ 0 → deriv y x ≠ 0 →
      (lhs f y x = b ^ 2 ↔
        (deriv f (y x) = 0 ∧ f (y x) = b ^ 2) ∨
        (deriv f (y x) ≠ 0 ∧ 0 ≤ disc b f (y x) ∧
          (x ^ 3 * deriv y x = rootP b f (y x) ∨ x ^ 3 * deriv y x = rootM b f (y x))))) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ 3 f → ∀ x₀ y₀ : ℝ, x₀ ≠ 0 → deriv f y₀ ≠ 0 → 0 < disc b f y₀ →
      ∃ y : ℝ → ℝ, y x₀ = y₀ ∧ ∃ ε > 0, ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε),
        DifferentiableAt ℝ y x ∧ deriv y x ≠ 0 ∧ lhs f y x = b ^ 2) := by
  sorry

end OMA.S_mo_59256
