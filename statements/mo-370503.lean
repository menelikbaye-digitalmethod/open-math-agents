import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Analytical solution to a specific differential equation

Source: https://mathoverflow.net/questions/370503.
Credit: @yhay81

The question considers `-n ∫ x y(x) dx + i h y'(x) + (x² + k) y(x) = 0` with `n = 0, 1, 2, ...`,
`h ∈ ℝ` and `k ∈ {1, 0, -1}`, and states: "For `n = 0` this can be solved exactly, and the solution
is `y(x) = C exp[i h (x³/3 + k x)]`."

Stated here: that claim, in the form "every such `y` solves the `n = 0` equation
`i h y'(x) + (x² + k) y(x) = 0`", for real `x` and every `h ∈ ℝ`, `k ∈ {1, 0, -1}` and `C ∈ ℂ`.
(As stated it is false: `y' = i h (x² + k) y`, so `i h y' + (x² + k) y = (1 - h²)(x² + k) y`; the
solutions are `C exp[i (x³/3 + k x)/h]`.)

Not stated here: the equation for `n ≥ 1`, the asker's ansatz, and the Heun and hypergeometric
solutions.
-/

namespace OMA.S_mo_370503

open Complex

/-- The asker's claimed solution of the `n = 0` equation. -/
noncomputable def f (h k : ℝ) (C : ℂ) (x : ℝ) : ℂ :=
  C * exp (I * h * ((x : ℂ) ^ 3 / 3 + k * x))

/-- The claim: `f` solves `i h y' + (x² + k) y = 0`. -/
theorem main :
    ∀ (h k : ℝ), (k = 1 ∨ k = 0 ∨ k = -1) → ∀ (C : ℂ) (x : ℝ),
      I * h * deriv (f h k C) x + ((x : ℂ) ^ 2 + k) * f h k C x = 0 := by
  sorry

end OMA.S_mo_370503
