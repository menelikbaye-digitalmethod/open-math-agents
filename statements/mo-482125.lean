import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# A distribution defined via an ODE for its Laplace trnsform

Source: https://mathoverflow.net/questions/482125
Credit: @yhay81

For a parameter `c > 0` the question considers a probability density on `(0, ∞)` with mean
`1` whose Laplace transform `L` satisfies the Riccati equation
`L(θ)^2 - (2 + θ c) L(θ) - c θ L'(θ) + 1 = 0` with `L(0) = 1` and `L'(0) = -1`. The first
comment says that no solution with that `L'(0)` exists.

Stated here: that claim of the comment, read for every `c > 0`: there is no function
`L : ℝ → ℝ`, differentiable at every `θ ≥ 0`, satisfying the equation for all `θ ≥ 0` together
with `L(0) = 1` and `L'(0) = -1`. The claim is false: for `c = 1` the function
`L(θ) = 1/(1 + θ)` is a solution (it is the Laplace transform of the density `e^{-t}`, which
has mean `1`), so the intended answer is the disproof.

Not stated here: anything about `c ≠ 1`, and the question's request for more explicit
information on the densities `f_c`.
-/

namespace OMA.S_mo_482125

/-- The first comment's claim: for every `c > 0` the equation has no solution with
`L(0) = 1` and `L'(0) = -1`. -/
theorem main :
    ∀ c : ℝ, 0 < c → ¬ ∃ L : ℝ → ℝ,
      (∀ θ : ℝ, 0 ≤ θ → DifferentiableAt ℝ L θ ∧
        L θ ^ 2 - (2 + θ * c) * L θ - c * θ * deriv L θ + 1 = 0) ∧
      L 0 = 1 ∧ deriv L 0 = -1 := by
  sorry

end OMA.S_mo_482125
