import Mathlib

/-!
# Degenerate Beltrami equation

Source: André Henriques, https://mathoverflow.net/questions/341406
-- Credit: @max-otc

Let `μ : ℂ → ℂ` be a `C^∞` function with `|μ| ≤ 1` that never takes the value `-1`. The
question: *does there exist a `C^∞` function `f : ℂ → ℂ` such that
`(∂f/∂z̄) / (∂f/∂z) = μ`, with `∂f/∂z` everywhere non-zero?*

Conventions:
* `main` states the affirmative answer on the whole plane `ℂ`.
* `C^∞` means smooth in the real sense (over `ℝ`).
* `∂f/∂z = (∂f/∂x - i ∂f/∂y) / 2` and `∂f/∂z̄ = (∂f/∂x + i ∂f/∂y) / 2`, where `∂f/∂x` and
  `∂f/∂y` are the real Fréchet derivative of `f` applied to `1` and `i`.
* Since `∂f/∂z` is required to be non-zero everywhere, the quotient equation is an equation of
  genuine quotients.
* `f` is not required to be injective or a homeomorphism.
* The source also asks which domains `U ⊆ ℂ` guarantee a solution, and mentions a periodic
  version on the strip `0 ≤ Im z ≤ 1`. Neither is part of `main`.
-/

open scoped ContDiff

namespace OMA.S_mo_341406

/-- The Wirtinger derivative `∂f/∂z`. -/
noncomputable def dz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) / 2

/-- The Wirtinger derivative `∂f/∂z̄`. -/
noncomputable def dzbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) / 2

/-- Every smooth Beltrami coefficient `μ` with `|μ| ≤ 1` and `μ ≠ -1` admits a smooth solution
`f` of `(∂f/∂z̄) / (∂f/∂z) = μ` on `ℂ` with `∂f/∂z` nowhere zero. -/
theorem main : ∀ μ : ℂ → ℂ, ContDiff ℝ ∞ μ → (∀ z, ‖μ z‖ ≤ 1) → (∀ z, μ z ≠ -1) →
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ ∀ z, dz f z ≠ 0 ∧ dzbar f z / dz f z = μ z := by
  sorry

end OMA.S_mo_341406
