import Mathlib

/-!
# The log-concave distribution with the slowest decay

Source: https://mathoverflow.net/questions/387490
Credit: Sudharsan Rajendiran

For a real random variable `X` with log-concave law `μ`, put
`φ_μ(x) = min_c E[exp(c (X - x))]` and `b_μ = E[φ_μ(X)]`. The asker notes that `b_μ` is
affine invariant and lies in `(0, 1)`, and asks which log-concave law maximizes `b_μ`,
suggesting the Laplace distribution. We state the asker's suggested answer: no log-concave
law has a larger `b_μ` than the standard Laplace law (density `exp(-|x|)/2`). As of the
question's comments the problem is open.

Conventions: a non-degenerate log-concave law on `ℝ` is one with a log-concave density `f`,
written multiplicatively as `f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) x + t y)` for `t ∈ [0, 1]`
(so `f` may vanish outside an interval). Point masses are excluded, matching the asker's
remark that `b_μ < 1` (a point mass gives `b = 1`). Expectations are lower Lebesgue integrals
in `ℝ≥0∞`, so a moment generating function that diverges is `∞` and the minimum over `c` is
an infimum. Since `b` is affine invariant, the standard Laplace law represents all of them.
-/

namespace OMA.S_mo_387490

open MeasureTheory

/-- `f` is a log-concave probability density on `ℝ`. -/
def IsLogConcaveDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧
    (∀ x y t : ℝ, 0 ≤ t → t ≤ 1 → f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) * x + t * y)) ∧
    ∫⁻ x, ENNReal.ofReal (f x) = 1

/-- `φ(x) = inf_c E[exp(c (X - x))]` for `X` with density `f`. -/
noncomputable def phi (f : ℝ → ℝ) (x : ℝ) : ENNReal :=
  ⨅ c : ℝ, ∫⁻ y, ENNReal.ofReal (Real.exp (c * (y - x)) * f y)

/-- `b = E[φ(X)]` for `X` with density `f`. -/
noncomputable def bConst (f : ℝ → ℝ) : ENNReal :=
  ∫⁻ x, phi f x * ENNReal.ofReal (f x)

/-- The density of the standard Laplace distribution. -/
noncomputable def laplace (x : ℝ) : ℝ := Real.exp (-|x|) / 2

theorem main : ∀ f : ℝ → ℝ, IsLogConcaveDensity f → bConst f ≤ bConst laplace := by
  sorry

end OMA.S_mo_387490
