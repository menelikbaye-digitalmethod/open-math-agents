import Mathlib

/-!
# The first-order Gaussian cumulant perturbation

Source: https://mathoverflow.net/questions/124035

Let X be a centered real Gaussian random variable of variance v. For the
perturbation X + a (X² - v), the coefficient of a in the third cumulant is
6 v². It vanishes at every other order, in particular at every order at
least four. Cumulants do not add for arbitrary dependent variables.

The Gaussian moments are expressed by the integration-by-parts recurrence
m₀ = 1, m₁ = 0, and mₙ₊₂ = (n + 1) v mₙ. This also models the distribution
of a single centered Gaussian field observable. The moment generating
series are formal, so no convergence assumption is needed.

Write the moment series of the perturbation as M₀ + a M₁ modulo a².
By the binomial theorem, the coefficient of t^(n+1) in M₁ is
(mₙ₊₂ - v mₙ) / n!. The linear term in the logarithm of that series is
M₁ / M₀. Multiplying its t^n coefficient by n! gives the linear term in
the n-th cumulant. To address additivity, it is enough to exhibit two
variables on an equiprobable two-point space whose variances do not add.
-/

namespace OMA.S_mo_124035

/-- Moments of a centered Gaussian with variance v. -/
noncomputable def gaussianMoment (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n : ℝ) + 1) * v * gaussianMoment v n

/-- The unperturbed moment generating series. -/
noncomputable def momentSeries (v : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => gaussianMoment v n / (n.factorial : ℝ)

/-- The coefficient of the perturbation parameter in the moment series. -/
noncomputable def linearMomentSeries (v : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun
    | 0 => 0
    | n + 1 => (gaussianMoment v (n + 2) - v * gaussianMoment v n) / (n.factorial : ℝ)

/-- The linear coefficient of the cumulant of order n. -/
noncomputable def linearCumulant (v : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n (linearMomentSeries v * (momentSeries v)⁻¹)

/-- The second cumulant on an equiprobable two-point probability space. -/
noncomputable def varianceTwo (f : Fin 2 → ℝ) : ℝ :=
  (f 0 ^ 2 + f 1 ^ 2) / 2 - ((f 0 + f 1) / 2) ^ 2

theorem main :
    (∀ v : ℝ, 0 ≤ v → ∀ n : ℕ, linearCumulant v n = if n = 3 then 6 * v ^ 2 else 0) ∧
    (∃ f g : Fin 2 → ℝ, varianceTwo (f + g) ≠ varianceTwo f + varianceTwo g) := by
  sorry

end OMA.S_mo_124035
