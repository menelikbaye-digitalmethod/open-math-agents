import Mathlib

/-!
# Rate monotonicity of the Silver Stepsize Schedule

Jason M. Altschuler and Pablo A. Parrilo, *Acceleration by Stepsize Hedging I:
Multi-Step Descent and the Silver Stepsize Schedule*, Corollary 4.4.
https://arxiv.org/abs/2309.07879

The normalized stepsizes follow the scalar recursion in Section 3.1.
For every condition number and every dyadic horizon, doubling the horizon
gives a worst-case rate at most the square of the original rate.
The index i represents the horizon 2^i.
-/

namespace OMA.S_arxiv_2309_07879

noncomputable def nextSilver (z : ℝ) : ℝ :=
  z * (1 - z + Real.sqrt (1 + (1 - z)^2))

noncomputable def silver (κ : ℝ) : ℕ → ℝ
  | 0 => 1 / κ
  | i + 1 => nextSilver (silver κ i)

noncomputable def rate (κ : ℝ) (i : ℕ) : ℝ :=
  ((1 - silver κ i) / (1 + silver κ i))^2

theorem main : ∀ (κ : ℝ), 1 ≤ κ → ∀ i : ℕ, rate κ (i + 1) ≤ (rate κ i)^2 := by
  sorry

end OMA.S_arxiv_2309_07879
