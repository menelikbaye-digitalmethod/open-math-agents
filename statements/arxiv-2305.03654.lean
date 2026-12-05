import Mathlib

/-!
# Integral identities for the traveling-front temperature

Amanda Matson, Claude-Michel Brauner, and Peter V. Gordon,
*Uniqueness of traveling fronts in premixed flames with stepwise ignition-temperature
kinetics and fractional reaction order*, equations (2.16) and (2.17).
https://arxiv.org/abs/2305.03654

On the reaction interval, the temperature equation and its boundary data give
two formulas for the integral of the fractional reaction rate. The second
formula uses the exponential integrating factor and gives the product of
the propagation speed and the ignition temperature.
-/

namespace OMA.S_arxiv_2305_03654

open Set

theorem main : ∀ (R c θ α : ℝ), 0 < R → 0 < c → θ ∈ Ioo 0 1 → α ∈ Ioo 0 1 →
    ∀ (u u₁ u₂ v : ℝ → ℝ),
      ContinuousOn u (Icc (-R) 0) →
      ContinuousOn u₁ (Icc (-R) 0) →
      ContinuousOn v (Icc (-R) 0) →
      (∀ s ∈ Ioo (-R) 0, HasDerivAt u (u₁ s) s) →
      (∀ s ∈ Ioo (-R) 0, HasDerivAt u₁ (u₂ s) s) →
      (∀ s ∈ Ioo (-R) 0, u₂ s - c * u₁ s = -(v s ^ α)) →
      u (-R) = θ → u₁ (-R) = c * θ → u 0 = 1 → u₁ 0 = 0 →
      (∫ s in (-R)..0, v s ^ α) = c ∧
      (∫ s in (-R)..0, v s ^ α * Real.exp (-c * (s + R))) = c * θ := by
  sorry

end OMA.S_arxiv_2305_03654
