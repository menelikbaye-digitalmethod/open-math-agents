import Mathlib

/-!
# Mistakes in Logan and Shepp's famous paper on Young Tableaux?

Source: https://mathoverflow.net/questions/435362
Credit: @marcusbuffett

Check the specialization of Equation (3.16) to a = b = 2. The printed
expression differs from the unconstrained profile at the midpoint angle.
With the proposed factor on the two arctangent terms, the two parametric
profiles agree throughout the angular interval. Each endpoint is evaluated by continuous
extension of the arctangent terms whose coefficients vanish there.
-/

namespace OMA.S_mo_435362

open Real

noncomputable def printedProfile (θ : ℝ) : ℝ :=
  2 * (1 - cos θ) + (2 / π) * (sin θ + θ * cos θ) +
    2 * (cos θ - 1) * arctan (sin θ / (1 - cos θ)) -
    2 * (cos θ + 1) * arctan (sin θ / (1 + cos θ))

noncomputable def correctedProfile (θ : ℝ) : ℝ :=
  2 * (1 - cos θ) + (2 / π) * (sin θ + θ * cos θ +
    2 * (cos θ - 1) * arctan (sin θ / (1 - cos θ)) -
    2 * (cos θ + 1) * arctan (sin θ / (1 + cos θ)))

noncomputable def unconstrainedProfile (θ : ℝ) : ℝ :=
  (2 / π) * (sin θ - θ * cos θ)

theorem main :
    printedProfile (Real.pi / 2) ≠ unconstrainedProfile (Real.pi / 2) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, correctedProfile θ = unconstrainedProfile θ := by
  sorry

end OMA.S_mo_435362
