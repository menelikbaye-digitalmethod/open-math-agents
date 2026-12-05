import Mathlib

/-!
# Expected separation for a common affine noise term

For an Ornstein–Uhlenbeck equation with linear drift -ellx and constant
noise coefficient, solutions driven by the same Brownian motion have the
form Xᵡₜ=e^(-ellt)x+Zₜ, where Zₜ is independent of the initial value x.
Their expected separation is therefore exactly e^(-ellt)|x-y|. We formalize
the expectation calculation for any common random term on a probability
space; the SDE representation itself is not part of the statement.

Source: https://mathoverflow.net/questions/450524
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_450524

open MeasureTheory

theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (ell t x y : ℝ),
    (∫ ω, |(Real.exp (-ell*t)*x + Z ω) - (Real.exp (-ell*t)*y + Z ω)| ∂μ) =
      Real.exp (-ell*t) * |x-y| := by sorry

end OMA.S_mo_450524