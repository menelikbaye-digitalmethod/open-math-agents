import Mathlib

/-!
Source: https://mathoverflow.net/questions/238887
Credit: @joaonevess

Question (quoted):
Given side information $Y$ and estimator $\hat{X}(Y)$, it follows that:
$E(X - \hat{X}(Y))^2 \geq \frac{1}{2\pi e}e^{2h(X|Y)}$, however, no
further explanation is supplied for how to derive this corollary from the
previous theorem.

The answer beginning I propose here an answer using some calculations
applies the given unconditional inequality to the conditional laws, then
averages and uses Jensen's inequality. UnconditionalBound is the given
inequality for a real law and a constant estimate. The side information has
law ν and κ is the conditional law of the real variable given that information,
so ν ⊗ₘ κ is the joint law in the order (side information, variable).
Differential entropy uses the natural logarithm of the density relative to
Lebesgue measure, averaged against the law with a minus sign. Conditional
differential entropy is its average over the side information. The density
and integrability conditions spell out when those real-valued entropies are
defined. The squared error is integrated as a nonnegative function, allowing
an infinite expectation.
-/

namespace OMA.S_mo_238887

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def negLogDensity (μ : Measure ℝ) (x : ℝ) : ℝ :=
  -Real.log ((μ.rnDeriv volume x).toReal)

noncomputable def differentialEntropy (μ : Measure ℝ) : ℝ :=
  ∫ x, negLogDensity μ x ∂μ

noncomputable def entropyBound (h : ℝ) : ℝ :=
  (2 * Real.pi * Real.exp 1)⁻¹ * Real.exp (2 * h)

def UnconditionalBound : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ ≪ volume →
    Integrable (negLogDensity μ) μ → ∀ m : ℝ,
      ENNReal.ofReal (entropyBound (differentialEntropy μ)) ≤
        ∫⁻ x, ENNReal.ofReal ((x - m)^2) ∂μ

theorem main : ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (κ : Kernel Y ℝ) [IsMarkovKernel κ] (estimate : Y → ℝ) (he : Measurable estimate)
    (hd : ∀ᵐ y ∂ν, κ y ≪ volume)
    (hi : ∀ᵐ y ∂ν, Integrable (negLogDensity (κ y)) (κ y))
    (hh : Integrable (fun y => differentialEntropy (κ y)) ν),
    UnconditionalBound →
      ENNReal.ofReal (entropyBound (∫ y, differentialEntropy (κ y) ∂ν)) ≤
        ∫⁻ p : Y × ℝ, ENNReal.ofReal ((p.2 - estimate p.1)^2) ∂(ν ⊗ₘ κ) := by
  sorry

end OMA.S_mo_238887
