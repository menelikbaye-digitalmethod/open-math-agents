import Mathlib

/-!
# Monotonicity of an iterated integral against a distribution function

Emmanuel asks whether the displayed payoff increases on [0, b̂]. The
question tests strict positivity of its derivative, so we state strict
increase. We use the assumptions in the paragraph headed “Primitives”.
The later claimed strict inequality φ(z)>z does not follow from them.

Source: https://mathoverflow.net/questions/243700
Credit: @masmt555
-/

namespace OMA.S_mo_243700

open MeasureTheory Set

/-- The payoff at cutoff s=φ(z) with m=φ(b̂). The two inner integrals on
y≤x and y>x are combined; their integrands agree at y=x. The CDF cutoff
puts its endpoint on the lower side. All unrestricted integrations are
against the given distribution supported on [0,L]. -/
noncomputable def payoff (μ : Measure ℝ) (b : ℝ → ℝ) (m s : ℝ) : ℝ :=
  (∫ x in Iic s, ∫ y, if x < y then 2*y - b x - x else y - b x ∂μ ∂μ) +
  ∫ _t in Ioc s m, ∫ x in Ioc s m, ∫ y, y - x ∂μ ∂μ ∂μ

/-- The upper bid b̂ has inverse equal to the mean of the distribution. -/
theorem main : ∀ (L bhat : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b φ : ℝ → ℝ), 0 < L → 0 ≤ bhat → bhat < L → μ.support = Icc 0 L →
    ConcaveOn ℝ (Icc 0 L) b → b 0 = 0 → b L = L →
    (∀ x ∈ Icc 0 L, b x ≤ x) → MapsTo b (Icc 0 L) (Icc 0 L) →
    MapsTo φ (Icc 0 L) (Icc 0 L) → InvOn b φ (Icc 0 L) (Icc 0 L) →
    φ bhat = ∫ y, y ∂μ →
    StrictMonoOn (fun z => payoff μ b (φ bhat) (φ z)) (Icc 0 bhat) := by
  sorry

end OMA.S_mo_243700
