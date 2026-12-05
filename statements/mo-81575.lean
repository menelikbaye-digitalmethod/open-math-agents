import Mathlib
/-! # Cauchy integral theorem and natural boundaries
Source: https://mathoverflow.net/questions/81575

A sufficient boundary criterion, formulated on a primitive: the primitive has a
continuous extension to the contact point, and the parametrized integrand is
integrable. No extension of the derivative across the unit circle is required.
The loop is parametrized with its unique boundary contact at both endpoints.
-/
namespace OMA.S_mo_81575
 theorem main : ∀ (f F : ℂ → ℂ) (γ v : ℝ → ℂ) (P : ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (f z) z) →
    ContinuousOn F (Metric.ball (0 : ℂ) 1 ∪ {P}) →
    ‖P‖ = 1 →
    ContinuousOn γ (Set.Icc 0 1) →
    γ 0 = P → γ 1 = P →
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1) →
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt γ (v t) t) →
    IntervalIntegrable (fun t => f (γ t) * v t) MeasureTheory.volume 0 1 →
    (∫ t in (0 : ℝ)..1, f (γ t) * v t) = 0 := by sorry
end OMA.S_mo_81575
