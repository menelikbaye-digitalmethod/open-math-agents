import Mathlib

/-!
# Analytic extension of moments in a location-scale family

Source: https://mathoverflow.net/questions/488516

A substitution isolates the scale parameter before integrating a centered
moment. The integral equals the reference moment times the corresponding
power of the scale. Analyticity of that power gives an analytic extension at
zero, including for families whose rescaled integrands are singular there.
-/

open MeasureTheory

namespace OMA.S_mo_488516

noncomputable def scaledMoment (f : ℝ → ℝ) (μ s : ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, (x - μ) ^ k * (s⁻¹ * f ((x - μ) / s))

noncomputable def referenceMoment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ k * f x

theorem main : ∀ (f : ℝ → ℝ) (μ : ℝ) (k : ℕ),
    (∀ s > 0, scaledMoment f μ s k = s ^ k * referenceMoment f k) ∧
    (∀ scale : ℝ → ℝ, (∀ t > 0, 0 < scale t) →
      AnalyticAt ℝ (fun t => scale t ^ k) 0 →
      ∃ extension : ℝ → ℝ, AnalyticAt ℝ extension 0 ∧
        ∀ t > 0, extension t = scaledMoment f μ (scale t) k) := by
  sorry

end OMA.S_mo_488516
