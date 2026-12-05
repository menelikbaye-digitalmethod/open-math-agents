import Mathlib

namespace OMA.S_wp_spectral_gap_conjecture

open Filter MeasureTheory

noncomputable section

abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

local instance : MeasurableSpace SU2 := borel SU2

/-- The gap below the constant eigenvalue of the symmetric sum of
translations, expressed by its Dirichlet form on mean-zero functions. -/
def HasSpectralGap {n : ℕ} (μ : Measure SU2) (U : Fin n → SU2) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ f : ContinuousMap SU2 ℝ, (∫ x, f x ∂μ) = 0 →
      δ * (∫ x, (f x) ^ 2 ∂μ) ≤
        ∑ j, ∫ x, (f (U j * x) - f x) ^ 2 ∂μ

/-- The Gamburd–Jakobson–Sarnak spectral gap conjecture in the SU(2)
formulation of Fisher, Conjecture 1.1. -/
theorem main :
    ∃ μ : Measure SU2, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧
      ∀ n : ℕ, 2 ≤ n →
        ∀ᵐ U ∂(Measure.pi (fun _ : Fin n => μ)), HasSpectralGap μ U := by
  sorry

end

end OMA.S_wp_spectral_gap_conjecture
