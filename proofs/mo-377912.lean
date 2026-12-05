import OMAStatements.S_mo_377912
import Mathlib
open MeasureTheory
private theorem part {E : Type*} [MeasurableSpace E] (ρ μ : Measure E) [IsFiniteMeasure ρ] [SigmaFinite μ] (h : ρ ≪ μ) (g : E → ℝ) :
    (∫ x, g x ∂ρ) = ∫ x, (ρ.rnDeriv μ x).toReal * g x ∂μ := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ρ μ h]
  exact integral_withDensity_eq_integral_toReal_smul₀ (Measure.measurable_rnDeriv ρ μ).aemeasurable (Measure.rnDeriv_lt_top ρ μ) _
theorem OMA.solution : type_of% @OMA.S_mo_377912.main := by
  intro E _ _ _ μ _ _ ν _ hp hn
  refine ⟨ν.rnDeriv μ, (ν.integrable_rnDeriv μ).locallyIntegrable, ?_⟩
  intro g hg hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg
  rw [part _ μ hp, part _ μ hn]
  simp only [SignedMeasure.rnDeriv, sub_mul]
  apply (integral_sub _ _).symm
  all_goals exact Integrable.mul_bdd Measure.integrable_toReal_rnDeriv hg.aestronglyMeasurable (Filter.Eventually.of_forall hC)
