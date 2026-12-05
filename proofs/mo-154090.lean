import OMAStatements.S_mo_154090
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_154090.main := by
  intro E _ _ _ μ _ p _ hinv q hq _ f hf
  have hi : Integrable f (p ∘ₘ μ) := by simpa only [hinv] using hf.integrable hq
  refine ⟨Measure.ae_integrable_of_integrable_comp hi, ?_⟩
  conv_rhs => rw [← hinv, Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply] at hi
  exact (Kernel.integral_comp hi).symm
