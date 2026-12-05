import OMAStatements.S_mo_185710
import Mathlib
open MeasureTheory OMA.S_mo_185710

theorem OMA.solution : type_of% @OMA.S_mo_185710.main := by
  intro R hR f hf ψ hψ C hC a b ha
  let g := fun p : ℝ × ℝ => f (R p) * analyzing ψ a b p.1
  have hc : Continuous (fun p : ℝ × ℝ => analyzing ψ a b p.1) := by
    unfold analyzing
    fun_prop
  have hbound : ∀ p : ℝ × ℝ, ‖analyzing ψ a b p.1‖ ≤ ‖(Real.sqrt a : ℂ)⁻¹‖ * C := by
    intro p
    unfold analyzing
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg ((Real.sqrt a : ℂ)⁻¹))
  have hi : Integrable g := by
    apply ((hR.integrable_comp hf.aestronglyMeasurable).2 hf).mul_bdd hc.aestronglyMeasurable
    filter_upwards with p
    exact hbound p
  calc
    _ = ∫ p, g p := by
      rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
      rw [integral_prod g hi]
      apply integral_congr_ae
      filter_upwards with t
      simp only [projection, g, integral_mul_const]
    _ = _ := by
      simpa [g] using hR.integral_comp R.measurableEmbedding (fun x => f x * analyzing ψ a b (R.symm x).1)
