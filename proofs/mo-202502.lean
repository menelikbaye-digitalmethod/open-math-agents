import OMAStatements.S_mo_202502
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202502.main) := by
  intro h
  have I (a t : ℝ) : Integrable (fun x : ℝ => Real.exp (t*x)) (.dirac a) := integrable_dirac (by simp)
  have J (a t : ℝ) := (I a t).smul_measure (c := 2⁻¹) (by simp)
  have := h (.dirac 0) _ inferInstance ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
    (fun t _ => ⟨I 0 t, (J (-1) t).add_measure (J 1 t), by
      simp [mgf, integral_add_measure (J (-1) t) (J 1 t), Real.exp_neg]
      have := Real.exp_pos t
      field_simp
      nlinarith [sq_nonneg (Real.exp t - 1)]⟩) (-1/2)
  norm_num [Set.indicator] at this
