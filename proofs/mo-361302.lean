import OMAStatements.S_mo_361302
import Mathlib
open MeasureTheory FourierTransform OMA.S_mo_361302
open scoped SchwartzMap RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_361302.main := by
  intro n hn ν _
  let g := fun y : E n => charFun ν ((-(2 * Real.pi)) • y)
  have hc : Continuous (fun y : E n => (-(2 * Real.pi)) • y) := by fun_prop
  refine ⟨g, continuous_charFun.comp hc, fun x => norm_charFun_le _, ?_⟩
  intro φ
  simp only [SchwartzMap.fourier_coe, Real.fourier_eq]
  rw [integral_integral_swap]
  · apply integral_congr_ae
    filter_upwards with y
    dsimp [g, charFun]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, inner_smul_right, real_inner_comm x y, mul_comm (φ y)]
    push_cast
    ring_nf
  · apply (φ.integrable.norm.comp_snd ν).mono'
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry
      simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      fun_prop
    · filter_upwards with p
      simp [Function.uncurry, Circle.smul_def, Circle.norm_coe]
