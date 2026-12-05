import OMAStatements.S_mo_280787
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280787.main := by
  intro m₁ m₂ u v
  constructor
  · have ha : HasDerivAt (fun θ : ℝ => u * Real.cos θ + v * Real.sin θ) v 0 := by
      simpa using (((Real.hasDerivAt_cos 0).const_mul u).fun_add ((Real.hasDerivAt_sin 0).const_mul v))
    have hb : HasDerivAt (fun θ : ℝ => -u * Real.sin θ + v * Real.cos θ) (-u) 0 := by
      simpa using (((Real.hasDerivAt_sin 0).const_mul (-u)).fun_add ((Real.hasDerivAt_cos 0).const_mul v))
    have hE := (((ha.fun_pow 2).const_mul m₁).fun_add ((hb.fun_pow 2).const_mul m₂)).div_const 2
    apply hE.congr_deriv
    norm_num <;> ring
  · simp [mul_ne_zero_iff, sub_ne_zero, and_assoc]
