import OMAReductions.R_mo_248187_R1

open OMA.S_mo_248187
open MeasureTheory
theorem OMA.solution : OMA.R_mo_248187_R1.H3 := by
  intro a
  by_cases ha : a = 0
  · subst a
    norm_num
  have hc : Complex.I * (a:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ha)
  rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero ha]
  push_cast
  simp only [mul_one,mul_neg_one]
  rw [show -(Complex.I * (a:ℂ)) = -(a:ℂ)*Complex.I by ring,
      show Complex.I * (a:ℂ) = (a:ℂ)*Complex.I by ring,
      ← Complex.cos_add_sin_I, ← Complex.cos_sub_sin_I]
  field_simp
  ring
