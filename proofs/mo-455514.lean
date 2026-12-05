import OMAStatements.S_mo_455514
import Mathlib
open OMA.S_mo_455514 Real
open scoped RealInnerProductSpace
theorem OMA.solution : type_of% @OMA.S_mo_455514.main := by
 intro x w r hx hr hr' hw
 have hd := sub_pos.mpr hw
 have hw' : 0 < 1-w := by linarith [cos_le_one r]
 have hs := sin_pos_of_pos_of_lt_pi hr hr'
 constructor
 · ext y
   change cos r ≤ (inner ℝ x (invX y)) + w * invW y ↔ dist y _ ≤ _
   rw [dist_eq_norm_sub]
   have hq : 0 < 1+‖y‖^2 := by positivity
   rw [← sq_le_sq₀ (norm_nonneg _) (div_nonneg hs.le hd.le), norm_sub_sq_real]
   simp only [invX, invW, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd)]
   rw [real_inner_comm y x]
   constructor <;> intro h
   · field_simp [hq.ne', hd.ne'] at h ⊢
     nlinarith [sin_sq_add_cos_sq r, mul_nonneg (sub_nonneg.mpr h) hd.le]
   · field_simp [hq.ne', hd.ne'] at h ⊢
     by_contra! hn
     nlinarith [sin_sq_add_cos_sq r, mul_pos (sub_pos.mpr hn) hd]
 · have he : 1 + ‖proj x w‖^2 = 2/(1-w) := by
     simp only [proj, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hw')]
     field_simp
     nlinarith
   rw [he]
   have hn : 2 - (1-cos r)*(2/(1-w)) = 2*(cos r-w)/(1-w) := by field_simp; ring
   rw [hn]
   field_simp
