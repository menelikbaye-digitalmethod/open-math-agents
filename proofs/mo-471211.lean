import OMAStatements.S_mo_471211
import Mathlib
open MeasureTheory Set OMA.S_mo_471211

theorem OMA.solution : type_of% @OMA.S_mo_471211.main := by
  intro D _ _ H _ _ f hm hl hd hMT u C hC
  have ha : 0 < C+1 := by linarith
  obtain ⟨v,B,hv,hB⟩ := hd u (1/(C+1)) (by positivity)
  let w := (C+1) • (u-v)
  have hw : ‖w‖ ≤ 1 := by
    rw [show w = (C+1) • (u-v) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_comm]
    exact ((lt_div_iff₀ ha).mp hv).le
  have hi := (hMT w hw).const_mul (Real.exp (2*C*B^2))
  apply hi.mono' ((Real.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul ((hm u).pow 2))))
  filter_upwards [hl (C+1) u v,hB] with x hx hb
  change ‖Real.exp _‖ ≤ Real.exp _ * Real.exp _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  change C*(f u x)^2 ≤ 2*C*B^2 + 4*Real.pi*(f ((C+1) • (u-v)) x)^2
  rw [hx]
  have hh : f v x ^ 2 ≤ B^2 := by nlinarith [sq_abs (f v x), mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ B+|f v x| by linarith [abs_nonneg (f v x)])]
  have hcoef : 2*C ≤ 4*Real.pi*(C+1)^2 := by nlinarith [Real.pi_gt_three, sq_nonneg C, mul_nonneg (show 0 ≤ Real.pi-3 by linarith [Real.pi_gt_three]) (sq_nonneg (C+1))]
  nlinarith [mul_nonneg (sub_nonneg.mpr hcoef) (sq_nonneg (f u x-f v x)), mul_nonneg hC.le (sq_nonneg (f u x-2*f v x)), mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*C by positivity)]
