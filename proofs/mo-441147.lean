import OMAStatements.S_mo_441147
import Mathlib
open OMA.S_mo_441147 Matrix Real
noncomputable section
private def G (s t : ℝ) : M 2 := !![exp t, s*(exp t-1); 0,1]
private def H (s t : ℝ) : M 2 := !![(exp t)⁻¹, -(exp t)⁻¹*(s*(exp t-1)); 0,1]
private def Y (s t : ℝ) : V 2 := ![s*t,0]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441147.main) := by
 intro hyp
 have e := hyp 2 (by decide) G H Y ![0,1] (by intro i j; fin_cases i <;> fin_cases j <;> simp [G] <;> fun_prop) (by intro i; fin_cases i <;> simp [Y] <;> fun_prop) (by
  intro s t; constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [G,H,Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> field_simp <;> ring) (by intro s; simp [G,Y]) (by
  intro s t ht i
  have d : deriv (fun u : ℝ => s*(exp u-1)) t = s*exp t := by simpa using (((Real.hasDerivAt_exp t).sub_const 1).const_mul s).deriv
  fin_cases i <;> simp [Y,dt,G,H,Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,d, deriv_const_mul_field', Real.deriv_exp] <;> field_simp <;> ring)
 have k := e 1 (by norm_num) 0
 simp [Y,ds,G,H, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at k
 have := Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)
 linarith
