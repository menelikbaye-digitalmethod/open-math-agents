import OMAStatements.S_mo_497886
import Mathlib
open OMA.S_mo_497886 Real
private theorem ortho : ∀ i j, avg (fun x => h i x * h j x) = if i = j then 1 else 0 := by
  have hc : (∫ x in 0..2*π, cos x) = 0 := by simp [integral_cos]
  have hs : (∫ x in 0..2*π, sin x) = 0 := by simp [integral_sin]
  have hc2 : (∫ x in 0..2*π, cos (x*2)) = 0 := by rw [intervalIntegral.integral_comp_mul_right _ (by norm_num : (2:ℝ) ≠ 0), integral_cos, mul_comm (2*π) 2, Real.sin_two_mul]; simp
  have hs2 : (∫ x in 0..2*π, sin (x*2)) = 0 := by rw [intervalIntegral.integral_comp_mul_right _ (by norm_num : (2:ℝ) ≠ 0), integral_sin, mul_comm (2*π) 2, Real.cos_two_mul]; norm_num
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have cc (x : ℝ) : √2*cos x*(√2*cos x) = 1+cos (x*2) := by rw [mul_comm x, cos_two_mul]; nlinarith only [r, congrArg (fun z : ℝ => z * cos x ^ 2) r]
  have ss (x : ℝ) : √2*sin x*(√2*sin x) = 1-cos (x*2) := by rw [mul_comm x, cos_two_mul]; nlinarith only [sin_sq_add_cos_sq x, congrArg (fun z : ℝ => z * sin x ^ 2) r]
  have cs (x : ℝ) : √2*cos x*(√2*sin x) = sin (x*2) := by rw [mul_comm x, sin_two_mul]; nlinarith only [congrArg (fun z : ℝ => z * cos x * sin x) r]
  have sc (x : ℝ) : √2*sin x*(√2*cos x) = sin (x*2) := by rw [mul_comm, cs]
  have hi : IntervalIntegrable (fun x : ℝ => cos (x*2)) MeasureTheory.volume 0 (2*π) := (by fun_prop : Continuous (fun x : ℝ => cos (x*2))).intervalIntegrable _ _
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [avg,h,cc,ss,cs,sc,intervalIntegral.integral_const_mul, hc,hs,hc2,hs2, intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_sub intervalIntegrable_const hi, Real.pi_ne_zero]
theorem OMA.solution : type_of% @OMA.S_mo_497886.main := by
  refine ⟨ortho, ?_, ?_⟩
  · intro a; refine ⟨!![1,0,0; 0,cos a,-sin a; 0,sin a,cos a], ?_⟩
    intro i x; fin_cases i <;> simp [Fin.sum_univ_succ,h,cos_add,sin_add] <;> ring
  · intro H
    have q := H ![-1,-1,1] (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.prod_univ_succ]) 0 0 0
    norm_num [T,avg,h,Real.pi_ne_zero] at q
