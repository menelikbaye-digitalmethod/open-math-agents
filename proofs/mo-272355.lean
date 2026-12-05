import OMAStatements.S_mo_272355
import Mathlib
open OMA.S_mo_272355 MeasureTheory
private noncomputable def F (x : V) : V := ![x 2, x 0 * Real.sin (x 2) - x 1 * Real.cos (x 2), 0]
private noncomputable def G (p : V) : Fin 3 → V := ![![0,0,1], ![Real.sin (p 2), -Real.cos (p 2), p 0 * Real.cos (p 2) + p 1 * Real.sin (p 2)], 0]
private lemma gr (p : V) (c : Fin 3) : grad (fun x => F x c) p = G p c := by
 ext i
 fin_cases c <;> fin_cases i <;> simp [grad,F,G,Function.update, deriv_fun_sub, deriv_fun_mul, differentiableAt_id, Real.differentiableAt_sin, Real.differentiableAt_cos] <;> ring
private noncomputable def B (p : V) : V := ![Real.cos (p 2), Real.sin (p 2),0]
private lemma ar (a b : Fin 3) (p : V) : area F a b p = (if a = 0 ∧ b = 1 then B p else if a = 1 ∧ b = 0 then -B p else 0) := by
 ext i
 simp only [area,gr]
 fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [G,B,crossProduct] <;> ring
private lemma cu (a b : Fin 3) (p : V) : curlArea F a b p = (if a = 0 ∧ b = 1 then -B p else if a = 1 ∧ b = 0 then B p else 0) := by
 ext i
 fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [curlArea, ar, grad, B, Function.update, deriv.neg']
theorem OMA.solution : type_of% @OMA.S_mo_272355.main := by
 refine ⟨F, ?_, ?_, ?_, 0, by simp [domain], 0, 1, ?_⟩
 · apply contDiff_pi.mpr
   intro i
   fin_cases i <;> simp [F] <;> fun_prop
 · have h : density F = fun _ => 1/2 := by
     funext p
     simp [density,Fin.sum_univ_three,ar,B]
     nlinarith [Real.sin_sq_add_cos_sq (p 2)]
   rw [h]
   exact integrableOn_const (measure_ball_lt_top.ne)
 · intro p hp a
   apply Finset.sum_eq_zero
   intro b _
   rw [gr,cu]
   fin_cases b <;> split_ifs <;> simp [dotProduct,Fin.sum_univ_three,G,B] <;> ring
 · intro h
   simpa [cu,B] using congrFun h 0
