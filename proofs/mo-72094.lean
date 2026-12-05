import OMAStatements.S_mo_72094
import Mathlib
open OMA.S_mo_72094
open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_72094.main := by
  classical
  letI : Nontrivial A := by unfold A NumberField.AdeleRing; infer_instance
  intro ψ h0 hadd
  let f := fun g : G => if g.val 1 0 = 1 then ψ (g.val 0 0) else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x g
    by_cases h : g.val 1 0 = 1 <;> simp [f, Units.val_mul, unip, Matrix.mul_apply, Fin.sum_univ_two, h, add_comm (g.val 0 0) x, hadd]
  · intro m μ W
    simp [f, embed]
  · let s : G := ⟨!![0,1;1,0], !![0,1;1,0], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    exact ⟨s, by simp [f, s, h0]⟩
