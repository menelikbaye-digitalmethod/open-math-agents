import OMAStatements.S_mo_479364
import Mathlib
open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_479364.main := by
  intro p hp h
  obtain ⟨a,b,n,ha,hb,e⟩ := h
  have ee := congrArg (eval (1 - X : (ZMod p)[X])) e
  simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, sub_self, zero_mul] at ee
  rcases mul_eq_zero.mp ee.symm with ha' | hb'
  · exact ha (by simp [ha'])
  · have hh := congrArg (eval (1 : ZMod p)) hb'
    rw [eval_map] at hh
    change eval 1 (b.comp (1-X)) = eval 1 0 at hh
    exact hb (by simpa [eval_comp] using hh)
