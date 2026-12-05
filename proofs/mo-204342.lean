import OMAStatements.S_mo_204342
import Mathlib
open Polynomial OMA.S_mo_204342
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204342.main) := by
  intro h
  let u : ℚˣ := Units.mk0 2 (by norm_num)
  have hu : (u : ℚ) = 2 := rfl
  have hs : scale u X = C (2 : ℚ) * X := by simp [scale, hu]
  have he := h u (by intro f; simp [scale, eval_comp]) 1 X X_ne_zero (by rw [hs]; exact mul_ne_zero (by simp) X_ne_zero)
  obtain ⟨a,b,hb,e⟩ := he
  rw [hs] at e
  simp only [scale, one_comp, one_mul] at e
  have hc : X * ((1-C (2:ℚ))*b) = X * (a * C 2 * X) := by linear_combination e
  have he' := congrArg (Polynomial.eval 0) (mul_left_cancel₀ X_ne_zero hc)
  simp at he'
  grind
