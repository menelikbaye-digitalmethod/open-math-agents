import OMAStatements.S_mo_312208
import Mathlib

open OMA.S_mo_312208 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_312208.main := by
  intro a r₁ r₂ r₃ r₄
  have hdeg : ∀ b c d e : ℂ, (res a b c d e).degree = 3 := by
    intro b c d e
    unfold res
    compute_degree!
  rw [discr_of_degree_eq_three (hdeg _ _ _ _)]
  simp only [res, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_C_mul_X]
  norm_num
  ring
