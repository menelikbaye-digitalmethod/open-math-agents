import OMAStatements.S_mo_354819
import Mathlib

-- Problem: coefficients of A_n(q) in {-1,0,1,2}
-- False already for n = 1: A_1 = (q-1)^2 has coefficient -2 at q.

open OMA.S_mo_354819 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354819.main) := by
  intro h
  have := h 1 1
  rw [A, Fintype.sum_unique] at this
  simp [term, gaps, OMA.S_mo_354819.factor] at this
  rw [show (X ^ 2 - 1) * (X - 1) = (X + 1) * (X - 1 : ℚ[X]) ^ 2 by ring,
    mul_div_cancel_left₀ _ (by simpa using X_add_C_ne_zero (1:ℚ))] at this
  simp [sub_sq, coeff_X_pow, coeff_one, coeff_X] at this
  norm_num at this
