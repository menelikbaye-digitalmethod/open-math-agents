import OMAStatements.S_mo_59956
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59956.main) := fun h => by
  obtain ⟨c, hc⟩ := h 2 2 le_rfl (by omega)
  obtain ⟨j, _, hj⟩ := hc (C 2 * X ^ 2) (natDegree_C_mul_X_pow 2 2 two_ne_zero) 0
  have h := hj (2 * ((j + 2) / 2)) (by omega) (by omega)
  rw [C_mul, ← mul_sub] at h
  rcases h.isUnit_or_isUnit rfl with h | h
  · exact absurd (isUnit_C.1 h) (by decide)
  · cases natDegree_X_pow_sub_C.symm.trans (natDegree_eq_zero_of_isUnit h)
