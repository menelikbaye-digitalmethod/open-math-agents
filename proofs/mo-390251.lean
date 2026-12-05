import OMAStatements.S_mo_390251
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251.main) := by
  intro h
  have key := h ((X : ℚ[X]) * X - 1)
    ⟨X - C 1, X + C 1, Polynomial.not_isUnit_X_sub_C _,
      by
        have := Polynomial.not_isUnit_X_sub_C (R := ℚ) (-1)
        simpa [sub_eq_add_neg] using this,
      by simp only [map_one]; ring⟩
  have e : (X : ℚ[X]) * X - 1 + 1 = X ^ 2 := by ring
  rw [e] at key
  exact not_irreducible_pow (by norm_num) key
