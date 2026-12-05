import OMAStatements.S_mo_221814
import Mathlib
open OMA.S_mo_221814
theorem OMA.solution : type_of% @OMA.S_mo_221814.main := by
  have h : x^2 + x*y + y^2 = 0 := by
    change (Ideal.Quotient.mk J X)^2 + Ideal.Quotient.mk J X * Ideal.Quotient.mk J Y + (Ideal.Quotient.mk J Y)^2 = 0
    rw [← map_pow, ← map_mul, ← map_add, ← map_pow, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have k : x^3 = 0 := by
    change (Ideal.Quotient.mk J X)^3 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  dsimp only
  refine ⟨by ring, by ring, ?_, ?_, by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h
  · linear_combination k
  · linear_combination k
  · linear_combination x*h-k
  · linear_combination y*k
  · linear_combination x^2*h-x*k
  · linear_combination x*k
  · linear_combination y*k
  · linear_combination x^2*h-(x+y)*k
  · linear_combination x*y*k
  · linear_combination y^2*k
  · linear_combination x*y^2*k
