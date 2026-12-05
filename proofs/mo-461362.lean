import OMAStatements.S_mo_461362
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461362.main := by
  open OMA.S_mo_461362 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ c u v w; simp only [cubic]; ring
  · intro K _ c u v t; simp only [chart, cubic]; ring
  · intro K _ c x y z w hz hw h
    have e : cubic c (x/z) (y/z) 1 = w^2 / z^3 := by
      rw [h]; simp only [cubic]; field_simp
    simp only [chart, e, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> (try ring)
  · intro K _ c u v t ht hh
    simp only [chart, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
