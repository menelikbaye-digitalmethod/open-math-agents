import OMAStatements.S_mo_481452
import Mathlib

open NumberField MeasureTheory OMA.S_mo_481452

theorem OMA.solution : type_of% @OMA.S_mo_481452.main := by
  classical
  intro K _ _
  refine ⟨|discr K|, ?_, rfl, ?_⟩
  · rw [integerCovolume, mixedEmbedding.covolume_integerLattice, ← mul_assoc, ← mul_pow]
    simp [Int.cast_abs, Real.sq_sqrt, abs_nonneg]
  · intro p hp
    rw [dvd_abs]
    exact NumberField.not_dvd_discr_iff_forall_mem K (RingOfIntegers K) hp
