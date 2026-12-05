import OMAStatements.S_mo_303702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_303702.main := by
  intro p hp
  dsimp only
  refine ⟨0, (p : PadicInt p), ?_, ?_⟩
  · simp
  · intro g
    simp
    exact Ne.symm (Nat.cast_ne_zero.mpr hp.out.ne_zero)
