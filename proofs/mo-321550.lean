import OMAStatements.S_mo_321550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  intro f hf ⟨C, hC⟩ z w
  apply hf.apply_eq_apply_of_bounded _ z w
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa using hC x
