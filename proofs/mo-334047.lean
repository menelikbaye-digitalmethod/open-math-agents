import OMAStatements.S_mo_334047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334047.main := by
  intro K _ n
  refine ⟨fun x => ⟨∑ j, x j, ?_⟩, fun c => ⟨fun j => if j = 0 then c else 0, ?_⟩⟩
  · ext i; simp [Matrix.mulVec, dotProduct]
  · ext i; simp [Matrix.mulVec, dotProduct]

