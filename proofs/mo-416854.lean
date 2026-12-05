import OMAStatements.S_mo_416854
import Mathlib

open OMA.S_mo_416854

theorem OMA.solution : type_of% @OMA.S_mo_416854.main := by
  refine ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, 0, LinearMap.id, ?_, ?_, ?_, ?_⟩
  · intro a
    simp
  · intro a b
    simp [slice]
  · intro a
    simp [slice]
  · intro h
    have := LinearMap.congr_fun h 1
    simp at this
