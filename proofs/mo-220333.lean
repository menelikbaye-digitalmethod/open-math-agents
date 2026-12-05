import OMAStatements.S_mo_220333
import Mathlib
open OMA.S_mo_220333

theorem OMA.solution : type_of% @OMA.S_mo_220333.main := by
  let T : Fin 4 → Fin 4 := fun x => x + 1
  let A : Finset (Fin 4) := {0,1}
  let B : Finset (Fin 4) := {0,2}
  have ca : A.card = 2 := by decide +revert
  have cb : B.card = 2 := by decide +revert
  have h : ∀ x, countEntries T A x = 1 ∧ countEntries T B x = 2 ∧ countIn T A x = 2 ∧ countIn T B x = 2 := by decide +revert
  refine ⟨4, T, A, B, by decide, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact add_right_cancel hxy
  · intro x
    exact ⟨x-1, sub_add_cancel _ _⟩
  · decide +revert
  · decide +revert
  · simp [mass, ca, cb]
  · norm_num [mass, ca]
  · intro x
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h x
    norm_num [rate, length, h₁,h₂,h₃,h₄]
