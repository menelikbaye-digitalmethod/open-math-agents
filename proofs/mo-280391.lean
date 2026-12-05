import OMAStatements.S_mo_280391
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280391.main := by
  intro n X hX
  obtain ⟨v, hv⟩ := hX
  refine ⟨v, hv, ?_⟩
  intro x hx
  refine ⟨fun i => decide (v i ≤ x i), ?_⟩
  intro i
  by_cases h : v i ≤ x i
  · simp [h]
  · simpa [h] using le_of_not_ge h
