import OMAStatements.S_mo_132409
import Mathlib

open OMA.S_mo_132409

theorem OMA.solution : type_of% @OMA.S_mo_132409.main := by
  intro a b c
  constructor
  · rintro rfl
    refine ⟨min_le_left _ _, min_le_right _ _, ?_⟩
    rcases le_total a (a + b) with h | h
    · left; exact (min_eq_left h).symm
    · right; exact (min_eq_right h).symm
  · rintro ⟨h1, h2, h3 | h3⟩
    · rw [← h3] at h2 ⊢; exact min_eq_left h2
    · rw [← h3] at h1 ⊢; exact min_eq_right h1
