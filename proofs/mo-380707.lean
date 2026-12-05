import OMAStatements.S_mo_380707
import Mathlib

open OMA.S_mo_380707

theorem OMA.solution : type_of% @OMA.S_mo_380707.main := by
  intro α β h2 hα h
  have hb : β ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  refine ⟨?_, ?_⟩
  · by_contra hc
    push_neg at hc
    have h0 : 0 < β := lt_of_le_of_ne hc (Ne.symm hb)
    have h1 : 0 < 1 / β := by positivity
    linarith
  · rintro ⟨q, rfl⟩
    exact hα ⟨-(q + 1 / q), by push_cast; linarith⟩
