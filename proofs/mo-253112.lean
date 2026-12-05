import OMAStatements.S_mo_253112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253112.main := by
  intro a b c d
  refine ⟨?_, ?_⟩
  · intro s t hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      simp only [OMA.S_mo_253112.energy] <;>
      nlinarith [le_abs_self (b+c), neg_abs_le (b+c)]
  · rcases le_or_gt 0 (b+c) with h | h
    · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
      simp only [OMA.S_mo_253112.energy]
      rw [abs_of_nonneg h]; ring
    · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
      simp only [OMA.S_mo_253112.energy]
      rw [abs_of_neg h]; ring
