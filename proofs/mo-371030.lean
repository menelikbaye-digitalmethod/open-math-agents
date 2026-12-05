import OMAStatements.S_mo_371030
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371030.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x h
    simp [OMA.S_mo_371030.S] at h
  · intro x y h
    simp only [OMA.S_mo_371030.S] at h
    exact (ENat.add_left_injective_of_ne_top ENat.one_ne_top) h
  · intro x
    rcases eq_or_ne x 0 with h | h
    · exact Or.inl h
    · right
      refine ⟨x - 1, ?_⟩
      simp only [OMA.S_mo_371030.S]
      exact (tsub_add_cancel_of_le (Order.one_le_iff_ne_zero.mpr h)).symm
  · intro x; simp
  · intro x y; simp only [OMA.S_mo_371030.S]; ring
  · intro x; simp
  · intro x y; simp only [OMA.S_mo_371030.S]; ring
  · intro a
    exact ⟨⊤, by simp [OMA.S_mo_371030.S]⟩
