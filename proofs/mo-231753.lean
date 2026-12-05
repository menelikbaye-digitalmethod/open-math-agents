import OMAStatements.S_mo_231753
import Mathlib

open OMA.S_mo_231753

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231753.main) := by
  intro h
  have res : Resolves 5 1 1 3 (initial 5) := by
    change Resolves 5 1 1 3 ((5,0,0),(0,5,0),(0,0,5))
    apply Resolves.split _ _ _ (1,1,3) 5 1 1 3
    · decide
    · decide
    · decide
    · decide
    · rfl
    · exact ⟨1, by decide, by decide, by decide⟩
    · rfl
    · exact Resolves.smooth _ _ _ (by decide)
    · exact Resolves.smooth _ _ _ (by decide)
    · apply Resolves.split _ _ _ (2,2,1) 3 1 1 1
      · decide
      · decide
      · decide
      · decide
      · rfl
      · exact ⟨2, by decide, by decide, by decide⟩
      · rfl
      · exact Resolves.smooth _ _ _ (by decide)
      · exact Resolves.smooth _ _ _ (by decide)
      · exact Resolves.smooth _ _ _ (by decide)
  have hc : IsCoprime (5 : ℤ) 3 := ⟨-1, 2, by decide⟩
  obtain ⟨t, _, _, ht'⟩ := h 5 1 1 3 (by decide) (by decide) (isCoprime_one_right) (isCoprime_one_right) hc res
  change t + t + t = 5 at ht'
  omega
