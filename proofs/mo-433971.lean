import OMAStatements.S_mo_433971
import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_433971.main := by
  intro C D _ _ _ κ _ _ _ _ F
  constructor
  · intro h J _ K A _
    constructor
    · intro a b e
      exact (cancel_mono (limit.post K F)).1 e
    · intro b
      exact ⟨b ≫ inv (limit.post K F), by simp⟩
  · intro h
    constructor
    intro J _
    constructor
    intro K
    have hg := (isCardinalFilteredGenerator_isCardinalPresentable D κ).isStrongGenerator
    have hb := h J K
    have hm : Mono (limit.post K F) := by
      constructor
      intro X a b hab
      apply hg.isSeparating
      intro A hA f
      apply (hb A hA).1
      simpa only [Category.assoc, hab]
    haveI := hg.isIso_of_mono (limit.post K F) (by intro A hA f; exact (hb A hA).2 f)
    exact preservesLimit_of_isIso_post F K
