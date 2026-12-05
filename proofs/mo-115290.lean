import OMAStatements.S_mo_115290
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_115290.main := by
  constructor
  · intro R _ _ _
    refine ⟨ClassGroup.mk0, ClassGroup.mk0_surjective, ?_⟩
    intro I J
    constructor
    · intro h
      obtain ⟨x, y, hx, hy, hxy⟩ := (@ClassGroup.mk0_eq_mk0_iff R _ _ _ I J).mp h
      exact ⟨x, y, hx, hy, hxy⟩
    · rintro ⟨x, y, hx, hy, hxy⟩
      exact (@ClassGroup.mk0_eq_mk0_iff R _ _ _ I J).mpr ⟨x, y, hx, hy, hxy⟩
  · intro c
    exact Subsingleton.elim c 1
