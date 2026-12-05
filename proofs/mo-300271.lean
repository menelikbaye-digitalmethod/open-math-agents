import OMAStatements.S_mo_300271
import Mathlib

open OMA.S_mo_300271

theorem OMA.solution : type_of% @OMA.S_mo_300271.main := by
  intro n d _ _
  refine ⟨⊥, representatives n d, le_refl _, ?_, ?_, ?_⟩
  · rintro A ⟨r, s, t, rfl, _, hrt, hprim, _⟩
    refine ⟨?_, hprim⟩
    simp [triangle, Matrix.det_fin_two, hrt]
  · intro A hA g hg
    rw [Subgroup.mem_bot] at hg
    subst hg
    simpa using hA
  · intro A hA
    refine ⟨A, ⟨hA, 1, Subgroup.one_mem _, by simp⟩, ?_⟩
    rintro R ⟨_, g, hg, rfl⟩
    rw [Subgroup.mem_bot] at hg
    subst hg
    simp
