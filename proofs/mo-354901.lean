import OMAStatements.S_mo_354901
import Mathlib
open OMA.S_mo_354901
open scoped Pointwise
theorem OMA.solution : type_of% @OMA.S_mo_354901.main := by
  intro F E V _ _ _ _ _ hd s hs _ _ _ h ha hm hh anis
  have hp : parabolics h = {⊤} := by
    ext P
    constructor
    · rintro ⟨L, hc, hi, rfl⟩
      apply Set.mem_singleton_iff.mpr
      apply top_unique
      intro g _
      intro W hW x
      have hz : W = ⊥ := by
        apply le_antisymm _ bot_le
        intro y hy
        exact (Submodule.mem_bot E).mpr (anis y (hi W hW y hy y hy))
      simp [hz]
    · intro hP
      have he : P = ⊤ := Set.mem_singleton_iff.mp hP
      refine ⟨∅, by simp, by simp, ?_⟩
      rw [he]
      symm
      apply top_unique
      intro g _ W hW
      exact False.elim hW
  refine ⟨hp, ?_⟩
  intro _ _ K hk hmax P hP
  rw [hp, Set.mem_singleton_iff] at hP
  rw [hP, Subgroup.coe_top]
  exact Set.univ_mul ⟨1, K.one_mem⟩
