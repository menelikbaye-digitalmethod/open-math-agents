import OMAStatements.S_mo_395373
import Mathlib

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_395373.main := by
  intro X Y _ _ f
  refine ⟨Unit, univ, fun _ => univ, mem_univ _, ?_, ?_, dense_univ, ?_, ?_⟩
  · intros; exact mem_univ _
  · intros; exact isOpen_univ
  · intro p hp x hx
    apply subset_closure
    apply mem_iUnion.mpr
    refine ⟨(), mem_iUnion.mpr ⟨mem_univ _, mem_univ _⟩⟩
  · intro B hBT hchain hmax x hx u hu
    exact ⟨x, hu⟩
