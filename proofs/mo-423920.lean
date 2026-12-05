import OMAStatements.S_mo_423920
import Mathlib

open OMA.S_mo_423920

theorem OMA.solution : type_of% @OMA.S_mo_423920.main := by
  intro D I _ _ _ _ o nef curves mov chambers kleiman nef_test
  constructor
  · ext c
    simp only [chambers, Set.mem_iInter, kleiman, polar, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h i d hd
      exact h d ⟨i, hd⟩
    · rintro h d ⟨i, hd⟩
      exact h i d hd
  · have compare (a b : I) : curves a ⊆ curves b ↔ nef b ⊆ nef a := by
      constructor
      · intro h d hd
        rw [nef_test b] at hd
        rw [nef_test a]
        exact fun c hc => hd c (h hc)
      · intro h c hc
        rw [kleiman a] at hc
        rw [kleiman b]
        exact fun d hd => hc d (h hd)
    exact fun i => ⟨compare i o, compare o i⟩
