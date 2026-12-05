import Mathlib

/-! # Breaking down the co power of a topological space
Source: https://mathoverflow.net/questions/187176

We interpret a nontrivial power decomposition as one with at least two indices,
so that singleton-indexed representations do not rule out atomicity by themselves.
-/
namespace OMA.S_mo_187176

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      (∃ I : Type, Nontrivial I ∧ Nonempty (X ≃ₜ (I → X))) →
        ∃ A : Type, ∃ (_ : TopologicalSpace A),
          (∃ J : Type, Nonempty (X ≃ₜ (J → A))) ∧
          ¬ (∃ B : Type, ∃ (_ : TopologicalSpace B),
              ∃ K : Type, Nontrivial K ∧ Nonempty (A ≃ₜ (K → B))) := by
  sorry

end OMA.S_mo_187176
