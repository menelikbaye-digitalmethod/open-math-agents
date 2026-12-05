import Mathlib

namespace OMA.S_mo_228883

theorem main :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      Group.FG G ∧ Group.FG H ∧
      ¬ Group.IsFinitelyPresented G ∧ ¬ Group.IsFinitelyPresented H ∧
      (∃ (n : ℕ) (φ : FreeGroup (Fin n) →* G),
        Function.Surjective φ ∧
        ∀ S : Finset (FreeGroup (Fin n)), (S : Set (FreeGroup (Fin n))) ⊆ φ.ker →
          ∃ ψ : FreeGroup (Fin n) →* H, Function.Surjective ψ ∧
            (S : Set (FreeGroup (Fin n))) ⊆ ψ.ker) ∧
      IsEmpty (G ≃* H) ∧
      ¬ ∃ f : H →* G, Function.Surjective f := by
  sorry

end OMA.S_mo_228883
