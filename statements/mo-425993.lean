import Mathlib

/-!
# Recoverability of categorical products in graphs

Source: https://mathoverflow.net/questions/425993
-/

namespace OMA.S_mo_425993

open SimpleGraph

/-- In the categorical product both coordinates of an edge must be edges. -/
def tensorGraph {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

def properlyIrreducible {V : Type} (G : SimpleGraph V) : Prop :=
  Nontrivial V ∧
    ¬ ∃ (A B : Type) (P : SimpleGraph A) (Q : SimpleGraph B),
      Nontrivial A ∧ Nontrivial B ∧ Nonempty (G ≃g tensorGraph P Q)

theorem main :
    ∃ (V₁ V₂ W₁ W₂ : Type)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
      (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
      G₁.Connected ∧ G₂.Connected ∧ H₁.Connected ∧ H₂.Connected ∧
      properlyIrreducible G₁ ∧ properlyIrreducible G₂ ∧
      properlyIrreducible H₁ ∧ properlyIrreducible H₂ ∧
      Nonempty (tensorGraph G₁ G₂ ≃g tensorGraph H₁ H₂) ∧
      ¬ Nonempty (G₁ ≃g H₁) ∧ ¬ Nonempty (G₁ ≃g H₂) ∧
      ¬ Nonempty (G₂ ≃g H₁) ∧ ¬ Nonempty (G₂ ≃g H₂) := by
  sorry

end OMA.S_mo_425993
