import Mathlib

namespace OMA.S_mo_260356

def tensorGraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h.1⟩

theorem main :
    ∀ (V W : Type*) (G : SimpleGraph V) (H : SimpleGraph W),
      ∃ Φ : ((G ≃g G) × (H ≃g H)) → (tensorGraph G H ≃g tensorGraph G H),
        (∀ a x y, Φ a (x, y) = (a.1 x, a.2 y)) ∧
        (∀ a b, Φ (a.1.trans b.1, a.2.trans b.2) = (Φ a).trans (Φ b)) ∧
        (Nonempty V → Nonempty W → Function.Injective Φ) := by
  sorry

end OMA.S_mo_260356
