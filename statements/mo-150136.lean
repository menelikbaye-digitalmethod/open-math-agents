import Mathlib

namespace OMA.S_mo_150136
open FirstOrder FirstOrder.Language Cardinal
universe u v w

theorem main :
    (∀ (L : FirstOrder.Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M],
      (#M).Categorical (L.completeTheory M) ↔
        ∀ (N : Type w) [L.Structure N] [Nonempty N],
          #N = #M → M ≅[L] N → Nonempty (M ≃[L] N)) ∧
    (∀ (M N : Type w) [Language.order.Structure M] [Language.order.Structure N]
      [Nonempty M] [Nonempty N], #M = ℵ₀ → #N = #M →
      M ⊨ Language.order.dlo → M ≅[Language.order] N →
        Nonempty (M ≃[Language.order] N)) := by
  sorry

end OMA.S_mo_150136
