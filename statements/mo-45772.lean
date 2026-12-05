import Mathlib

namespace OMA.S_mo_45772

theorem main :
    ∀ (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
      [IsSimpleGroup G] [IsSimpleGroup H],
      (¬ ∃ K : Subgroup H, Nonempty (G ≃* K)) →
      (¬ ∃ K : Subgroup G, Nonempty (H ≃* K)) →
      Nat.card (G →* H) = Nat.card (H →* G) := by
  sorry

end OMA.S_mo_45772
