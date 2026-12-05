import Mathlib

open scoped IsMulCommutative

namespace OMA.S_mo_292734

/-- In a finite p-group, transfer to a central subgroup has image exactly
the subgroup of index-th powers in the ambient group. In particular it
vanishes when the exponent of the ambient group divides the index. -/
theorem main : ∀ (p : ℕ) (G : Type) [Group G] [Finite G],
    p.Prime → IsPGroup p G →
    ∀ (H : Subgroup G) [IsMulCommutative H], H ≤ Subgroup.center G →
      ∃ k : ℕ, H.index = p ^ k ∧
        (∀ g : G, ((MonoidHom.transfer (MonoidHom.id H) g : H) : G) = g ^ (p ^ k)) ∧
        Set.range (fun g : G => ((MonoidHom.transfer (MonoidHom.id H) g : H) : G)) =
          Set.range (fun g : G => g ^ (p ^ k)) ∧
        (Monoid.exponent G ∣ p ^ k →
          MonoidHom.transfer (MonoidHom.id H) = (1 : G →* H)) := by
  sorry

end OMA.S_mo_292734
