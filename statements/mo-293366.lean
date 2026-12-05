import Mathlib

namespace OMA.S_mo_293366

theorem main :
    ∀ {k A M N : Type*} [Field k] [Ring A] [Algebra k A]
      [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
      [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
      [Nontrivial M] [Nontrivial N]
      [IsSimpleModule A M] [IsSimpleModule A N],
      ∀ (e : A), e * e = e →
      (∀ a : A, ∃ c : k, e * a * e = algebraMap k A c * e) →
      (∃ m : M, e • m ≠ 0) → (∃ n : N, e • n ≠ 0) →
      Nonempty (M ≃ₗ[A] N) := by
  sorry

end OMA.S_mo_293366
