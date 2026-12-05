import Mathlib

namespace OMA.S_mo_227550

open MvPolynomial

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] (K : IntermediateField ℚ ℂ) (a : G → K),
      Function.Injective a →
      IntermediateField.adjoin ℚ (Set.range a) = ⊤ →
      (∀ P : MvPolynomial G ℚ, (∀ g : G, rename (g * ·) P = P) →
        ∃ q : ℚ, aeval a P = algebraMap ℚ K q) →
      ∀ σ : K ≃ₐ[ℚ] K, ∃ g : G, ∀ i : G, σ (a i) = a (g * i) := by
  sorry

end OMA.S_mo_227550
