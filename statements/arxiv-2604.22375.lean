import Mathlib

/-!
# Finite groups and regular word problems

Laura Ciobanu and Daniel Turaev, *Visibly Pushdown Languages in Groups*,
Proposition 6(1), the regular word problem characterization attributed to Anisimov.
https://arxiv.org/abs/2604.22375

The alphabet is the finite subtype of elements in the inverse-closed generating
set. The word problem is the preimage of the identity under the canonical
surjection from the free monoid on that alphabet.
-/

namespace OMA.S_arxiv_2604_22375

theorem main : ∀ (G : Type) [Group G] (S : Set G), S.Finite →
    (∀ {g : G}, g ∈ S → g⁻¹ ∈ S) →
    Function.Surjective (FreeMonoid.lift ((↑) : S → G)) →
    (Language.IsRegular {w | FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = 1} ↔
      Finite G) := by
  sorry

end OMA.S_arxiv_2604_22375
