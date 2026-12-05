import Mathlib

/-!
# A cut dichotomy in an ordered abelian group

Will Johnson, *Dp-finite fields II: the canonical topology and its
relation to henselianity*, Lemma 7.4.
https://arxiv.org/abs/1910.05932

A cut is specified by its upper part U and its complementary lower part.
Either the upper part is closed under translation by some negative
element, or the cut separates an element from its double, or it is one
of the two cuts immediately adjacent to zero.
-/

namespace OMA.S_arxiv_1910_05932

theorem main : ∀ {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (U : Set Γ), IsUpperSet U →
    (∃ γ : Γ, γ < 0 ∧ ∀ x ∈ U, x + γ ∈ U) ∨
    (∃ γ : Γ, γ ∉ U ∧ γ + γ ∈ U) ∨
    (∃ γ : Γ, γ + γ ∉ U ∧ γ ∈ U) ∨
    U = Set.Ioi 0 ∨ U = Set.Ici 0 := by
  sorry

end OMA.S_arxiv_1910_05932
