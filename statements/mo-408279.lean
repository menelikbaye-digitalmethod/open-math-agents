import Mathlib

/-!
# Injectivity of certain homomorphisms on free groups

Source: https://mathoverflow.net/questions/408279

Consider free groups `F(A)` and `F(B)` on finite generating sets `A, B`, written as disjoint
unions `A = A₁ ⊕ A₂` and `B = B₁ ⊕ B₂`, with `F(Aᵢ)` and `F(Bᵢ)` viewed as subgroups of `F(A)`
and `F(B)` via `FreeGroup.map Sum.inl` and `FreeGroup.map Sum.inr`. If `f : F(A) →* F(B)`
satisfies `f(F(A₁)) ⊆ F(B₁)`, `f|_{F(A₁)} : F(A₁) → F(B₁)` is injective, and
`p₂ ∘ f|_{F(A₂)} : F(A₂) → F(B₂)` is injective (where `p₂ : F(B) →* F(B₂)` is the canonical
projection killing `B₁`), must `f` be injective?

The answer is yes: `main` states that every such `f` is injective.
-/

namespace OMA.S_mo_408279

theorem main :
    ∀ {A₁ A₂ B₁ B₂ : Type} [Finite A₁] [Finite A₂] [Finite B₁] [Finite B₂]
      (f : FreeGroup (A₁ ⊕ A₂) →* FreeGroup (B₁ ⊕ B₂)),
      (∀ x : FreeGroup A₁, ∃ y : FreeGroup B₁,
        f (FreeGroup.map Sum.inl x) = FreeGroup.map Sum.inl y) →
      Function.Injective (f.comp (FreeGroup.map Sum.inl)) →
      Function.Injective
        ((FreeGroup.lift (Sum.elim (fun _ => 1) FreeGroup.of)).comp
          (f.comp (FreeGroup.map Sum.inr))) →
      Function.Injective f := by
  sorry

end OMA.S_mo_408279
